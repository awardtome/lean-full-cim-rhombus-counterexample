function imset(row){
 const out=new Set();
 for(let i=0;i<row.length;i++)for(let p=row[i];p;p=(p-1)&row[i]){
  const s=p|1<<i;if(out.has(s))throw Error("two sinks on subset");out.add(s);
 }
 return out;
}
function order(rows){
 const result=[];let left=(1<<rows.length)-1;
 while(left){const old=left;for(let i=0;i<rows.length;i++)if((left>>i&1)&&!(rows[i]&left)){result.push(i);left^=1<<i;}if(old===left)throw Error("cycle");}
 return result;
}
const certificate = [[4230,4640,34,10258,3074,256,1,0,0,0,0,64,0,128],[0,576,8,1,1028,265,20,8193,0,0,0,88,3,8],[4230,4640,34,4,1028,256,20,8192,0,0,0,88,0,8],[8,576,8,10258,3074,265,0,8193,0,0,0,64,3,0],[64,576,0,1,1028,265,20,8193,0,0,0,88,3,8]];

function findImsets(A,B,n){
 const sup=[...new Set([...A,...B])].sort((a,b)=>a-b);
 const agree=sup.filter(s=>A.has(s)&&B.has(s)), edges=Array(n).fill(0),fixed=Array(n).fill(0);
 const ix=new Map(sup.map((s,i)=>[s,1n<<BigInt(i)]));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const s=1<<i|1<<j;if(ix.has(s)){edges[i]|=1<<j;edges[j]|=1<<i;}if(A.has(s)&&B.has(s)){fixed[i]|=1<<j;fixed[j]|=1<<i;}}
 const terms=edges.map((e,i)=>{
  const choices=[];
  for(let p=e;;p=(p-1)&e){
   {
    let out=0n,legal=true;
    for(let q=p;q;q=(q-1)&p){const c=ix.get(q|1<<i);if(c===undefined){legal=false;break;}out|=c;}
    if(legal)choices.push([p,out]);
   }
   if(!p)break;
  }
  return choices;
 });
 const required=fixed.map((_,i)=>agree.filter(s=>s>>i&1));
 const dp=new Map([[0,[0n]]]);let contributions=0;
 function go(rem){
  if(dp.has(rem))return dp.get(rem);
  const out=new Set();
  for(let i=0;i<n;i++)if(rem>>i&1){
   let need=0n,r=rem^(1<<i);
   for(const s of required[i])if((s&rem)===s)need|=ix.get(s);
   // Choices were built with every globally fixed neighbor present. For neighbors already peeled,
   // use the restriction of each choice to remaining vertices and recompute the coordinate mask.
   const seen=new Set();
   for(const [pa] of terms[i]){
    const p=pa&r;if(seen.has(p))continue;seen.add(p);let mask=0n;
    for(let q=p;q;q=(q-1)&p)mask|=ix.get(q|1<<i);
    if((mask&need)!==need)continue;
    for(const c of go(r)){out.add(c|mask);contributions++;}
   }
  }
  const list=[...out];dp.set(rem,list);return list;
 }
 const vertices=go((1<<n)-1);
 const a=[...A].reduce((m,s)=>m|ix.get(s),0n),b=[...B].reduce((m,s)=>m|ix.get(s),0n);
 const vset=new Set(vertices),d=a^b;
 const witnesses=vertices.filter(x=>x<(x^d)&&vset.has(x^d));
 return {support:sup.length,agreement:agree.length,states:dp.size,contributions,faceVertices:vertices.length,containsEnds:vset.has(a)&&vset.has(b),witnesses:witnesses.map(x=>[String(x),String(x^d)]),endpointPair:witnesses.length===1&&[a,b].includes(witnesses[0])};
}

const direct = certificate.map(imset);
console.log(findImsets(direct[0], direct[1], certificate[0].length));

