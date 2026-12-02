// Node.js BigInt verifier for the candidate. Vertex i has bit 2**i.
function permutations(n){const out=[];function go(path,mask){if(mask===0){out.push(path);return;}for(let i=0;i<n;i++)if(mask>>i&1)go([...path,i],mask^(1<<i));}go([], (1<<n)-1);return out;}


function full(n){
 const N=1<<n,bits=Array.from({length:N},(_,i)=>1n<<BigInt(i));
 const terms=Array.from({length:n},(_,i)=>Array.from({length:N},(_,p)=>{if(p>>i&1)return 0n;let b=0n;for(let s=p;s;s=(s-1)&p)b|=bits[s|1<<i];return b;}));
 return (a,b,limit=1000000)=>{
 const lo=a&b,hi=a|b,dp=[[0n]];
 let count=0;
 function go(rem){
 if(dp[rem])return dp[rem];const out=new Set();
 for(let v=0;v<n;v++)if(rem>>v&1){const bit=1<<v,r=rem^bit, must=lo&terms[v][r];let l=0,h=0;
 for(let u=0;u<n;u++)if(r>>u&1){if(lo&bits[bit|1<<u])l|=1<<u;if(hi&bits[bit|1<<u])h|=1<<u;}
 const opt=h^l;
 for(let p=opt;;p=(p-1)&opt){const t=terms[v][l|p];if((t&hi)===t&&(t&must)===must){for(const z of go(r)){out.add(z|t);if(++count>limit)throw Error("limit");}}if(!p)break;}
 }
 return dp[rem]=[...out];
 }
 return go(N-1);
 };
}


const G=[41955,613396,555587,101780,611380];
const adj=G.map(g=>{const a=Array(7).fill(0);let k=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++,k++)if(g>>k&1){a[i]|=1<<j;a[j]|=1<<i;}return a;});
const bits=Array.from({length:256},(_,i)=>1n<<BigInt(i));
const base=adj.map(a=>{let x=0n;for(let s=1;s<128;s++)if(s&(s-1)){let ok=true;for(let i=0;i<7;i++)if(s>>i&1&&((a[i]|1<<i)&s)!==s)ok=false;if(ok)x|=bits[s];}return x;});


function ordersFor(c,orders,bits){
 const a=Array(7).fill(0);for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)if(c&bits[1<<i|1<<j]){a[i]|=1<<j;a[j]|=1<<i;}
 const terms=a.map((s,v)=>{const out=[];for(let q=s;;q=(q-1)&s){let z=0n;for(let u=q;u;u=(u-1)&q)z|=bits[u|1<<v];out[q]=z;if(!q)break;}return out;});
 const seen=new Map();
 for(const row of orders){let p=0,m=0n;const par=[];for(const j of row){par[j]=a[j]&p;m|=terms[j][par[j]];p|=1<<j;}if(m===c)seen.set(par.join(),par);}
 return {adj:a,rows:[...seen.values()]};
}
function graphWithLeaves(row,roots,signs){
 const out=[...row,...Array(roots.length).fill(0)];for(let i=0;i<roots.length;i++){const r=roots[i],j=7+i;if(signs[i])out[r]|=1<<j;else out[j]|=1<<r;}return out;
}
function acyclic(row,bridges){
 const d=row.slice();
 for(const [i,j] of bridges)d[7+j]|=1<<(7+i);
 let left=(1<<d.length)-1;
 while(left){const old=left;for(let i=0;i<d.length;i++)if(left>>i&1&&!(d[i]&left))left^=1<<i;if(left===old)return false;}
 return true;
}


const picked=[[0,[6,0,6,0,0]],[5,[0,9,0,9,9]],[1,[32,64,32,64,64]],[4,[2,4,4,2,4]]];
const roots=picked.map(x=>x[0]), of=permutations(7);
function lift(rows,signs){
 const out=[];
 for(const row of rows){
 let opt=0;for(let i=0;i<roots.length;i++)if(!signs[i]&&!row[roots[i]])opt|=1<<i;
 for(let m=opt;;m=(m-1)&opt){
  out.push(graphWithLeaves(row,roots,signs.map((x,i)=>x||m>>i&1)));
  if(!m)break;
 }
 }
 return out;
}
const five=base.map((c,i)=>lift(ordersFor(c,of,bits).rows.filter(r=>picked.every(([v,p])=>!p[i]||r[v]===p[i])),picked.map(([,p])=>p[i])));
const ag=full(7),all=ag(base[0],base[1]),S=new Set(all),d=base[0]^base[1],pairs=[];
for(const x of all)if(x<(x^d)&&S.has(x^d)){
 const L=ordersFor(x,of,bits),R=ordersFor(x^d,of,bits),ls=[],rs=[];
 for(const [v,[a,b]] of picked){
   const opt=[[a,b],[b,a]].find(([l,r])=>(L.adj[v]&l)===l&&(R.adj[v]&r)===r);
   if(!opt)break;ls.push(opt[0]);rs.push(opt[1]);}
 if(ls.length!==roots.length)continue;
 const l=lift(L.rows.filter(r=>roots.every((v,i)=>!ls[i]||r[v]===ls[i])),ls);
 const rr=lift(R.rows.filter(r=>roots.every((v,i)=>!rs[i]||r[v]===rs[i])),rs);
 if(l.length&&rr.length)pairs.push([l,rr,String(x),String(x^d)]);
}
function sig(row){
 const j=row.length-1,b=1<<j;let val=0n;
 function add(m,s){val|=1n<<BigInt(m|(s^b));}
 for(let q=row[j];q;q=(q-1)&row[j])add(q,b);
 for(let v=0;v<j;v++)if(row[v]&b){const p=row[v]^b;for(let q=p;;q=(q-1)&p){add(q,b|1<<v);if(!q)break;}}
 return val;
}
function more(rows,adj){
 const out=new Map(),len=rows[0]?.length;
 for(const row of rows)for(let p=adj;;p=(p-1)&adj){
 const ch=adj^p,ext=[...row,p];
 for(let v=0;v<len;v++)if(ch>>v&1)ext[v]|=1<<len;
 if(acyclic(ext,[])){const val=sig(ext);if(!out.has(val))out.set(val,[]);out.get(val).push(ext);}
 if(!p)break;
 }
 return out;
}
function complements(L,R,a,b){
 const diff=a^b,lo=a&b,hi=a|b,out=[];
 for(const u of L.keys())if((u&lo)===lo&&(u&hi)===u&&R.has(u^diff))out.push([L.get(u),R.get(u^diff)]);
 return out;
}


function advance(vs,ps,adj,record){
 const points=record.map((r,i)=>more(vs[i],adj).get(sig(r)));
 const pair=ps.flatMap(([l,r])=>complements(more(l,adj),more(r,adj),sig(record[0]),sig(record[1])));
 return [points,pair];
}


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
const rows12 = [[134,544,34,2066,3074,0,1,0,32,0,0,64],[0,576,8,1,1028,265,20,1,0,0,0,88],[134,544,34,4,1028,0,20,0,32,0,0,88],[8,576,8,2066,3074,265,0,1,0,0,0,64],[64,576,0,1,1028,265,20,1,0,0,0,88]];
const rows13 = [[4230,4640,34,2066,3074,256,1,0,0,0,0,64,0],[128,576,8,1,1028,265,20,0,0,0,0,88,3],[4230,4640,34,4,1028,256,20,0,0,0,0,88,0],[8,576,8,2066,3074,265,0,1,0,0,0,64,3],[64,576,0,1,1028,265,20,1,0,0,0,88,3]];
const actual = certificate.map(imset);
const n = certificate[0].length;
for(const row of certificate) order(row);
for(let s=0;s<(1<<n);s++){
 const v=actual.map(c=>Number(c.has(s)));
 if(v[2]+v[3]+v[4]!==v[0]+2*v[1])throw Error("bad nonedge identity");
}
if(!actual[0].has(3)||!actual[0].has(65)||actual[1].has(3)||actual[1].has(65)||
   !actual[2].has(3)||actual[2].has(65))throw Error("bad off-segment witness");
const [V1,P1]=advance(five,pairs,88,rows12);
const [V2,P2]=advance(V1,P1,3,rows13);
const [V3,P3]=advance(V2,P2,136,certificate);
if(P3.length!==1||V3.some((v,i)=>!v.some(row=>row.join()===certificate[i].join())))throw Error("bad witness count");
const [l,r]=P3[0];
const a=JSON.stringify([...actual[0]].sort((x,y)=>x-y)),b=JSON.stringify([...actual[1]].sort((x,y)=>x-y));
const same=(row,s)=>JSON.stringify([...imset(row)].sort((x,y)=>x-y))===s;
if(!((same(l[0],a)&&same(r[0],b))||(same(l[0],b)&&same(r[0],a))))throw Error("surviving pair is not the endpoints");
console.log({baseCount:pairs.length,afterHelper11:P1.length,afterHelper12:P2.length,afterHelper13:P3.length,coordinates:actual.map(s=>s.size),topologicalOrders:certificate.map(order)});

