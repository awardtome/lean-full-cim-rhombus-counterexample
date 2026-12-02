import Std.Tactic.BVDecide
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option linter.unusedVariables false
namespace FullCIMRhombus14
abbrev V := Fin 14
abbrev Sub := BitVec 14

/-- DAGs on the labeled set: each arrow increases a topological rank. -/
structure DAG where
  arc : V → V → Bool
  rank : V → Nat
  forward : ∀ {u v}, arc u v = true → rank u < rank v

def allV : List V := List.finRange 14

/-- A subset of size at least two has positive imset coordinate when one
    member receives an arrow from every other member. -/
def imBit (g : DAG) (s : Sub) : Bool :=
  allV.any (fun v => s.getLsbD v.val &&
    allV.any (fun u => s.getLsbD u.val && u != v) &&
    allV.all (fun u => !s.getLsbD u.val || u == v || g.arc u v))
def c (g : DAG) (s : Sub) : Nat := (imBit g s).toNat


def a : DAG where
  arc u v := (([4230, 4640, 34, 10258, 3074, 256, 1, 0, 0, 0, 0, 64, 0, 128] : List Nat).getD v.val 0).testBit u.val
  rank v := ([9, 7, 8, 13, 12, 5, 10, 0, 1, 2, 3, 11, 4, 6] : List Nat).getD v.val 0
  forward := by decide

def b : DAG where
  arc u v := (([0, 576, 8, 1, 1028, 265, 20, 8193, 0, 0, 0, 88, 3, 8] : List Nat).getD v.val 0).testBit u.val
  rank v := ([0, 11, 5, 4, 8, 6, 10, 9, 1, 2, 3, 12, 13, 7] : List Nat).getD v.val 0
  forward := by decide

def z : DAG where
  arc u v := (([4230, 4640, 34, 4, 1028, 256, 20, 8192, 0, 0, 0, 88, 0, 8] : List Nat).getD v.val 0).testBit u.val
  rank v := ([13, 5, 6, 7, 8, 4, 9, 11, 0, 1, 2, 12, 3, 10] : List Nat).getD v.val 0
  forward := by decide

def w : DAG where
  arc u v := (([8, 576, 8, 10258, 3074, 265, 0, 8193, 0, 0, 0, 64, 3, 0] : List Nat).getD v.val 0).testBit u.val
  rank v := ([9, 5, 10, 8, 7, 11, 0, 12, 1, 2, 3, 6, 13, 4] : List Nat).getD v.val 0
  forward := by decide

def t : DAG where
  arc u v := (([64, 576, 0, 1, 1028, 265, 20, 8193, 0, 0, 0, 88, 3, 8] : List Nat).getD v.val 0).testBit u.val
  rank v := ([6, 7, 0, 8, 4, 10, 5, 13, 1, 2, 3, 11, 9, 12] : List Nat).getD v.val 0
  forward := by decide

def PairEq (x y a b : Bool) : Bool :=
  ((x && y) == (a && b)) && ((x || y) == (a || b))

private theorem eq_of_nat {x y a b : Bool} (h : x.toNat + y.toNat = a.toNat + b.toNat) :
    PairEq x y a b = true := by cases x <;> cases y <;> cases a <;> cases b <;> simp_all [PairEq]

private theorem zero_left {x y : Bool} (h : PairEq x y false false = true) : x = false := by
  cases x <;> cases y <;> simp_all [PairEq]
private theorem zero_right {x y : Bool} (h : PairEq x y false false = true) : y = false := by
  cases x <;> cases y <;> simp_all [PairEq]
private theorem pair_tail {x y a b : Bool} (h : PairEq x y a b = true) (H : x = a) : y = b := by
  subst a
  cases x <;> cases y <;> cases b <;> simp_all [PairEq]
private theorem pair_eq_on_agree {x y a : Bool} (h : PairEq x y a a = true) : x = a := by
  cases x <;> cases y <;> cases a <;> simp_all [PairEq]
private theorem pair_symm {x y a b : Bool} (h : PairEq x y a b = true) : PairEq y x a b = true := by
  simpa [PairEq, Bool.and_comm, Bool.or_comm] using h

private theorem solve (e f : V → V → Bool)
    (orientation : ((e 1 0 && (true)) || ((e 0 1 && (true)) || (false))) = true)
    (h0 : ((e 4 0 && (true)) || ((e 0 4 && (true)) || (false))) = false)
    (h1 : ((f 4 0 && (true)) || ((f 0 4 && (true)) || (false))) = false)
    (h2 : ((e 8 0 && (true)) || ((e 0 8 && (true)) || (false))) = false)
    (h3 : ((f 8 0 && (true)) || ((f 0 8 && (true)) || (false))) = false)
    (h4 : ((e 9 0 && (true)) || ((e 0 9 && (true)) || (false))) = false)
    (h5 : ((f 9 0 && (true)) || ((f 0 9 && (true)) || (false))) = false)
    (h6 : ((e 10 0 && (true)) || ((e 0 10 && (true)) || (false))) = false)
    (h7 : ((f 10 0 && (true)) || ((f 0 10 && (true)) || (false))) = false)
    (h8 : ((e 11 0 && (true)) || ((e 0 11 && (true)) || (false))) = false)
    (h9 : ((f 11 0 && (true)) || ((f 0 11 && (true)) || (false))) = false)
    (h10 : ((e 13 0 && (true)) || ((e 0 13 && (true)) || (false))) = false)
    (h11 : ((f 13 0 && (true)) || ((f 0 13 && (true)) || (false))) = false)
    (h12 : ((e 7 1 && (true)) || ((e 1 7 && (true)) || (false))) = false)
    (h13 : ((f 7 1 && (true)) || ((f 1 7 && (true)) || (false))) = false)
    (h14 : ((e 8 1 && (true)) || ((e 1 8 && (true)) || (false))) = false)
    (h15 : ((f 8 1 && (true)) || ((f 1 8 && (true)) || (false))) = false)
    (h16 : ((e 10 1 && (true)) || ((e 1 10 && (true)) || (false))) = false)
    (h17 : ((f 10 1 && (true)) || ((f 1 10 && (true)) || (false))) = false)
    (h18 : ((e 11 1 && (true)) || ((e 1 11 && (true)) || (false))) = false)
    (h19 : ((f 11 1 && (true)) || ((f 1 11 && (true)) || (false))) = false)
    (h20 : ((e 13 1 && (true)) || ((e 1 13 && (true)) || (false))) = false)
    (h21 : ((f 13 1 && (true)) || ((f 1 13 && (true)) || (false))) = false)
    (h22 : ((e 7 2 && (true)) || ((e 2 7 && (true)) || (false))) = false)
    (h23 : ((f 7 2 && (true)) || ((f 2 7 && (true)) || (false))) = false)
    (h24 : ((e 8 2 && (true)) || ((e 2 8 && (true)) || (false))) = false)
    (h25 : ((f 8 2 && (true)) || ((f 2 8 && (true)) || (false))) = false)
    (h26 : ((e 9 2 && (true)) || ((e 2 9 && (true)) || (false))) = false)
    (h27 : ((f 9 2 && (true)) || ((f 2 9 && (true)) || (false))) = false)
    (h28 : ((e 10 2 && (true)) || ((e 2 10 && (true)) || (false))) = false)
    (h29 : ((f 10 2 && (true)) || ((f 2 10 && (true)) || (false))) = false)
    (h30 : ((e 11 2 && (true)) || ((e 2 11 && (true)) || (false))) = false)
    (h31 : ((f 11 2 && (true)) || ((f 2 11 && (true)) || (false))) = false)
    (h32 : ((e 12 2 && (true)) || ((e 2 12 && (true)) || (false))) = false)
    (h33 : ((f 12 2 && (true)) || ((f 2 12 && (true)) || (false))) = false)
    (h34 : ((e 13 2 && (true)) || ((e 2 13 && (true)) || (false))) = false)
    (h35 : ((f 13 2 && (true)) || ((f 2 13 && (true)) || (false))) = false)
    (h36 : ((e 6 3 && (true)) || ((e 3 6 && (true)) || (false))) = false)
    (h37 : ((f 6 3 && (true)) || ((f 3 6 && (true)) || (false))) = false)
    (h38 : ((e 7 3 && (true)) || ((e 3 7 && (true)) || (false))) = false)
    (h39 : ((f 7 3 && (true)) || ((f 3 7 && (true)) || (false))) = false)
    (h40 : ((e 8 3 && (true)) || ((e 3 8 && (true)) || (false))) = false)
    (h41 : ((f 8 3 && (true)) || ((f 3 8 && (true)) || (false))) = false)
    (h42 : ((e 9 3 && (true)) || ((e 3 9 && (true)) || (false))) = false)
    (h43 : ((f 9 3 && (true)) || ((f 3 9 && (true)) || (false))) = false)
    (h44 : ((e 10 3 && (true)) || ((e 3 10 && (true)) || (false))) = false)
    (h45 : ((f 10 3 && (true)) || ((f 3 10 && (true)) || (false))) = false)
    (h46 : ((e 12 3 && (true)) || ((e 3 12 && (true)) || (false))) = false)
    (h47 : ((f 12 3 && (true)) || ((f 3 12 && (true)) || (false))) = false)
    (h48 : ((e 5 4 && (true)) || ((e 4 5 && (true)) || (false))) = false)
    (h49 : ((f 5 4 && (true)) || ((f 4 5 && (true)) || (false))) = false)
    (h50 : ((e 7 4 && (true)) || ((e 4 7 && (true)) || (false))) = false)
    (h51 : ((f 7 4 && (true)) || ((f 4 7 && (true)) || (false))) = false)
    (h52 : ((e 8 4 && (true)) || ((e 4 8 && (true)) || (false))) = false)
    (h53 : ((f 8 4 && (true)) || ((f 4 8 && (true)) || (false))) = false)
    (h54 : ((e 9 4 && (true)) || ((e 4 9 && (true)) || (false))) = false)
    (h55 : ((f 9 4 && (true)) || ((f 4 9 && (true)) || (false))) = false)
    (h56 : ((e 12 4 && (true)) || ((e 4 12 && (true)) || (false))) = false)
    (h57 : ((f 12 4 && (true)) || ((f 4 12 && (true)) || (false))) = false)
    (h58 : ((e 13 4 && (true)) || ((e 4 13 && (true)) || (false))) = false)
    (h59 : ((f 13 4 && (true)) || ((f 4 13 && (true)) || (false))) = false)
    (h60 : ((e 6 5 && (true)) || ((e 5 6 && (true)) || (false))) = false)
    (h61 : ((f 6 5 && (true)) || ((f 5 6 && (true)) || (false))) = false)
    (h62 : ((e 7 5 && (true)) || ((e 5 7 && (true)) || (false))) = false)
    (h63 : ((f 7 5 && (true)) || ((f 5 7 && (true)) || (false))) = false)
    (h64 : ((e 9 5 && (true)) || ((e 5 9 && (true)) || (false))) = false)
    (h65 : ((f 9 5 && (true)) || ((f 5 9 && (true)) || (false))) = false)
    (h66 : ((e 10 5 && (true)) || ((e 5 10 && (true)) || (false))) = false)
    (h67 : ((f 10 5 && (true)) || ((f 5 10 && (true)) || (false))) = false)
    (h68 : ((e 11 5 && (true)) || ((e 5 11 && (true)) || (false))) = false)
    (h69 : ((f 11 5 && (true)) || ((f 5 11 && (true)) || (false))) = false)
    (h70 : ((e 12 5 && (true)) || ((e 5 12 && (true)) || (false))) = false)
    (h71 : ((f 12 5 && (true)) || ((f 5 12 && (true)) || (false))) = false)
    (h72 : ((e 13 5 && (true)) || ((e 5 13 && (true)) || (false))) = false)
    (h73 : ((f 13 5 && (true)) || ((f 5 13 && (true)) || (false))) = false)
    (h74 : ((e 7 6 && (true)) || ((e 6 7 && (true)) || (false))) = false)
    (h75 : ((f 7 6 && (true)) || ((f 6 7 && (true)) || (false))) = false)
    (h76 : ((e 8 6 && (true)) || ((e 6 8 && (true)) || (false))) = false)
    (h77 : ((f 8 6 && (true)) || ((f 6 8 && (true)) || (false))) = false)
    (h78 : ((e 9 6 && (true)) || ((e 6 9 && (true)) || (false))) = false)
    (h79 : ((f 9 6 && (true)) || ((f 6 9 && (true)) || (false))) = false)
    (h80 : ((e 10 6 && (true)) || ((e 6 10 && (true)) || (false))) = false)
    (h81 : ((f 10 6 && (true)) || ((f 6 10 && (true)) || (false))) = false)
    (h82 : ((e 12 6 && (true)) || ((e 6 12 && (true)) || (false))) = false)
    (h83 : ((f 12 6 && (true)) || ((f 6 12 && (true)) || (false))) = false)
    (h84 : ((e 13 6 && (true)) || ((e 6 13 && (true)) || (false))) = false)
    (h85 : ((f 13 6 && (true)) || ((f 6 13 && (true)) || (false))) = false)
    (h86 : ((e 8 7 && (true)) || ((e 7 8 && (true)) || (false))) = false)
    (h87 : ((f 8 7 && (true)) || ((f 7 8 && (true)) || (false))) = false)
    (h88 : ((e 9 7 && (true)) || ((e 7 9 && (true)) || (false))) = false)
    (h89 : ((f 9 7 && (true)) || ((f 7 9 && (true)) || (false))) = false)
    (h90 : ((e 10 7 && (true)) || ((e 7 10 && (true)) || (false))) = false)
    (h91 : ((f 10 7 && (true)) || ((f 7 10 && (true)) || (false))) = false)
    (h92 : ((e 11 7 && (true)) || ((e 7 11 && (true)) || (false))) = false)
    (h93 : ((f 11 7 && (true)) || ((f 7 11 && (true)) || (false))) = false)
    (h94 : ((e 12 7 && (true)) || ((e 7 12 && (true)) || (false))) = false)
    (h95 : ((f 12 7 && (true)) || ((f 7 12 && (true)) || (false))) = false)
    (h96 : ((e 9 8 && (true)) || ((e 8 9 && (true)) || (false))) = false)
    (h97 : ((f 9 8 && (true)) || ((f 8 9 && (true)) || (false))) = false)
    (h98 : ((e 10 8 && (true)) || ((e 8 10 && (true)) || (false))) = false)
    (h99 : ((f 10 8 && (true)) || ((f 8 10 && (true)) || (false))) = false)
    (h100 : ((e 11 8 && (true)) || ((e 8 11 && (true)) || (false))) = false)
    (h101 : ((f 11 8 && (true)) || ((f 8 11 && (true)) || (false))) = false)
    (h102 : ((e 12 8 && (true)) || ((e 8 12 && (true)) || (false))) = false)
    (h103 : ((f 12 8 && (true)) || ((f 8 12 && (true)) || (false))) = false)
    (h104 : ((e 13 8 && (true)) || ((e 8 13 && (true)) || (false))) = false)
    (h105 : ((f 13 8 && (true)) || ((f 8 13 && (true)) || (false))) = false)
    (h106 : ((e 10 9 && (true)) || ((e 9 10 && (true)) || (false))) = false)
    (h107 : ((f 10 9 && (true)) || ((f 9 10 && (true)) || (false))) = false)
    (h108 : ((e 11 9 && (true)) || ((e 9 11 && (true)) || (false))) = false)
    (h109 : ((f 11 9 && (true)) || ((f 9 11 && (true)) || (false))) = false)
    (h110 : ((e 12 9 && (true)) || ((e 9 12 && (true)) || (false))) = false)
    (h111 : ((f 12 9 && (true)) || ((f 9 12 && (true)) || (false))) = false)
    (h112 : ((e 13 9 && (true)) || ((e 9 13 && (true)) || (false))) = false)
    (h113 : ((f 13 9 && (true)) || ((f 9 13 && (true)) || (false))) = false)
    (h114 : ((e 11 10 && (true)) || ((e 10 11 && (true)) || (false))) = false)
    (h115 : ((f 11 10 && (true)) || ((f 10 11 && (true)) || (false))) = false)
    (h116 : ((e 12 10 && (true)) || ((e 10 12 && (true)) || (false))) = false)
    (h117 : ((f 12 10 && (true)) || ((f 10 12 && (true)) || (false))) = false)
    (h118 : ((e 13 10 && (true)) || ((e 10 13 && (true)) || (false))) = false)
    (h119 : ((f 13 10 && (true)) || ((f 10 13 && (true)) || (false))) = false)
    (h120 : ((e 12 11 && (true)) || ((e 11 12 && (true)) || (false))) = false)
    (h121 : ((f 12 11 && (true)) || ((f 11 12 && (true)) || (false))) = false)
    (h122 : ((e 13 11 && (true)) || ((e 11 13 && (true)) || (false))) = false)
    (h123 : ((f 13 11 && (true)) || ((f 11 13 && (true)) || (false))) = false)
    (h124 : ((e 13 12 && (true)) || ((e 12 13 && (true)) || (false))) = false)
    (h125 : ((f 13 12 && (true)) || ((f 12 13 && (true)) || (false))) = false)
    (h126 : PairEq ((e 1 0 && (true)) || ((e 0 1 && (true)) || (false))) ((f 1 0 && (true)) || ((f 0 1 && (true)) || (false))) true false = true)
    (h127 : PairEq ((e 2 0 && (true)) || ((e 0 2 && (true)) || (false))) ((f 2 0 && (true)) || ((f 0 2 && (true)) || (false))) true false = true)
    (h128 : PairEq ((e 2 1 && (true)) || ((e 1 2 && (true)) || (false))) ((f 2 1 && (true)) || ((f 1 2 && (true)) || (false))) true false = true)
    (h129 : PairEq ((e 1 0 && (e 2 0 && (true))) || ((e 0 1 && (e 2 1 && (true))) || ((e 0 2 && (e 1 2 && (true))) || (false)))) ((f 1 0 && (f 2 0 && (true))) || ((f 0 1 && (f 2 1 && (true))) || ((f 0 2 && (f 1 2 && (true))) || (false)))) true false = true)
    (h130 : PairEq ((e 3 0 && (true)) || ((e 0 3 && (true)) || (false))) ((f 3 0 && (true)) || ((f 0 3 && (true)) || (false))) false true = true)
    (h131 : PairEq ((e 3 1 && (true)) || ((e 1 3 && (true)) || (false))) ((f 3 1 && (true)) || ((f 1 3 && (true)) || (false))) true false = true)
    (h132 : PairEq ((e 3 2 && (true)) || ((e 2 3 && (true)) || (false))) ((f 3 2 && (true)) || ((f 2 3 && (true)) || (false))) false true = true)
    (h133 : PairEq ((e 4 1 && (true)) || ((e 1 4 && (true)) || (false))) ((f 4 1 && (true)) || ((f 1 4 && (true)) || (false))) true false = true)
    (h134 : PairEq ((e 4 2 && (true)) || ((e 2 4 && (true)) || (false))) ((f 4 2 && (true)) || ((f 2 4 && (true)) || (false))) false true = true)
    (h135 : PairEq ((e 4 3 && (true)) || ((e 3 4 && (true)) || (false))) ((f 4 3 && (true)) || ((f 3 4 && (true)) || (false))) true false = true)
    (h136 : PairEq ((e 3 1 && (e 4 1 && (true))) || ((e 1 3 && (e 4 3 && (true))) || ((e 1 4 && (e 3 4 && (true))) || (false)))) ((f 3 1 && (f 4 1 && (true))) || ((f 1 3 && (f 4 3 && (true))) || ((f 1 4 && (f 3 4 && (true))) || (false)))) true false = true)
    (h137 : PairEq ((e 5 0 && (true)) || ((e 0 5 && (true)) || (false))) ((f 5 0 && (true)) || ((f 0 5 && (true)) || (false))) false true = true)
    (h138 : PairEq ((e 5 1 && (true)) || ((e 1 5 && (true)) || (false))) ((f 5 1 && (true)) || ((f 1 5 && (true)) || (false))) true false = true)
    (h139 : PairEq ((e 5 2 && (true)) || ((e 2 5 && (true)) || (false))) ((f 5 2 && (true)) || ((f 2 5 && (true)) || (false))) true false = true)
    (h140 : PairEq ((e 2 1 && (e 5 1 && (true))) || ((e 1 2 && (e 5 2 && (true))) || ((e 1 5 && (e 2 5 && (true))) || (false)))) ((f 2 1 && (f 5 1 && (true))) || ((f 1 2 && (f 5 2 && (true))) || ((f 1 5 && (f 2 5 && (true))) || (false)))) true false = true)
    (h141 : PairEq ((e 5 3 && (true)) || ((e 3 5 && (true)) || (false))) ((f 5 3 && (true)) || ((f 3 5 && (true)) || (false))) false true = true)
    (h142 : PairEq ((e 3 0 && (e 5 0 && (true))) || ((e 0 3 && (e 5 3 && (true))) || ((e 0 5 && (e 3 5 && (true))) || (false)))) ((f 3 0 && (f 5 0 && (true))) || ((f 0 3 && (f 5 3 && (true))) || ((f 0 5 && (f 3 5 && (true))) || (false)))) false true = true)
    (h143 : PairEq ((e 6 0 && (true)) || ((e 0 6 && (true)) || (false))) ((f 6 0 && (true)) || ((f 0 6 && (true)) || (false))) true false = true)
    (h144 : PairEq ((e 6 1 && (true)) || ((e 1 6 && (true)) || (false))) ((f 6 1 && (true)) || ((f 1 6 && (true)) || (false))) false true = true)
    (h145 : PairEq ((e 6 2 && (true)) || ((e 2 6 && (true)) || (false))) ((f 6 2 && (true)) || ((f 2 6 && (true)) || (false))) false true = true)
    (h146 : PairEq ((e 6 4 && (true)) || ((e 4 6 && (true)) || (false))) ((f 6 4 && (true)) || ((f 4 6 && (true)) || (false))) false true = true)
    (h147 : PairEq ((e 4 2 && (e 6 2 && (true))) || ((e 2 4 && (e 6 4 && (true))) || ((e 2 6 && (e 4 6 && (true))) || (false)))) ((f 4 2 && (f 6 2 && (true))) || ((f 2 4 && (f 6 4 && (true))) || ((f 2 6 && (f 4 6 && (true))) || (false)))) false true = true)
    (h148 : PairEq ((e 7 0 && (true)) || ((e 0 7 && (true)) || (false))) ((f 7 0 && (true)) || ((f 0 7 && (true)) || (false))) true true = true)
    (h149 : PairEq ((e 1 0 && (e 7 0 && (true))) || ((e 0 1 && (e 7 1 && (true))) || ((e 0 7 && (e 1 7 && (true))) || (false)))) ((f 1 0 && (f 7 0 && (true))) || ((f 0 1 && (f 7 1 && (true))) || ((f 0 7 && (f 1 7 && (true))) || (false)))) true false = true)
    (h150 : PairEq ((e 2 0 && (e 7 0 && (true))) || ((e 0 2 && (e 7 2 && (true))) || ((e 0 7 && (e 2 7 && (true))) || (false)))) ((f 2 0 && (f 7 0 && (true))) || ((f 0 2 && (f 7 2 && (true))) || ((f 0 7 && (f 2 7 && (true))) || (false)))) true false = true)
    (h151 : PairEq ((e 1 0 && (e 2 0 && (e 7 0 && (true)))) || ((e 0 1 && (e 2 1 && (e 7 1 && (true)))) || ((e 0 2 && (e 1 2 && (e 7 2 && (true)))) || ((e 0 7 && (e 1 7 && (e 2 7 && (true)))) || (false))))) ((f 1 0 && (f 2 0 && (f 7 0 && (true)))) || ((f 0 1 && (f 2 1 && (f 7 1 && (true)))) || ((f 0 2 && (f 1 2 && (f 7 2 && (true)))) || ((f 0 7 && (f 1 7 && (f 2 7 && (true)))) || (false))))) true false = true)
    (h152 : PairEq ((e 8 5 && (true)) || ((e 5 8 && (true)) || (false))) ((f 8 5 && (true)) || ((f 5 8 && (true)) || (false))) true true = true)
    (h153 : PairEq ((e 5 0 && (e 8 0 && (true))) || ((e 0 5 && (e 8 5 && (true))) || ((e 0 8 && (e 5 8 && (true))) || (false)))) ((f 5 0 && (f 8 0 && (true))) || ((f 0 5 && (f 8 5 && (true))) || ((f 0 8 && (f 5 8 && (true))) || (false)))) false true = true)
    (h154 : PairEq ((e 5 3 && (e 8 3 && (true))) || ((e 3 5 && (e 8 5 && (true))) || ((e 3 8 && (e 5 8 && (true))) || (false)))) ((f 5 3 && (f 8 3 && (true))) || ((f 3 5 && (f 8 5 && (true))) || ((f 3 8 && (f 5 8 && (true))) || (false)))) false true = true)
    (h155 : PairEq ((e 3 0 && (e 5 0 && (e 8 0 && (true)))) || ((e 0 3 && (e 5 3 && (e 8 3 && (true)))) || ((e 0 5 && (e 3 5 && (e 8 5 && (true)))) || ((e 0 8 && (e 3 8 && (e 5 8 && (true)))) || (false))))) ((f 3 0 && (f 5 0 && (f 8 0 && (true)))) || ((f 0 3 && (f 5 3 && (f 8 3 && (true)))) || ((f 0 5 && (f 3 5 && (f 8 5 && (true)))) || ((f 0 8 && (f 3 8 && (f 5 8 && (true)))) || (false))))) false true = true)
    (h156 : PairEq ((e 9 1 && (true)) || ((e 1 9 && (true)) || (false))) ((f 9 1 && (true)) || ((f 1 9 && (true)) || (false))) true true = true)
    (h157 : PairEq ((e 5 1 && (e 9 1 && (true))) || ((e 1 5 && (e 9 5 && (true))) || ((e 1 9 && (e 5 9 && (true))) || (false)))) ((f 5 1 && (f 9 1 && (true))) || ((f 1 5 && (f 9 5 && (true))) || ((f 1 9 && (f 5 9 && (true))) || (false)))) true false = true)
    (h158 : PairEq ((e 6 1 && (e 9 1 && (true))) || ((e 1 6 && (e 9 6 && (true))) || ((e 1 9 && (e 6 9 && (true))) || (false)))) ((f 6 1 && (f 9 1 && (true))) || ((f 1 6 && (f 9 6 && (true))) || ((f 1 9 && (f 6 9 && (true))) || (false)))) false true = true)
    (h159 : PairEq ((e 10 4 && (true)) || ((e 4 10 && (true)) || (false))) ((f 10 4 && (true)) || ((f 4 10 && (true)) || (false))) true true = true)
    (h160 : PairEq ((e 4 1 && (e 10 1 && (true))) || ((e 1 4 && (e 10 4 && (true))) || ((e 1 10 && (e 4 10 && (true))) || (false)))) ((f 4 1 && (f 10 1 && (true))) || ((f 1 4 && (f 10 4 && (true))) || ((f 1 10 && (f 4 10 && (true))) || (false)))) true false = true)
    (h161 : PairEq ((e 4 2 && (e 10 2 && (true))) || ((e 2 4 && (e 10 4 && (true))) || ((e 2 10 && (e 4 10 && (true))) || (false)))) ((f 4 2 && (f 10 2 && (true))) || ((f 2 4 && (f 10 4 && (true))) || ((f 2 10 && (f 4 10 && (true))) || (false)))) false true = true)
    (h162 : PairEq ((e 11 3 && (true)) || ((e 3 11 && (true)) || (false))) ((f 11 3 && (true)) || ((f 3 11 && (true)) || (false))) true true = true)
    (h163 : PairEq ((e 3 1 && (e 11 1 && (true))) || ((e 1 3 && (e 11 3 && (true))) || ((e 1 11 && (e 3 11 && (true))) || (false)))) ((f 3 1 && (f 11 1 && (true))) || ((f 1 3 && (f 11 3 && (true))) || ((f 1 11 && (f 3 11 && (true))) || (false)))) true false = true)
    (h164 : PairEq ((e 11 4 && (true)) || ((e 4 11 && (true)) || (false))) ((f 11 4 && (true)) || ((f 4 11 && (true)) || (false))) true true = true)
    (h165 : PairEq ((e 4 1 && (e 11 1 && (true))) || ((e 1 4 && (e 11 4 && (true))) || ((e 1 11 && (e 4 11 && (true))) || (false)))) ((f 4 1 && (f 11 1 && (true))) || ((f 1 4 && (f 11 4 && (true))) || ((f 1 11 && (f 4 11 && (true))) || (false)))) true false = true)
    (h166 : PairEq ((e 4 3 && (e 11 3 && (true))) || ((e 3 4 && (e 11 4 && (true))) || ((e 3 11 && (e 4 11 && (true))) || (false)))) ((f 4 3 && (f 11 3 && (true))) || ((f 3 4 && (f 11 4 && (true))) || ((f 3 11 && (f 4 11 && (true))) || (false)))) true true = true)
    (h167 : PairEq ((e 3 1 && (e 4 1 && (e 11 1 && (true)))) || ((e 1 3 && (e 4 3 && (e 11 3 && (true)))) || ((e 1 4 && (e 3 4 && (e 11 4 && (true)))) || ((e 1 11 && (e 3 11 && (e 4 11 && (true)))) || (false))))) ((f 3 1 && (f 4 1 && (f 11 1 && (true)))) || ((f 1 3 && (f 4 3 && (f 11 3 && (true)))) || ((f 1 4 && (f 3 4 && (f 11 4 && (true)))) || ((f 1 11 && (f 3 11 && (f 4 11 && (true)))) || (false))))) true false = true)
    (h168 : PairEq ((e 11 6 && (true)) || ((e 6 11 && (true)) || (false))) ((f 11 6 && (true)) || ((f 6 11 && (true)) || (false))) true true = true)
    (h169 : PairEq ((e 6 3 && (e 11 3 && (true))) || ((e 3 6 && (e 11 6 && (true))) || ((e 3 11 && (e 6 11 && (true))) || (false)))) ((f 6 3 && (f 11 3 && (true))) || ((f 3 6 && (f 11 6 && (true))) || ((f 3 11 && (f 6 11 && (true))) || (false)))) false true = true)
    (h170 : PairEq ((e 6 4 && (e 11 4 && (true))) || ((e 4 6 && (e 11 6 && (true))) || ((e 4 11 && (e 6 11 && (true))) || (false)))) ((f 6 4 && (f 11 4 && (true))) || ((f 4 6 && (f 11 6 && (true))) || ((f 4 11 && (f 6 11 && (true))) || (false)))) false true = true)
    (h171 : PairEq ((e 4 3 && (e 6 3 && (e 11 3 && (true)))) || ((e 3 4 && (e 6 4 && (e 11 4 && (true)))) || ((e 3 6 && (e 4 6 && (e 11 6 && (true)))) || ((e 3 11 && (e 4 11 && (e 6 11 && (true)))) || (false))))) ((f 4 3 && (f 6 3 && (f 11 3 && (true)))) || ((f 3 4 && (f 6 4 && (f 11 4 && (true)))) || ((f 3 6 && (f 4 6 && (f 11 6 && (true)))) || ((f 3 11 && (f 4 11 && (f 6 11 && (true)))) || (false))))) false true = true)
    (h172 : PairEq ((e 10 4 && (e 11 4 && (true))) || ((e 4 10 && (e 11 10 && (true))) || ((e 4 11 && (e 10 11 && (true))) || (false)))) ((f 10 4 && (f 11 4 && (true))) || ((f 4 10 && (f 11 10 && (true))) || ((f 4 11 && (f 10 11 && (true))) || (false)))) true false = true)
    (h173 : PairEq ((e 4 1 && (e 10 1 && (e 11 1 && (true)))) || ((e 1 4 && (e 10 4 && (e 11 4 && (true)))) || ((e 1 10 && (e 4 10 && (e 11 10 && (true)))) || ((e 1 11 && (e 4 11 && (e 10 11 && (true)))) || (false))))) ((f 4 1 && (f 10 1 && (f 11 1 && (true)))) || ((f 1 4 && (f 10 4 && (f 11 4 && (true)))) || ((f 1 10 && (f 4 10 && (f 11 10 && (true)))) || ((f 1 11 && (f 4 11 && (f 10 11 && (true)))) || (false))))) true false = true)
    (h174 : PairEq ((e 12 0 && (true)) || ((e 0 12 && (true)) || (false))) ((f 12 0 && (true)) || ((f 0 12 && (true)) || (false))) true true = true)
    (h175 : PairEq ((e 12 1 && (true)) || ((e 1 12 && (true)) || (false))) ((f 12 1 && (true)) || ((f 1 12 && (true)) || (false))) true true = true)
    (h176 : PairEq ((e 1 0 && (e 12 0 && (true))) || ((e 0 1 && (e 12 1 && (true))) || ((e 0 12 && (e 1 12 && (true))) || (false)))) ((f 1 0 && (f 12 0 && (true))) || ((f 0 1 && (f 12 1 && (true))) || ((f 0 12 && (f 1 12 && (true))) || (false)))) true true = true)
    (h177 : PairEq ((e 2 0 && (e 12 0 && (true))) || ((e 0 2 && (e 12 2 && (true))) || ((e 0 12 && (e 2 12 && (true))) || (false)))) ((f 2 0 && (f 12 0 && (true))) || ((f 0 2 && (f 12 2 && (true))) || ((f 0 12 && (f 2 12 && (true))) || (false)))) true false = true)
    (h178 : PairEq ((e 1 0 && (e 2 0 && (e 12 0 && (true)))) || ((e 0 1 && (e 2 1 && (e 12 1 && (true)))) || ((e 0 2 && (e 1 2 && (e 12 2 && (true)))) || ((e 0 12 && (e 1 12 && (e 2 12 && (true)))) || (false))))) ((f 1 0 && (f 2 0 && (f 12 0 && (true)))) || ((f 0 1 && (f 2 1 && (f 12 1 && (true)))) || ((f 0 2 && (f 1 2 && (f 12 2 && (true)))) || ((f 0 12 && (f 1 12 && (f 2 12 && (true)))) || (false))))) true false = true)
    (h179 : PairEq ((e 5 1 && (e 12 1 && (true))) || ((e 1 5 && (e 12 5 && (true))) || ((e 1 12 && (e 5 12 && (true))) || (false)))) ((f 5 1 && (f 12 1 && (true))) || ((f 1 5 && (f 12 5 && (true))) || ((f 1 12 && (f 5 12 && (true))) || (false)))) true false = true)
    (h180 : PairEq ((e 7 0 && (e 12 0 && (true))) || ((e 0 7 && (e 12 7 && (true))) || ((e 0 12 && (e 7 12 && (true))) || (false)))) ((f 7 0 && (f 12 0 && (true))) || ((f 0 7 && (f 12 7 && (true))) || ((f 0 12 && (f 7 12 && (true))) || (false)))) true false = true)
    (h181 : PairEq ((e 1 0 && (e 7 0 && (e 12 0 && (true)))) || ((e 0 1 && (e 7 1 && (e 12 1 && (true)))) || ((e 0 7 && (e 1 7 && (e 12 7 && (true)))) || ((e 0 12 && (e 1 12 && (e 7 12 && (true)))) || (false))))) ((f 1 0 && (f 7 0 && (f 12 0 && (true)))) || ((f 0 1 && (f 7 1 && (f 12 1 && (true)))) || ((f 0 7 && (f 1 7 && (f 12 7 && (true)))) || ((f 0 12 && (f 1 12 && (f 7 12 && (true)))) || (false))))) true false = true)
    (h182 : PairEq ((e 2 0 && (e 7 0 && (e 12 0 && (true)))) || ((e 0 2 && (e 7 2 && (e 12 2 && (true)))) || ((e 0 7 && (e 2 7 && (e 12 7 && (true)))) || ((e 0 12 && (e 2 12 && (e 7 12 && (true)))) || (false))))) ((f 2 0 && (f 7 0 && (f 12 0 && (true)))) || ((f 0 2 && (f 7 2 && (f 12 2 && (true)))) || ((f 0 7 && (f 2 7 && (f 12 7 && (true)))) || ((f 0 12 && (f 2 12 && (f 7 12 && (true)))) || (false))))) true false = true)
    (h183 : PairEq ((e 1 0 && (e 2 0 && (e 7 0 && (e 12 0 && (true))))) || ((e 0 1 && (e 2 1 && (e 7 1 && (e 12 1 && (true))))) || ((e 0 2 && (e 1 2 && (e 7 2 && (e 12 2 && (true))))) || ((e 0 7 && (e 1 7 && (e 2 7 && (e 12 7 && (true))))) || ((e 0 12 && (e 1 12 && (e 2 12 && (e 7 12 && (true))))) || (false)))))) ((f 1 0 && (f 2 0 && (f 7 0 && (f 12 0 && (true))))) || ((f 0 1 && (f 2 1 && (f 7 1 && (f 12 1 && (true))))) || ((f 0 2 && (f 1 2 && (f 7 2 && (f 12 2 && (true))))) || ((f 0 7 && (f 1 7 && (f 2 7 && (f 12 7 && (true))))) || ((f 0 12 && (f 1 12 && (f 2 12 && (f 7 12 && (true))))) || (false)))))) true false = true)
    (h184 : PairEq ((e 9 1 && (e 12 1 && (true))) || ((e 1 9 && (e 12 9 && (true))) || ((e 1 12 && (e 9 12 && (true))) || (false)))) ((f 9 1 && (f 12 1 && (true))) || ((f 1 9 && (f 12 9 && (true))) || ((f 1 12 && (f 9 12 && (true))) || (false)))) true false = true)
    (h185 : PairEq ((e 5 1 && (e 9 1 && (e 12 1 && (true)))) || ((e 1 5 && (e 9 5 && (e 12 5 && (true)))) || ((e 1 9 && (e 5 9 && (e 12 9 && (true)))) || ((e 1 12 && (e 5 12 && (e 9 12 && (true)))) || (false))))) ((f 5 1 && (f 9 1 && (f 12 1 && (true)))) || ((f 1 5 && (f 9 5 && (f 12 5 && (true)))) || ((f 1 9 && (f 5 9 && (f 12 9 && (true)))) || ((f 1 12 && (f 5 12 && (f 9 12 && (true)))) || (false))))) true false = true)
    (h186 : PairEq ((e 13 3 && (true)) || ((e 3 13 && (true)) || (false))) ((f 13 3 && (true)) || ((f 3 13 && (true)) || (false))) true true = true)
    (h187 : PairEq ((e 3 1 && (e 13 1 && (true))) || ((e 1 3 && (e 13 3 && (true))) || ((e 1 13 && (e 3 13 && (true))) || (false)))) ((f 3 1 && (f 13 1 && (true))) || ((f 1 3 && (f 13 3 && (true))) || ((f 1 13 && (f 3 13 && (true))) || (false)))) true false = true)
    (h188 : PairEq ((e 4 3 && (e 13 3 && (true))) || ((e 3 4 && (e 13 4 && (true))) || ((e 3 13 && (e 4 13 && (true))) || (false)))) ((f 4 3 && (f 13 3 && (true))) || ((f 3 4 && (f 13 4 && (true))) || ((f 3 13 && (f 4 13 && (true))) || (false)))) true false = true)
    (h189 : PairEq ((e 3 1 && (e 4 1 && (e 13 1 && (true)))) || ((e 1 3 && (e 4 3 && (e 13 3 && (true)))) || ((e 1 4 && (e 3 4 && (e 13 4 && (true)))) || ((e 1 13 && (e 3 13 && (e 4 13 && (true)))) || (false))))) ((f 3 1 && (f 4 1 && (f 13 1 && (true)))) || ((f 1 3 && (f 4 3 && (f 13 3 && (true)))) || ((f 1 4 && (f 3 4 && (f 13 4 && (true)))) || ((f 1 13 && (f 3 13 && (f 4 13 && (true)))) || (false))))) true false = true)
    (h190 : PairEq ((e 13 7 && (true)) || ((e 7 13 && (true)) || (false))) ((f 13 7 && (true)) || ((f 7 13 && (true)) || (false))) true true = true)
    (h191 : PairEq ((e 7 0 && (e 13 0 && (true))) || ((e 0 7 && (e 13 7 && (true))) || ((e 0 13 && (e 7 13 && (true))) || (false)))) ((f 7 0 && (f 13 0 && (true))) || ((f 0 7 && (f 13 7 && (true))) || ((f 0 13 && (f 7 13 && (true))) || (false)))) false true = true)
    (h192 : PairEq ((e 11 3 && (e 13 3 && (true))) || ((e 3 11 && (e 13 11 && (true))) || ((e 3 13 && (e 11 13 && (true))) || (false)))) ((f 11 3 && (f 13 3 && (true))) || ((f 3 11 && (f 13 11 && (true))) || ((f 3 13 && (f 11 13 && (true))) || (false)))) true false = true)
    (h193 : PairEq ((e 3 1 && (e 11 1 && (e 13 1 && (true)))) || ((e 1 3 && (e 11 3 && (e 13 3 && (true)))) || ((e 1 11 && (e 3 11 && (e 13 11 && (true)))) || ((e 1 13 && (e 3 13 && (e 11 13 && (true)))) || (false))))) ((f 3 1 && (f 11 1 && (f 13 1 && (true)))) || ((f 1 3 && (f 11 3 && (f 13 3 && (true)))) || ((f 1 11 && (f 3 11 && (f 13 11 && (true)))) || ((f 1 13 && (f 3 13 && (f 11 13 && (true)))) || (false))))) true false = true)
    (h194 : PairEq ((e 4 3 && (e 11 3 && (e 13 3 && (true)))) || ((e 3 4 && (e 11 4 && (e 13 4 && (true)))) || ((e 3 11 && (e 4 11 && (e 13 11 && (true)))) || ((e 3 13 && (e 4 13 && (e 11 13 && (true)))) || (false))))) ((f 4 3 && (f 11 3 && (f 13 3 && (true)))) || ((f 3 4 && (f 11 4 && (f 13 4 && (true)))) || ((f 3 11 && (f 4 11 && (f 13 11 && (true)))) || ((f 3 13 && (f 4 13 && (f 11 13 && (true)))) || (false))))) true false = true)
    (h195 : PairEq ((e 3 1 && (e 4 1 && (e 11 1 && (e 13 1 && (true))))) || ((e 1 3 && (e 4 3 && (e 11 3 && (e 13 3 && (true))))) || ((e 1 4 && (e 3 4 && (e 11 4 && (e 13 4 && (true))))) || ((e 1 11 && (e 3 11 && (e 4 11 && (e 13 11 && (true))))) || ((e 1 13 && (e 3 13 && (e 4 13 && (e 11 13 && (true))))) || (false)))))) ((f 3 1 && (f 4 1 && (f 11 1 && (f 13 1 && (true))))) || ((f 1 3 && (f 4 3 && (f 11 3 && (f 13 3 && (true))))) || ((f 1 4 && (f 3 4 && (f 11 4 && (f 13 4 && (true))))) || ((f 1 11 && (f 3 11 && (f 4 11 && (f 13 11 && (true))))) || ((f 1 13 && (f 3 13 && (f 4 13 && (f 11 13 && (true))))) || (false)))))) true false = true)
    (h196 : ((e 1 0 && (e 3 0 && (true))) || ((e 0 1 && (e 3 1 && (true))) || ((e 0 3 && (e 1 3 && (true))) || (false)))) = false)
    (h197 : ((f 1 0 && (f 3 0 && (true))) || ((f 0 1 && (f 3 1 && (true))) || ((f 0 3 && (f 1 3 && (true))) || (false)))) = false)
    (h198 : ((e 2 0 && (e 3 0 && (true))) || ((e 0 2 && (e 3 2 && (true))) || ((e 0 3 && (e 2 3 && (true))) || (false)))) = false)
    (h199 : ((f 2 0 && (f 3 0 && (true))) || ((f 0 2 && (f 3 2 && (true))) || ((f 0 3 && (f 2 3 && (true))) || (false)))) = false)
    (h200 : ((e 2 1 && (e 3 1 && (true))) || ((e 1 2 && (e 3 2 && (true))) || ((e 1 3 && (e 2 3 && (true))) || (false)))) = false)
    (h201 : ((f 2 1 && (f 3 1 && (true))) || ((f 1 2 && (f 3 2 && (true))) || ((f 1 3 && (f 2 3 && (true))) || (false)))) = false)
    (h202 : ((e 1 0 && (e 4 0 && (true))) || ((e 0 1 && (e 4 1 && (true))) || ((e 0 4 && (e 1 4 && (true))) || (false)))) = false)
    (h203 : ((f 1 0 && (f 4 0 && (true))) || ((f 0 1 && (f 4 1 && (true))) || ((f 0 4 && (f 1 4 && (true))) || (false)))) = false)
    (h204 : ((e 2 0 && (e 4 0 && (true))) || ((e 0 2 && (e 4 2 && (true))) || ((e 0 4 && (e 2 4 && (true))) || (false)))) = false)
    (h205 : ((f 2 0 && (f 4 0 && (true))) || ((f 0 2 && (f 4 2 && (true))) || ((f 0 4 && (f 2 4 && (true))) || (false)))) = false)
    (h206 : ((e 2 1 && (e 4 1 && (true))) || ((e 1 2 && (e 4 2 && (true))) || ((e 1 4 && (e 2 4 && (true))) || (false)))) = false)
    (h207 : ((f 2 1 && (f 4 1 && (true))) || ((f 1 2 && (f 4 2 && (true))) || ((f 1 4 && (f 2 4 && (true))) || (false)))) = false)
    (h208 : ((e 3 0 && (e 4 0 && (true))) || ((e 0 3 && (e 4 3 && (true))) || ((e 0 4 && (e 3 4 && (true))) || (false)))) = false)
    (h209 : ((f 3 0 && (f 4 0 && (true))) || ((f 0 3 && (f 4 3 && (true))) || ((f 0 4 && (f 3 4 && (true))) || (false)))) = false)
    (h210 : ((e 3 2 && (e 4 2 && (true))) || ((e 2 3 && (e 4 3 && (true))) || ((e 2 4 && (e 3 4 && (true))) || (false)))) = false)
    (h211 : ((f 3 2 && (f 4 2 && (true))) || ((f 2 3 && (f 4 3 && (true))) || ((f 2 4 && (f 3 4 && (true))) || (false)))) = false)
    (h212 : ((e 1 0 && (e 5 0 && (true))) || ((e 0 1 && (e 5 1 && (true))) || ((e 0 5 && (e 1 5 && (true))) || (false)))) = false)
    (h213 : ((f 1 0 && (f 5 0 && (true))) || ((f 0 1 && (f 5 1 && (true))) || ((f 0 5 && (f 1 5 && (true))) || (false)))) = false)
    (h214 : ((e 2 0 && (e 5 0 && (true))) || ((e 0 2 && (e 5 2 && (true))) || ((e 0 5 && (e 2 5 && (true))) || (false)))) = false)
    (h215 : ((f 2 0 && (f 5 0 && (true))) || ((f 0 2 && (f 5 2 && (true))) || ((f 0 5 && (f 2 5 && (true))) || (false)))) = false)
    (h216 : ((e 3 1 && (e 5 1 && (true))) || ((e 1 3 && (e 5 3 && (true))) || ((e 1 5 && (e 3 5 && (true))) || (false)))) = false)
    (h217 : ((f 3 1 && (f 5 1 && (true))) || ((f 1 3 && (f 5 3 && (true))) || ((f 1 5 && (f 3 5 && (true))) || (false)))) = false)
    (h218 : ((e 3 2 && (e 5 2 && (true))) || ((e 2 3 && (e 5 3 && (true))) || ((e 2 5 && (e 3 5 && (true))) || (false)))) = false)
    (h219 : ((f 3 2 && (f 5 2 && (true))) || ((f 2 3 && (f 5 3 && (true))) || ((f 2 5 && (f 3 5 && (true))) || (false)))) = false)
    (h220 : ((e 4 1 && (e 5 1 && (true))) || ((e 1 4 && (e 5 4 && (true))) || ((e 1 5 && (e 4 5 && (true))) || (false)))) = false)
    (h221 : ((f 4 1 && (f 5 1 && (true))) || ((f 1 4 && (f 5 4 && (true))) || ((f 1 5 && (f 4 5 && (true))) || (false)))) = false)
    (h222 : ((e 4 2 && (e 5 2 && (true))) || ((e 2 4 && (e 5 4 && (true))) || ((e 2 5 && (e 4 5 && (true))) || (false)))) = false)
    (h223 : ((f 4 2 && (f 5 2 && (true))) || ((f 2 4 && (f 5 4 && (true))) || ((f 2 5 && (f 4 5 && (true))) || (false)))) = false)
    (h224 : ((e 4 3 && (e 5 3 && (true))) || ((e 3 4 && (e 5 4 && (true))) || ((e 3 5 && (e 4 5 && (true))) || (false)))) = false)
    (h225 : ((f 4 3 && (f 5 3 && (true))) || ((f 3 4 && (f 5 4 && (true))) || ((f 3 5 && (f 4 5 && (true))) || (false)))) = false)
    (h226 : ((e 1 0 && (e 6 0 && (true))) || ((e 0 1 && (e 6 1 && (true))) || ((e 0 6 && (e 1 6 && (true))) || (false)))) = false)
    (h227 : ((f 1 0 && (f 6 0 && (true))) || ((f 0 1 && (f 6 1 && (true))) || ((f 0 6 && (f 1 6 && (true))) || (false)))) = false)
    (h228 : ((e 2 0 && (e 6 0 && (true))) || ((e 0 2 && (e 6 2 && (true))) || ((e 0 6 && (e 2 6 && (true))) || (false)))) = false)
    (h229 : ((f 2 0 && (f 6 0 && (true))) || ((f 0 2 && (f 6 2 && (true))) || ((f 0 6 && (f 2 6 && (true))) || (false)))) = false)
    (h230 : ((e 2 1 && (e 6 1 && (true))) || ((e 1 2 && (e 6 2 && (true))) || ((e 1 6 && (e 2 6 && (true))) || (false)))) = false)
    (h231 : ((f 2 1 && (f 6 1 && (true))) || ((f 1 2 && (f 6 2 && (true))) || ((f 1 6 && (f 2 6 && (true))) || (false)))) = false)
    (h232 : ((e 3 0 && (e 6 0 && (true))) || ((e 0 3 && (e 6 3 && (true))) || ((e 0 6 && (e 3 6 && (true))) || (false)))) = false)
    (h233 : ((f 3 0 && (f 6 0 && (true))) || ((f 0 3 && (f 6 3 && (true))) || ((f 0 6 && (f 3 6 && (true))) || (false)))) = false)
    (h234 : ((e 3 1 && (e 6 1 && (true))) || ((e 1 3 && (e 6 3 && (true))) || ((e 1 6 && (e 3 6 && (true))) || (false)))) = false)
    (h235 : ((f 3 1 && (f 6 1 && (true))) || ((f 1 3 && (f 6 3 && (true))) || ((f 1 6 && (f 3 6 && (true))) || (false)))) = false)
    (h236 : ((e 3 2 && (e 6 2 && (true))) || ((e 2 3 && (e 6 3 && (true))) || ((e 2 6 && (e 3 6 && (true))) || (false)))) = false)
    (h237 : ((f 3 2 && (f 6 2 && (true))) || ((f 2 3 && (f 6 3 && (true))) || ((f 2 6 && (f 3 6 && (true))) || (false)))) = false)
    (h238 : ((e 4 0 && (e 6 0 && (true))) || ((e 0 4 && (e 6 4 && (true))) || ((e 0 6 && (e 4 6 && (true))) || (false)))) = false)
    (h239 : ((f 4 0 && (f 6 0 && (true))) || ((f 0 4 && (f 6 4 && (true))) || ((f 0 6 && (f 4 6 && (true))) || (false)))) = false)
    (h240 : ((e 4 1 && (e 6 1 && (true))) || ((e 1 4 && (e 6 4 && (true))) || ((e 1 6 && (e 4 6 && (true))) || (false)))) = false)
    (h241 : ((f 4 1 && (f 6 1 && (true))) || ((f 1 4 && (f 6 4 && (true))) || ((f 1 6 && (f 4 6 && (true))) || (false)))) = false)
    (h242 : ((e 4 3 && (e 6 3 && (true))) || ((e 3 4 && (e 6 4 && (true))) || ((e 3 6 && (e 4 6 && (true))) || (false)))) = false)
    (h243 : ((f 4 3 && (f 6 3 && (true))) || ((f 3 4 && (f 6 4 && (true))) || ((f 3 6 && (f 4 6 && (true))) || (false)))) = false)
    (h244 : ((e 5 0 && (e 6 0 && (true))) || ((e 0 5 && (e 6 5 && (true))) || ((e 0 6 && (e 5 6 && (true))) || (false)))) = false)
    (h245 : ((f 5 0 && (f 6 0 && (true))) || ((f 0 5 && (f 6 5 && (true))) || ((f 0 6 && (f 5 6 && (true))) || (false)))) = false)
    (h246 : ((e 5 1 && (e 6 1 && (true))) || ((e 1 5 && (e 6 5 && (true))) || ((e 1 6 && (e 5 6 && (true))) || (false)))) = false)
    (h247 : ((f 5 1 && (f 6 1 && (true))) || ((f 1 5 && (f 6 5 && (true))) || ((f 1 6 && (f 5 6 && (true))) || (false)))) = false)
    (h248 : ((e 5 2 && (e 6 2 && (true))) || ((e 2 5 && (e 6 5 && (true))) || ((e 2 6 && (e 5 6 && (true))) || (false)))) = false)
    (h249 : ((f 5 2 && (f 6 2 && (true))) || ((f 2 5 && (f 6 5 && (true))) || ((f 2 6 && (f 5 6 && (true))) || (false)))) = false)
    (h250 : ((e 3 0 && (e 7 0 && (true))) || ((e 0 3 && (e 7 3 && (true))) || ((e 0 7 && (e 3 7 && (true))) || (false)))) = false)
    (h251 : ((f 3 0 && (f 7 0 && (true))) || ((f 0 3 && (f 7 3 && (true))) || ((f 0 7 && (f 3 7 && (true))) || (false)))) = false)
    (h252 : ((e 5 0 && (e 7 0 && (true))) || ((e 0 5 && (e 7 5 && (true))) || ((e 0 7 && (e 5 7 && (true))) || (false)))) = false)
    (h253 : ((f 5 0 && (f 7 0 && (true))) || ((f 0 5 && (f 7 5 && (true))) || ((f 0 7 && (f 5 7 && (true))) || (false)))) = false)
    (h254 : ((e 6 0 && (e 7 0 && (true))) || ((e 0 6 && (e 7 6 && (true))) || ((e 0 7 && (e 6 7 && (true))) || (false)))) = false)
    (h255 : ((f 6 0 && (f 7 0 && (true))) || ((f 0 6 && (f 7 6 && (true))) || ((f 0 7 && (f 6 7 && (true))) || (false)))) = false)
    (h256 : ((e 5 1 && (e 8 1 && (true))) || ((e 1 5 && (e 8 5 && (true))) || ((e 1 8 && (e 5 8 && (true))) || (false)))) = false)
    (h257 : ((f 5 1 && (f 8 1 && (true))) || ((f 1 5 && (f 8 5 && (true))) || ((f 1 8 && (f 5 8 && (true))) || (false)))) = false)
    (h258 : ((e 5 2 && (e 8 2 && (true))) || ((e 2 5 && (e 8 5 && (true))) || ((e 2 8 && (e 5 8 && (true))) || (false)))) = false)
    (h259 : ((f 5 2 && (f 8 2 && (true))) || ((f 2 5 && (f 8 5 && (true))) || ((f 2 8 && (f 5 8 && (true))) || (false)))) = false)
    (h260 : ((e 1 0 && (e 9 0 && (true))) || ((e 0 1 && (e 9 1 && (true))) || ((e 0 9 && (e 1 9 && (true))) || (false)))) = false)
    (h261 : ((f 1 0 && (f 9 0 && (true))) || ((f 0 1 && (f 9 1 && (true))) || ((f 0 9 && (f 1 9 && (true))) || (false)))) = false)
    (h262 : ((e 2 1 && (e 9 1 && (true))) || ((e 1 2 && (e 9 2 && (true))) || ((e 1 9 && (e 2 9 && (true))) || (false)))) = false)
    (h263 : ((f 2 1 && (f 9 1 && (true))) || ((f 1 2 && (f 9 2 && (true))) || ((f 1 9 && (f 2 9 && (true))) || (false)))) = false)
    (h264 : ((e 3 1 && (e 9 1 && (true))) || ((e 1 3 && (e 9 3 && (true))) || ((e 1 9 && (e 3 9 && (true))) || (false)))) = false)
    (h265 : ((f 3 1 && (f 9 1 && (true))) || ((f 1 3 && (f 9 3 && (true))) || ((f 1 9 && (f 3 9 && (true))) || (false)))) = false)
    (h266 : ((e 4 1 && (e 9 1 && (true))) || ((e 1 4 && (e 9 4 && (true))) || ((e 1 9 && (e 4 9 && (true))) || (false)))) = false)
    (h267 : ((f 4 1 && (f 9 1 && (true))) || ((f 1 4 && (f 9 4 && (true))) || ((f 1 9 && (f 4 9 && (true))) || (false)))) = false)
    (h268 : ((e 4 3 && (e 10 3 && (true))) || ((e 3 4 && (e 10 4 && (true))) || ((e 3 10 && (e 4 10 && (true))) || (false)))) = false)
    (h269 : ((f 4 3 && (f 10 3 && (true))) || ((f 3 4 && (f 10 4 && (true))) || ((f 3 10 && (f 4 10 && (true))) || (false)))) = false)
    (h270 : ((e 6 4 && (e 10 4 && (true))) || ((e 4 6 && (e 10 6 && (true))) || ((e 4 10 && (e 6 10 && (true))) || (false)))) = false)
    (h271 : ((f 6 4 && (f 10 4 && (true))) || ((f 4 6 && (f 10 6 && (true))) || ((f 4 10 && (f 6 10 && (true))) || (false)))) = false)
    (h272 : ((e 3 0 && (e 11 0 && (true))) || ((e 0 3 && (e 11 3 && (true))) || ((e 0 11 && (e 3 11 && (true))) || (false)))) = false)
    (h273 : ((f 3 0 && (f 11 0 && (true))) || ((f 0 3 && (f 11 3 && (true))) || ((f 0 11 && (f 3 11 && (true))) || (false)))) = false)
    (h274 : ((e 3 2 && (e 11 2 && (true))) || ((e 2 3 && (e 11 3 && (true))) || ((e 2 11 && (e 3 11 && (true))) || (false)))) = false)
    (h275 : ((f 3 2 && (f 11 2 && (true))) || ((f 2 3 && (f 11 3 && (true))) || ((f 2 11 && (f 3 11 && (true))) || (false)))) = false)
    (h276 : ((e 4 2 && (e 11 2 && (true))) || ((e 2 4 && (e 11 4 && (true))) || ((e 2 11 && (e 4 11 && (true))) || (false)))) = false)
    (h277 : ((f 4 2 && (f 11 2 && (true))) || ((f 2 4 && (f 11 4 && (true))) || ((f 2 11 && (f 4 11 && (true))) || (false)))) = false)
    (h278 : ((e 5 3 && (e 11 3 && (true))) || ((e 3 5 && (e 11 5 && (true))) || ((e 3 11 && (e 5 11 && (true))) || (false)))) = false)
    (h279 : ((f 5 3 && (f 11 3 && (true))) || ((f 3 5 && (f 11 5 && (true))) || ((f 3 11 && (f 5 11 && (true))) || (false)))) = false)
    (h280 : ((e 6 0 && (e 11 0 && (true))) || ((e 0 6 && (e 11 6 && (true))) || ((e 0 11 && (e 6 11 && (true))) || (false)))) = false)
    (h281 : ((f 6 0 && (f 11 0 && (true))) || ((f 0 6 && (f 11 6 && (true))) || ((f 0 11 && (f 6 11 && (true))) || (false)))) = false)
    (h282 : ((e 6 1 && (e 11 1 && (true))) || ((e 1 6 && (e 11 6 && (true))) || ((e 1 11 && (e 6 11 && (true))) || (false)))) = false)
    (h283 : ((f 6 1 && (f 11 1 && (true))) || ((f 1 6 && (f 11 6 && (true))) || ((f 1 11 && (f 6 11 && (true))) || (false)))) = false)
    (h284 : ((e 6 2 && (e 11 2 && (true))) || ((e 2 6 && (e 11 6 && (true))) || ((e 2 11 && (e 6 11 && (true))) || (false)))) = false)
    (h285 : ((f 6 2 && (f 11 2 && (true))) || ((f 2 6 && (f 11 6 && (true))) || ((f 2 11 && (f 6 11 && (true))) || (false)))) = false)
    (h286 : ((e 2 1 && (e 12 1 && (true))) || ((e 1 2 && (e 12 2 && (true))) || ((e 1 12 && (e 2 12 && (true))) || (false)))) = false)
    (h287 : ((f 2 1 && (f 12 1 && (true))) || ((f 1 2 && (f 12 2 && (true))) || ((f 1 12 && (f 2 12 && (true))) || (false)))) = false)
    (h288 : ((e 3 0 && (e 12 0 && (true))) || ((e 0 3 && (e 12 3 && (true))) || ((e 0 12 && (e 3 12 && (true))) || (false)))) = false)
    (h289 : ((f 3 0 && (f 12 0 && (true))) || ((f 0 3 && (f 12 3 && (true))) || ((f 0 12 && (f 3 12 && (true))) || (false)))) = false)
    (h290 : ((e 3 1 && (e 12 1 && (true))) || ((e 1 3 && (e 12 3 && (true))) || ((e 1 12 && (e 3 12 && (true))) || (false)))) = false)
    (h291 : ((f 3 1 && (f 12 1 && (true))) || ((f 1 3 && (f 12 3 && (true))) || ((f 1 12 && (f 3 12 && (true))) || (false)))) = false)
    (h292 : ((e 4 1 && (e 12 1 && (true))) || ((e 1 4 && (e 12 4 && (true))) || ((e 1 12 && (e 4 12 && (true))) || (false)))) = false)
    (h293 : ((f 4 1 && (f 12 1 && (true))) || ((f 1 4 && (f 12 4 && (true))) || ((f 1 12 && (f 4 12 && (true))) || (false)))) = false)
    (h294 : ((e 5 0 && (e 12 0 && (true))) || ((e 0 5 && (e 12 5 && (true))) || ((e 0 12 && (e 5 12 && (true))) || (false)))) = false)
    (h295 : ((f 5 0 && (f 12 0 && (true))) || ((f 0 5 && (f 12 5 && (true))) || ((f 0 12 && (f 5 12 && (true))) || (false)))) = false)
    (h296 : ((e 6 0 && (e 12 0 && (true))) || ((e 0 6 && (e 12 6 && (true))) || ((e 0 12 && (e 6 12 && (true))) || (false)))) = false)
    (h297 : ((f 6 0 && (f 12 0 && (true))) || ((f 0 6 && (f 12 6 && (true))) || ((f 0 12 && (f 6 12 && (true))) || (false)))) = false)
    (h298 : ((e 6 1 && (e 12 1 && (true))) || ((e 1 6 && (e 12 6 && (true))) || ((e 1 12 && (e 6 12 && (true))) || (false)))) = false)
    (h299 : ((f 6 1 && (f 12 1 && (true))) || ((f 1 6 && (f 12 6 && (true))) || ((f 1 12 && (f 6 12 && (true))) || (false)))) = false)
    (h300 : ((e 3 0 && (e 13 0 && (true))) || ((e 0 3 && (e 13 3 && (true))) || ((e 0 13 && (e 3 13 && (true))) || (false)))) = false)
    (h301 : ((f 3 0 && (f 13 0 && (true))) || ((f 0 3 && (f 13 3 && (true))) || ((f 0 13 && (f 3 13 && (true))) || (false)))) = false)
    (h302 : ((e 3 2 && (e 13 2 && (true))) || ((e 2 3 && (e 13 3 && (true))) || ((e 2 13 && (e 3 13 && (true))) || (false)))) = false)
    (h303 : ((f 3 2 && (f 13 2 && (true))) || ((f 2 3 && (f 13 3 && (true))) || ((f 2 13 && (f 3 13 && (true))) || (false)))) = false)
    (h304 : ((e 5 3 && (e 13 3 && (true))) || ((e 3 5 && (e 13 5 && (true))) || ((e 3 13 && (e 5 13 && (true))) || (false)))) = false)
    (h305 : ((f 5 3 && (f 13 3 && (true))) || ((f 3 5 && (f 13 5 && (true))) || ((f 3 13 && (f 5 13 && (true))) || (false)))) = false)
    (h306 : ((e 7 3 && (e 13 3 && (true))) || ((e 3 7 && (e 13 7 && (true))) || ((e 3 13 && (e 7 13 && (true))) || (false)))) = false)
    (h307 : ((f 7 3 && (f 13 3 && (true))) || ((f 3 7 && (f 13 7 && (true))) || ((f 3 13 && (f 7 13 && (true))) || (false)))) = false)
    (h308 : (f 0 5 && (f 5 2 && (f 2 3 && (f 3 0)))) = false)
    (h309 : (e 0 5 && (e 5 1 && (e 1 0))) = false)
    (h310 : (f 1 2 && (f 2 4 && (f 4 6 && (f 6 1)))) = false)
    (h311 : (e 4 6 && (e 6 11 && (e 11 4))) = false)
    (h312 : (f 0 6 && (f 6 1 && (f 1 2 && (f 2 3 && (f 3 0))))) = false)
    (h313 : (e 2 4 && (e 4 2)) = false)
    (h314 : (f 0 6 && (f 6 1 && (f 1 3 && (f 3 0)))) = false)
    (h315 : (f 2 6 && (f 6 1 && (f 1 2))) = false)
    (h316 : (e 1 2 && (e 2 5 && (e 5 1))) = false)
    (h317 : (f 0 3 && (f 3 2 && (f 2 4 && (f 4 6 && (f 6 0))))) = false)
    (h318 : (e 3 2 && (e 2 4 && (e 4 3))) = false)
    (h319 : (f 11 4 && (f 4 11)) = false)
    (h320 : (e 0 3 && (e 3 2 && (e 2 0))) = false)
    (h321 : (f 0 7 && (f 7 0)) = false)
    (h322 : (e 0 7 && (e 7 0)) = false)
    (h323 : (f 0 3 && (f 3 13 && (f 13 7 && (f 7 0)))) = false)
    (h324 : (f 1 3 && (f 3 2 && (f 2 6 && (f 6 1)))) = false)
    (h325 : (e 0 3 && (e 3 13 && (e 13 7 && (e 7 0)))) = false)
    (h326 : (f 1 4 && (f 4 6 && (f 6 1))) = false)
    (h327 : (e 0 6 && (e 6 1 && (e 1 0))) = false)
    (h328 : (f 0 12 && (f 12 1 && (f 1 2 && (f 2 3 && (f 3 0))))) = false)
    (h329 : (f 0 5 && (f 5 1 && (f 1 3 && (f 3 0)))) = false)
    (h330 : (f 0 6 && (f 6 11 && (f 11 3 && (f 3 0)))) = false)
    (h331 : (f 0 3 && (f 3 5 && (f 5 1 && (f 1 2 && (f 2 4 && (f 4 6 && (f 6 0))))))) = false)
    (h332 : (f 0 12 && (f 12 1 && (f 1 2 && (f 2 4 && (f 4 6 && (f 6 0)))))) = false)
    : ((((e 1 0 && (true)) || ((e 0 1 && (true)) || (false))) == true) && ((((e 2 0 && (true)) || ((e 0 2 && (true)) || (false))) == true) && ((((e 2 1 && (true)) || ((e 1 2 && (true)) || (false))) == true) && ((((e 1 0 && (e 2 0 && (true))) || ((e 0 1 && (e 2 1 && (true))) || ((e 0 2 && (e 1 2 && (true))) || (false)))) == true) && ((((e 3 0 && (true)) || ((e 0 3 && (true)) || (false))) == false) && ((((e 3 1 && (true)) || ((e 1 3 && (true)) || (false))) == true) && ((((e 3 2 && (true)) || ((e 2 3 && (true)) || (false))) == false) && ((((e 4 1 && (true)) || ((e 1 4 && (true)) || (false))) == true) && ((((e 4 2 && (true)) || ((e 2 4 && (true)) || (false))) == false) && ((((e 4 3 && (true)) || ((e 3 4 && (true)) || (false))) == true) && ((((e 3 1 && (e 4 1 && (true))) || ((e 1 3 && (e 4 3 && (true))) || ((e 1 4 && (e 3 4 && (true))) || (false)))) == true) && ((((e 5 0 && (true)) || ((e 0 5 && (true)) || (false))) == false) && ((((e 5 1 && (true)) || ((e 1 5 && (true)) || (false))) == true) && ((((e 5 2 && (true)) || ((e 2 5 && (true)) || (false))) == true) && ((((e 2 1 && (e 5 1 && (true))) || ((e 1 2 && (e 5 2 && (true))) || ((e 1 5 && (e 2 5 && (true))) || (false)))) == true) && ((((e 5 3 && (true)) || ((e 3 5 && (true)) || (false))) == false) && ((((e 3 0 && (e 5 0 && (true))) || ((e 0 3 && (e 5 3 && (true))) || ((e 0 5 && (e 3 5 && (true))) || (false)))) == false) && ((((e 6 0 && (true)) || ((e 0 6 && (true)) || (false))) == true) && ((((e 6 1 && (true)) || ((e 1 6 && (true)) || (false))) == false) && ((((e 6 2 && (true)) || ((e 2 6 && (true)) || (false))) == false) && ((((e 6 4 && (true)) || ((e 4 6 && (true)) || (false))) == false) && ((((e 4 2 && (e 6 2 && (true))) || ((e 2 4 && (e 6 4 && (true))) || ((e 2 6 && (e 4 6 && (true))) || (false)))) == false) && ((((e 1 0 && (e 7 0 && (true))) || ((e 0 1 && (e 7 1 && (true))) || ((e 0 7 && (e 1 7 && (true))) || (false)))) == true) && ((((e 2 0 && (e 7 0 && (true))) || ((e 0 2 && (e 7 2 && (true))) || ((e 0 7 && (e 2 7 && (true))) || (false)))) == true) && ((((e 1 0 && (e 2 0 && (e 7 0 && (true)))) || ((e 0 1 && (e 2 1 && (e 7 1 && (true)))) || ((e 0 2 && (e 1 2 && (e 7 2 && (true)))) || ((e 0 7 && (e 1 7 && (e 2 7 && (true)))) || (false))))) == true) && ((((e 5 0 && (e 8 0 && (true))) || ((e 0 5 && (e 8 5 && (true))) || ((e 0 8 && (e 5 8 && (true))) || (false)))) == false) && ((((e 5 3 && (e 8 3 && (true))) || ((e 3 5 && (e 8 5 && (true))) || ((e 3 8 && (e 5 8 && (true))) || (false)))) == false) && ((((e 3 0 && (e 5 0 && (e 8 0 && (true)))) || ((e 0 3 && (e 5 3 && (e 8 3 && (true)))) || ((e 0 5 && (e 3 5 && (e 8 5 && (true)))) || ((e 0 8 && (e 3 8 && (e 5 8 && (true)))) || (false))))) == false) && ((((e 5 1 && (e 9 1 && (true))) || ((e 1 5 && (e 9 5 && (true))) || ((e 1 9 && (e 5 9 && (true))) || (false)))) == true) && ((((e 6 1 && (e 9 1 && (true))) || ((e 1 6 && (e 9 6 && (true))) || ((e 1 9 && (e 6 9 && (true))) || (false)))) == false) && ((((e 4 1 && (e 10 1 && (true))) || ((e 1 4 && (e 10 4 && (true))) || ((e 1 10 && (e 4 10 && (true))) || (false)))) == true) && ((((e 4 2 && (e 10 2 && (true))) || ((e 2 4 && (e 10 4 && (true))) || ((e 2 10 && (e 4 10 && (true))) || (false)))) == false) && ((((e 3 1 && (e 11 1 && (true))) || ((e 1 3 && (e 11 3 && (true))) || ((e 1 11 && (e 3 11 && (true))) || (false)))) == true) && ((((e 4 1 && (e 11 1 && (true))) || ((e 1 4 && (e 11 4 && (true))) || ((e 1 11 && (e 4 11 && (true))) || (false)))) == true) && ((((e 3 1 && (e 4 1 && (e 11 1 && (true)))) || ((e 1 3 && (e 4 3 && (e 11 3 && (true)))) || ((e 1 4 && (e 3 4 && (e 11 4 && (true)))) || ((e 1 11 && (e 3 11 && (e 4 11 && (true)))) || (false))))) == true) && ((((e 6 3 && (e 11 3 && (true))) || ((e 3 6 && (e 11 6 && (true))) || ((e 3 11 && (e 6 11 && (true))) || (false)))) == false) && ((((e 6 4 && (e 11 4 && (true))) || ((e 4 6 && (e 11 6 && (true))) || ((e 4 11 && (e 6 11 && (true))) || (false)))) == false) && ((((e 4 3 && (e 6 3 && (e 11 3 && (true)))) || ((e 3 4 && (e 6 4 && (e 11 4 && (true)))) || ((e 3 6 && (e 4 6 && (e 11 6 && (true)))) || ((e 3 11 && (e 4 11 && (e 6 11 && (true)))) || (false))))) == false) && ((((e 10 4 && (e 11 4 && (true))) || ((e 4 10 && (e 11 10 && (true))) || ((e 4 11 && (e 10 11 && (true))) || (false)))) == true) && ((((e 4 1 && (e 10 1 && (e 11 1 && (true)))) || ((e 1 4 && (e 10 4 && (e 11 4 && (true)))) || ((e 1 10 && (e 4 10 && (e 11 10 && (true)))) || ((e 1 11 && (e 4 11 && (e 10 11 && (true)))) || (false))))) == true) && ((((e 2 0 && (e 12 0 && (true))) || ((e 0 2 && (e 12 2 && (true))) || ((e 0 12 && (e 2 12 && (true))) || (false)))) == true) && ((((e 1 0 && (e 2 0 && (e 12 0 && (true)))) || ((e 0 1 && (e 2 1 && (e 12 1 && (true)))) || ((e 0 2 && (e 1 2 && (e 12 2 && (true)))) || ((e 0 12 && (e 1 12 && (e 2 12 && (true)))) || (false))))) == true) && ((((e 5 1 && (e 12 1 && (true))) || ((e 1 5 && (e 12 5 && (true))) || ((e 1 12 && (e 5 12 && (true))) || (false)))) == true) && ((((e 7 0 && (e 12 0 && (true))) || ((e 0 7 && (e 12 7 && (true))) || ((e 0 12 && (e 7 12 && (true))) || (false)))) == true) && ((((e 1 0 && (e 7 0 && (e 12 0 && (true)))) || ((e 0 1 && (e 7 1 && (e 12 1 && (true)))) || ((e 0 7 && (e 1 7 && (e 12 7 && (true)))) || ((e 0 12 && (e 1 12 && (e 7 12 && (true)))) || (false))))) == true) && ((((e 2 0 && (e 7 0 && (e 12 0 && (true)))) || ((e 0 2 && (e 7 2 && (e 12 2 && (true)))) || ((e 0 7 && (e 2 7 && (e 12 7 && (true)))) || ((e 0 12 && (e 2 12 && (e 7 12 && (true)))) || (false))))) == true) && ((((e 1 0 && (e 2 0 && (e 7 0 && (e 12 0 && (true))))) || ((e 0 1 && (e 2 1 && (e 7 1 && (e 12 1 && (true))))) || ((e 0 2 && (e 1 2 && (e 7 2 && (e 12 2 && (true))))) || ((e 0 7 && (e 1 7 && (e 2 7 && (e 12 7 && (true))))) || ((e 0 12 && (e 1 12 && (e 2 12 && (e 7 12 && (true))))) || (false)))))) == true) && ((((e 9 1 && (e 12 1 && (true))) || ((e 1 9 && (e 12 9 && (true))) || ((e 1 12 && (e 9 12 && (true))) || (false)))) == true) && ((((e 5 1 && (e 9 1 && (e 12 1 && (true)))) || ((e 1 5 && (e 9 5 && (e 12 5 && (true)))) || ((e 1 9 && (e 5 9 && (e 12 9 && (true)))) || ((e 1 12 && (e 5 12 && (e 9 12 && (true)))) || (false))))) == true) && ((((e 3 1 && (e 13 1 && (true))) || ((e 1 3 && (e 13 3 && (true))) || ((e 1 13 && (e 3 13 && (true))) || (false)))) == true) && ((((e 4 3 && (e 13 3 && (true))) || ((e 3 4 && (e 13 4 && (true))) || ((e 3 13 && (e 4 13 && (true))) || (false)))) == true) && ((((e 3 1 && (e 4 1 && (e 13 1 && (true)))) || ((e 1 3 && (e 4 3 && (e 13 3 && (true)))) || ((e 1 4 && (e 3 4 && (e 13 4 && (true)))) || ((e 1 13 && (e 3 13 && (e 4 13 && (true)))) || (false))))) == true) && ((((e 7 0 && (e 13 0 && (true))) || ((e 0 7 && (e 13 7 && (true))) || ((e 0 13 && (e 7 13 && (true))) || (false)))) == false) && ((((e 11 3 && (e 13 3 && (true))) || ((e 3 11 && (e 13 11 && (true))) || ((e 3 13 && (e 11 13 && (true))) || (false)))) == true) && ((((e 3 1 && (e 11 1 && (e 13 1 && (true)))) || ((e 1 3 && (e 11 3 && (e 13 3 && (true)))) || ((e 1 11 && (e 3 11 && (e 13 11 && (true)))) || ((e 1 13 && (e 3 13 && (e 11 13 && (true)))) || (false))))) == true) && ((((e 4 3 && (e 11 3 && (e 13 3 && (true)))) || ((e 3 4 && (e 11 4 && (e 13 4 && (true)))) || ((e 3 11 && (e 4 11 && (e 13 11 && (true)))) || ((e 3 13 && (e 4 13 && (e 11 13 && (true)))) || (false))))) == true) && ((((e 3 1 && (e 4 1 && (e 11 1 && (e 13 1 && (true))))) || ((e 1 3 && (e 4 3 && (e 11 3 && (e 13 3 && (true))))) || ((e 1 4 && (e 3 4 && (e 11 4 && (e 13 4 && (true))))) || ((e 1 11 && (e 3 11 && (e 4 11 && (e 13 11 && (true))))) || ((e 1 13 && (e 3 13 && (e 4 13 && (e 11 13 && (true))))) || (false)))))) == true) && (true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = true := by
  unfold PairEq at *
  bv_decide

def diffList : List Sub := [3, 5, 6, 7, 9, 10, 12, 18, 20, 24, 26, 33, 34, 36, 38, 40, 41, 65, 66, 68, 80, 84, 131, 133, 135, 289, 296, 297, 546, 578, 1042, 1044, 2058, 2066, 2074, 2120, 2128, 2136, 3088, 3090, 4101, 4103, 4130, 4225, 4227, 4229, 4231, 4610, 4642, 8202, 8216, 8218, 8321, 10248, 10250, 10264, 10266]

private theorem eq_on_diff (g j : DAG)
    (h : ∀ s, PairEq (imBit g s) (imBit j s) (imBit a s) (imBit b s) = true)
    (orient : imBit g 3 = true) :
    ∀ s ∈ diffList, imBit g s = imBit a s := by
  let e := g.arc
  let f := j.arc
  have good : (diffList.all (fun s => imBit g s == imBit a s)) = true := by
    apply solve e f orient
    · exact zero_left (h 17)
    · exact zero_right (h 17)
    · exact zero_left (h 257)
    · exact zero_right (h 257)
    · exact zero_left (h 513)
    · exact zero_right (h 513)
    · exact zero_left (h 1025)
    · exact zero_right (h 1025)
    · exact zero_left (h 2049)
    · exact zero_right (h 2049)
    · exact zero_left (h 8193)
    · exact zero_right (h 8193)
    · exact zero_left (h 130)
    · exact zero_right (h 130)
    · exact zero_left (h 258)
    · exact zero_right (h 258)
    · exact zero_left (h 1026)
    · exact zero_right (h 1026)
    · exact zero_left (h 2050)
    · exact zero_right (h 2050)
    · exact zero_left (h 8194)
    · exact zero_right (h 8194)
    · exact zero_left (h 132)
    · exact zero_right (h 132)
    · exact zero_left (h 260)
    · exact zero_right (h 260)
    · exact zero_left (h 516)
    · exact zero_right (h 516)
    · exact zero_left (h 1028)
    · exact zero_right (h 1028)
    · exact zero_left (h 2052)
    · exact zero_right (h 2052)
    · exact zero_left (h 4100)
    · exact zero_right (h 4100)
    · exact zero_left (h 8196)
    · exact zero_right (h 8196)
    · exact zero_left (h 72)
    · exact zero_right (h 72)
    · exact zero_left (h 136)
    · exact zero_right (h 136)
    · exact zero_left (h 264)
    · exact zero_right (h 264)
    · exact zero_left (h 520)
    · exact zero_right (h 520)
    · exact zero_left (h 1032)
    · exact zero_right (h 1032)
    · exact zero_left (h 4104)
    · exact zero_right (h 4104)
    · exact zero_left (h 48)
    · exact zero_right (h 48)
    · exact zero_left (h 144)
    · exact zero_right (h 144)
    · exact zero_left (h 272)
    · exact zero_right (h 272)
    · exact zero_left (h 528)
    · exact zero_right (h 528)
    · exact zero_left (h 4112)
    · exact zero_right (h 4112)
    · exact zero_left (h 8208)
    · exact zero_right (h 8208)
    · exact zero_left (h 96)
    · exact zero_right (h 96)
    · exact zero_left (h 160)
    · exact zero_right (h 160)
    · exact zero_left (h 544)
    · exact zero_right (h 544)
    · exact zero_left (h 1056)
    · exact zero_right (h 1056)
    · exact zero_left (h 2080)
    · exact zero_right (h 2080)
    · exact zero_left (h 4128)
    · exact zero_right (h 4128)
    · exact zero_left (h 8224)
    · exact zero_right (h 8224)
    · exact zero_left (h 192)
    · exact zero_right (h 192)
    · exact zero_left (h 320)
    · exact zero_right (h 320)
    · exact zero_left (h 576)
    · exact zero_right (h 576)
    · exact zero_left (h 1088)
    · exact zero_right (h 1088)
    · exact zero_left (h 4160)
    · exact zero_right (h 4160)
    · exact zero_left (h 8256)
    · exact zero_right (h 8256)
    · exact zero_left (h 384)
    · exact zero_right (h 384)
    · exact zero_left (h 640)
    · exact zero_right (h 640)
    · exact zero_left (h 1152)
    · exact zero_right (h 1152)
    · exact zero_left (h 2176)
    · exact zero_right (h 2176)
    · exact zero_left (h 4224)
    · exact zero_right (h 4224)
    · exact zero_left (h 768)
    · exact zero_right (h 768)
    · exact zero_left (h 1280)
    · exact zero_right (h 1280)
    · exact zero_left (h 2304)
    · exact zero_right (h 2304)
    · exact zero_left (h 4352)
    · exact zero_right (h 4352)
    · exact zero_left (h 8448)
    · exact zero_right (h 8448)
    · exact zero_left (h 1536)
    · exact zero_right (h 1536)
    · exact zero_left (h 2560)
    · exact zero_right (h 2560)
    · exact zero_left (h 4608)
    · exact zero_right (h 4608)
    · exact zero_left (h 8704)
    · exact zero_right (h 8704)
    · exact zero_left (h 3072)
    · exact zero_right (h 3072)
    · exact zero_left (h 5120)
    · exact zero_right (h 5120)
    · exact zero_left (h 9216)
    · exact zero_right (h 9216)
    · exact zero_left (h 6144)
    · exact zero_right (h 6144)
    · exact zero_left (h 10240)
    · exact zero_right (h 10240)
    · exact zero_left (h 12288)
    · exact zero_right (h 12288)
    · exact h 3
    · exact h 5
    · exact h 6
    · exact h 7
    · exact h 9
    · exact h 10
    · exact h 12
    · exact h 18
    · exact h 20
    · exact h 24
    · exact h 26
    · exact h 33
    · exact h 34
    · exact h 36
    · exact h 38
    · exact h 40
    · exact h 41
    · exact h 65
    · exact h 66
    · exact h 68
    · exact h 80
    · exact h 84
    · exact h 129
    · exact h 131
    · exact h 133
    · exact h 135
    · exact h 288
    · exact h 289
    · exact h 296
    · exact h 297
    · exact h 514
    · exact h 546
    · exact h 578
    · exact h 1040
    · exact h 1042
    · exact h 1044
    · exact h 2056
    · exact h 2058
    · exact h 2064
    · exact h 2066
    · exact h 2072
    · exact h 2074
    · exact h 2112
    · exact h 2120
    · exact h 2128
    · exact h 2136
    · exact h 3088
    · exact h 3090
    · exact h 4097
    · exact h 4098
    · exact h 4099
    · exact h 4101
    · exact h 4103
    · exact h 4130
    · exact h 4225
    · exact h 4227
    · exact h 4229
    · exact h 4231
    · exact h 4610
    · exact h 4642
    · exact h 8200
    · exact h 8202
    · exact h 8216
    · exact h 8218
    · exact h 8320
    · exact h 8321
    · exact h 10248
    · exact h 10250
    · exact h 10264
    · exact h 10266
    · exact zero_left (h 11)
    · exact zero_right (h 11)
    · exact zero_left (h 13)
    · exact zero_right (h 13)
    · exact zero_left (h 14)
    · exact zero_right (h 14)
    · exact zero_left (h 19)
    · exact zero_right (h 19)
    · exact zero_left (h 21)
    · exact zero_right (h 21)
    · exact zero_left (h 22)
    · exact zero_right (h 22)
    · exact zero_left (h 25)
    · exact zero_right (h 25)
    · exact zero_left (h 28)
    · exact zero_right (h 28)
    · exact zero_left (h 35)
    · exact zero_right (h 35)
    · exact zero_left (h 37)
    · exact zero_right (h 37)
    · exact zero_left (h 42)
    · exact zero_right (h 42)
    · exact zero_left (h 44)
    · exact zero_right (h 44)
    · exact zero_left (h 50)
    · exact zero_right (h 50)
    · exact zero_left (h 52)
    · exact zero_right (h 52)
    · exact zero_left (h 56)
    · exact zero_right (h 56)
    · exact zero_left (h 67)
    · exact zero_right (h 67)
    · exact zero_left (h 69)
    · exact zero_right (h 69)
    · exact zero_left (h 70)
    · exact zero_right (h 70)
    · exact zero_left (h 73)
    · exact zero_right (h 73)
    · exact zero_left (h 74)
    · exact zero_right (h 74)
    · exact zero_left (h 76)
    · exact zero_right (h 76)
    · exact zero_left (h 81)
    · exact zero_right (h 81)
    · exact zero_left (h 82)
    · exact zero_right (h 82)
    · exact zero_left (h 88)
    · exact zero_right (h 88)
    · exact zero_left (h 97)
    · exact zero_right (h 97)
    · exact zero_left (h 98)
    · exact zero_right (h 98)
    · exact zero_left (h 100)
    · exact zero_right (h 100)
    · exact zero_left (h 137)
    · exact zero_right (h 137)
    · exact zero_left (h 161)
    · exact zero_right (h 161)
    · exact zero_left (h 193)
    · exact zero_right (h 193)
    · exact zero_left (h 290)
    · exact zero_right (h 290)
    · exact zero_left (h 292)
    · exact zero_right (h 292)
    · exact zero_left (h 515)
    · exact zero_right (h 515)
    · exact zero_left (h 518)
    · exact zero_right (h 518)
    · exact zero_left (h 522)
    · exact zero_right (h 522)
    · exact zero_left (h 530)
    · exact zero_right (h 530)
    · exact zero_left (h 1048)
    · exact zero_right (h 1048)
    · exact zero_left (h 1104)
    · exact zero_right (h 1104)
    · exact zero_left (h 2057)
    · exact zero_right (h 2057)
    · exact zero_left (h 2060)
    · exact zero_right (h 2060)
    · exact zero_left (h 2068)
    · exact zero_right (h 2068)
    · exact zero_left (h 2088)
    · exact zero_right (h 2088)
    · exact zero_left (h 2113)
    · exact zero_right (h 2113)
    · exact zero_left (h 2114)
    · exact zero_right (h 2114)
    · exact zero_left (h 2116)
    · exact zero_right (h 2116)
    · exact zero_left (h 4102)
    · exact zero_right (h 4102)
    · exact zero_left (h 4105)
    · exact zero_right (h 4105)
    · exact zero_left (h 4106)
    · exact zero_right (h 4106)
    · exact zero_left (h 4114)
    · exact zero_right (h 4114)
    · exact zero_left (h 4129)
    · exact zero_right (h 4129)
    · exact zero_left (h 4161)
    · exact zero_right (h 4161)
    · exact zero_left (h 4162)
    · exact zero_right (h 4162)
    · exact zero_left (h 8201)
    · exact zero_right (h 8201)
    · exact zero_left (h 8204)
    · exact zero_right (h 8204)
    · exact zero_left (h 8232)
    · exact zero_right (h 8232)
    · exact zero_left (h 8328)
    · exact zero_right (h 8328)
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 5) (by tauto)
      have r1 := j.forward (u := 5) (v := 2) (by tauto)
      have r2 := j.forward (u := 2) (v := 3) (by tauto)
      have r3 := j.forward (u := 3) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 0) (v := 5) (by tauto)
      have r1 := g.forward (u := 5) (v := 1) (by tauto)
      have r2 := g.forward (u := 1) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 1) (v := 2) (by tauto)
      have r1 := j.forward (u := 2) (v := 4) (by tauto)
      have r2 := j.forward (u := 4) (v := 6) (by tauto)
      have r3 := j.forward (u := 6) (v := 1) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 4) (v := 6) (by tauto)
      have r1 := g.forward (u := 6) (v := 11) (by tauto)
      have r2 := g.forward (u := 11) (v := 4) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 6) (by tauto)
      have r1 := j.forward (u := 6) (v := 1) (by tauto)
      have r2 := j.forward (u := 1) (v := 2) (by tauto)
      have r3 := j.forward (u := 2) (v := 3) (by tauto)
      have r4 := j.forward (u := 3) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 2) (v := 4) (by tauto)
      have r1 := g.forward (u := 4) (v := 2) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 6) (by tauto)
      have r1 := j.forward (u := 6) (v := 1) (by tauto)
      have r2 := j.forward (u := 1) (v := 3) (by tauto)
      have r3 := j.forward (u := 3) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 2) (v := 6) (by tauto)
      have r1 := j.forward (u := 6) (v := 1) (by tauto)
      have r2 := j.forward (u := 1) (v := 2) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 1) (v := 2) (by tauto)
      have r1 := g.forward (u := 2) (v := 5) (by tauto)
      have r2 := g.forward (u := 5) (v := 1) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 3) (by tauto)
      have r1 := j.forward (u := 3) (v := 2) (by tauto)
      have r2 := j.forward (u := 2) (v := 4) (by tauto)
      have r3 := j.forward (u := 4) (v := 6) (by tauto)
      have r4 := j.forward (u := 6) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 3) (v := 2) (by tauto)
      have r1 := g.forward (u := 2) (v := 4) (by tauto)
      have r2 := g.forward (u := 4) (v := 3) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 11) (v := 4) (by tauto)
      have r1 := j.forward (u := 4) (v := 11) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 0) (v := 3) (by tauto)
      have r1 := g.forward (u := 3) (v := 2) (by tauto)
      have r2 := g.forward (u := 2) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 7) (by tauto)
      have r1 := j.forward (u := 7) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 0) (v := 7) (by tauto)
      have r1 := g.forward (u := 7) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 3) (by tauto)
      have r1 := j.forward (u := 3) (v := 13) (by tauto)
      have r2 := j.forward (u := 13) (v := 7) (by tauto)
      have r3 := j.forward (u := 7) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 1) (v := 3) (by tauto)
      have r1 := j.forward (u := 3) (v := 2) (by tauto)
      have r2 := j.forward (u := 2) (v := 6) (by tauto)
      have r3 := j.forward (u := 6) (v := 1) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 0) (v := 3) (by tauto)
      have r1 := g.forward (u := 3) (v := 13) (by tauto)
      have r2 := g.forward (u := 13) (v := 7) (by tauto)
      have r3 := g.forward (u := 7) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 1) (v := 4) (by tauto)
      have r1 := j.forward (u := 4) (v := 6) (by tauto)
      have r2 := j.forward (u := 6) (v := 1) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := g.forward (u := 0) (v := 6) (by tauto)
      have r1 := g.forward (u := 6) (v := 1) (by tauto)
      have r2 := g.forward (u := 1) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 12) (by tauto)
      have r1 := j.forward (u := 12) (v := 1) (by tauto)
      have r2 := j.forward (u := 1) (v := 2) (by tauto)
      have r3 := j.forward (u := 2) (v := 3) (by tauto)
      have r4 := j.forward (u := 3) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 5) (by tauto)
      have r1 := j.forward (u := 5) (v := 1) (by tauto)
      have r2 := j.forward (u := 1) (v := 3) (by tauto)
      have r3 := j.forward (u := 3) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 6) (by tauto)
      have r1 := j.forward (u := 6) (v := 11) (by tauto)
      have r2 := j.forward (u := 11) (v := 3) (by tauto)
      have r3 := j.forward (u := 3) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 3) (by tauto)
      have r1 := j.forward (u := 3) (v := 5) (by tauto)
      have r2 := j.forward (u := 5) (v := 1) (by tauto)
      have r3 := j.forward (u := 1) (v := 2) (by tauto)
      have r4 := j.forward (u := 2) (v := 4) (by tauto)
      have r5 := j.forward (u := 4) (v := 6) (by tauto)
      have r6 := j.forward (u := 6) (v := 0) (by tauto)
      omega
    · by_contra hn
      simp only [Bool.not_eq_false, Bool.and_eq_true] at hn
      have r0 := j.forward (u := 0) (v := 12) (by tauto)
      have r1 := j.forward (u := 12) (v := 1) (by tauto)
      have r2 := j.forward (u := 1) (v := 2) (by tauto)
      have r3 := j.forward (u := 2) (v := 4) (by tauto)
      have r4 := j.forward (u := 4) (v := 6) (by tauto)
      have r5 := j.forward (u := 6) (v := 0) (by tauto)
      omega
  intro s hs
  exact beq_iff_eq.mp (List.all_eq_true.mp good s hs)

theorem sym_pair (g j : DAG) (h : ∀ s, c g s + c j s = c a s + c b s) :
    ∀ s, PairEq (imBit g s) (imBit j s) (imBit a s) (imBit b s) = true :=
  fun s => eq_of_nat (h s)

theorem diff_exhaustive : ∀ s : Sub, imBit a s ≠ imBit b s → s ∈ diffList := by
  intro s h
  change ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || true) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || true) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || true) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || true) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || true) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || true) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || true) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || true) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) ≠ ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) at h
  simp only [diffList, List.mem_cons, List.not_mem_nil]
  bv_decide

theorem ordered_uniqueness (g j : DAG)
    (hh : ∀ s, PairEq (imBit g s) (imBit j s) (imBit a s) (imBit b s) = true)
    (orient : imBit g 3 = true) :
    (∀ s, imBit g s = imBit a s) ∧ (∀ s, imBit j s = imBit b s) := by
  have eqg (s : Sub) : imBit g s = imBit a s := by
    by_cases h : imBit a s = imBit b s
    · have hx := hh s
      rw [← h] at hx
      exact pair_eq_on_agree hx
    · exact eq_on_diff g j hh orient s (diff_exhaustive s h)
  exact ⟨eqg, fun s => pair_tail (hh s) (eqg s)⟩

theorem no_rhombus (g j : DAG) (h : ∀ s, c g s + c j s = c a s + c b s) :
    ((∀ s, imBit g s = imBit a s) ∧ (∀ s, imBit j s = imBit b s)) ∨
    ((∀ s, imBit g s = imBit b s) ∧ (∀ s, imBit j s = imBit a s)) := by
  have hh := sym_pair g j h
  have at3 : PairEq (imBit g 3) (imBit j 3) true false = true := hh 3
  by_cases orient : imBit g 3 = true
  · exact Or.inl (ordered_uniqueness g j hh orient)
  · have jorient : imBit j 3 = true := by
      clear hh h
      unfold PairEq at at3
      bv_decide
    have ans := ordered_uniqueness j g (fun s => pair_symm (hh s)) jorient
    exact Or.inr ⟨ans.2, ans.1⟩

theorem sum_identity (s : Sub) : c z s + c w s + c t s = c a s + 2 * c b s := by
  have h : (if imBit z s then (1 : BitVec 2) else 0) +
      (if imBit w s then (1 : BitVec 2) else 0) + (if imBit t s then (1 : BitVec 2) else 0) =
      (if imBit a s then (1 : BitVec 2) else 0) +
        2 * (if imBit b s then (1 : BitVec 2) else 0) := by
    change (if ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || true) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || true) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || true) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || true) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || true) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) then (1 : BitVec 2) else 0) +
        (if ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || true) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || true) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) then (1 : BitVec 2) else 0) + (if ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) then (1 : BitVec 2) else 0) =
        (if ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || true) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || true) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || true) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || true) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || true) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || true) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || true) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || true) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) then (1 : BitVec 2) else 0) + 2 * (if ((s.getLsbD 0 && ((s.getLsbD 0 && false) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || true || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 1 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && false) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || true || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || true) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 2 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && false) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || true || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 3 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && false) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || true || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 4 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && false) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || true || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || true) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 5 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && false) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || true || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || true) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 6 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && false) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || true) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || true || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 7 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && false) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || true || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || true) && (true)))))))))))))))) || ((s.getLsbD 8 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && false) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || true || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 9 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && false) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || true || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 10 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && false) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || true || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 11 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && false) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || true) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || true) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || true || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 12 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && false) || ((s.getLsbD 13 && true) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || true) && ((!(s.getLsbD 1) || false || true) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || false) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || true || false) && ((!(s.getLsbD 13) || false || false) && (true)))))))))))))))) || ((s.getLsbD 13 && ((s.getLsbD 0 && true) || ((s.getLsbD 1 && true) || ((s.getLsbD 2 && true) || ((s.getLsbD 3 && true) || ((s.getLsbD 4 && true) || ((s.getLsbD 5 && true) || ((s.getLsbD 6 && true) || ((s.getLsbD 7 && true) || ((s.getLsbD 8 && true) || ((s.getLsbD 9 && true) || ((s.getLsbD 10 && true) || ((s.getLsbD 11 && true) || ((s.getLsbD 12 && true) || ((s.getLsbD 13 && false) || (false))))))))))))))) && ((!(s.getLsbD 0) || false || false) && ((!(s.getLsbD 1) || false || false) && ((!(s.getLsbD 2) || false || false) && ((!(s.getLsbD 3) || false || true) && ((!(s.getLsbD 4) || false || false) && ((!(s.getLsbD 5) || false || false) && ((!(s.getLsbD 6) || false || false) && ((!(s.getLsbD 7) || false || false) && ((!(s.getLsbD 8) || false || false) && ((!(s.getLsbD 9) || false || false) && ((!(s.getLsbD 10) || false || false) && ((!(s.getLsbD 11) || false || false) && ((!(s.getLsbD 12) || false || false) && ((!(s.getLsbD 13) || true || false) && (true)))))))))))))))) || (false))))))))))))))) then (1 : BitVec 2) else 0)
    bv_decide
  unfold c
  cases hz : imBit z s <;> cases hw : imBit w s <;> cases ht : imBit t s <;>
    cases ha : imBit a s <;> cases hb : imBit b s <;>
    simp_all

#print axioms no_rhombus
#print axioms sum_identity

noncomputable def point (g : DAG) : Sub → ℝ := fun s => c g s
noncomputable def polytope : Set (Sub → ℝ) :=
  convexHull ℝ {p | ∃ g : DAG, p = point g}

lemma point_mem (g : DAG) : point g ∈ polytope :=
  subset_convexHull ℝ _ ⟨g,rfl⟩

lemma point_01 (g : DAG) (s : Sub) : point g s = 0 ∨ point g s = 1 := by
  cases h : imBit g s <;> simp [point,c,h]

lemma point_vertex (g : DAG) :
    point g ∈ polytope.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨point_mem g, ?_⟩
  intro x hx y hy hxy
  obtain ⟨u,v,hu,hv,huv,heq⟩ := hxy
  have bounds (s : Sub) : polytope ⊆ {p | 0 ≤ p s ∧ p s ≤ 1} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      rcases point_01 j s with hh|hh <;> simp [hh]
    · intro f hf h hh α β hα hβ hsum
      change 0 ≤ α * f s + β * h s ∧ α * f s + β * h s ≤ 1
      change 0 ≤ f s ∧ f s ≤ 1 at hf
      change 0 ≤ h s ∧ h s ≤ 1 at hh
      constructor
      · exact add_nonneg (mul_nonneg hα hf.1) (mul_nonneg hβ hh.1)
      · calc
        _ ≤ α*1 + β*1 := add_le_add (mul_le_mul_of_nonneg_left hf.2 hα)
          (mul_le_mul_of_nonneg_left hh.2 hβ)
        _ = 1 := by simpa using hsum
  funext s
  have X : 0 ≤ x s ∧ x s ≤ 1 := bounds s hx
  have Y : 0 ≤ y s ∧ y s ≤ 1 := bounds s hy
  have hh := congrFun heq s
  change u*x s + v*y s = point g s at hh
  rcases point_01 g s with hz|ho
  · rw [hz] at hh ⊢
    by_contra H
    have ht : 0 < x s := lt_of_le_of_ne X.1 (Ne.symm H)
    linarith [mul_pos hu ht, mul_nonneg hv.le Y.1]
  · rw [ho] at hh ⊢
    by_contra H
    have ht : x s < 1 := lt_of_le_of_ne X.2 H
    have ux := mul_lt_mul_of_pos_left ht hu
    have vy := mul_le_mul_of_nonneg_left Y.2 hv.le
    linarith

lemma pair_a0 : c a 3 = 1 := by decide
lemma pair_b0 : c b 3 = 0 := by decide
lemma pair_a5 : c a 65 = 1 := by decide
lemma pair_b5 : c b 65 = 0 := by decide
lemma pair_z0 : c z 3 = 1 := by decide
lemma pair_z5 : c z 65 = 0 := by decide

lemma endpoints_distinct : point a ≠ point b := by
  intro H
  have h := congrFun H 3
  norm_num [point, pair_a0, pair_b0] at h

lemma z_off : point z ∉ segment ℝ (point a) (point b) := by
  rintro ⟨u,v,_,_,_,h⟩
  have h0 := congrFun h 3
  have h5 := congrFun h 65
  norm_num [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pair_a0, pair_b0, pair_a5, pair_b5, pair_z0, pair_z5] at h0 h5
  linarith

theorem no_edge : ¬ IsExtreme ℝ polytope (segment ℝ (point a) (point b)) := by
  intro hE
  let p : Sub → ℝ := (1/3 : ℝ) • point a + (2/3 : ℝ) • point b
  let q : Sub → ℝ := (1/2 : ℝ) • point w + (1/2 : ℝ) • point t
  have hp : p ∈ segment ℝ (point a) (point b) :=
    ⟨1/3,2/3,by norm_num,by norm_num,by norm_num,rfl⟩
  have hq : q ∈ polytope := (convex_convexHull ℝ _)
    (point_mem w) (point_mem t)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpq : p ∈ openSegment ℝ (point z) q := by
    refine ⟨1/3,2/3,by norm_num,by norm_num,by norm_num,?_⟩
    funext s
    have H : (c z s : ℝ) + (c w s : ℝ) + (c t s : ℝ) = (c a s : ℝ) + 2*(c b s : ℝ) := by
      exact_mod_cast sum_identity s
    simp [p,q,point,Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact z_off (hE.left_mem_of_mem_openSegment (point_mem z) hq hp hpq)



/-- A counterexample for the full characteristic imset polytope, in terms of
    the actual convex hull and all its extreme points. -/
theorem rhombus_criterion_false :
    ∃ x y, x ∈ polytope.extremePoints ℝ ∧ y ∈ polytope.extremePoints ℝ ∧
      x ≠ y ∧ ¬ IsExtreme ℝ polytope (segment ℝ x y) ∧
      ∀ p q, p ∈ polytope.extremePoints ℝ → q ∈ polytope.extremePoints ℝ → p + q = x + y →
        (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
  refine ⟨point a, point b, point_vertex a, point_vertex b, endpoints_distinct, no_edge, ?_⟩
  intro p q hp hq heq
  have hp' : p ∈ {v : Sub → ℝ | ∃ g : DAG, v = point g} :=
    extremePoints_convexHull_subset (by simpa only [polytope] using hp)
  have hq' : q ∈ {v : Sub → ℝ | ∃ g : DAG, v = point g} :=
    extremePoints_convexHull_subset (by simpa only [polytope] using hq)
  obtain ⟨gp,rfl⟩ := hp'
  obtain ⟨gq,rfl⟩ := hq'
  have hn (s : Sub) : c gp s + c gq s = c a s + c b s := by
    have hs := congrFun heq s
    change (c gp s : ℝ) + (c gq s : ℝ) = (c a s : ℝ) + (c b s : ℝ) at hs
    exact_mod_cast hs
  have lift (g h : DAG) (H : ∀ s, imBit g s = imBit h s) : point g = point h := by
    funext s
    simp [point,c,H s]
  rcases no_rhombus gp gq hn with h|h
  · exact Or.inl ⟨lift _ _ h.1, lift _ _ h.2⟩
  · exact Or.inr ⟨lift _ _ h.1, lift _ _ h.2⟩

#print axioms no_edge
#print axioms rhombus_criterion_false
end FullCIMRhombus14

