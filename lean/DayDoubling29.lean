import Segovia29

/-! The seven interval doublings constructing the example, in Day's
induced-product convention. This module uses the standard library and the
concrete order from Segovia29.lean. It certifies the construction and its
order isomorphism; Day's general characterization is a cited theorem. -/

namespace Zeta.Segovia29.DayCertificate

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

/-- Subset order on bit masks. -/
def submask (x y : Nat) : Bool := x &&& y == x

structure Cut where
  bit : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

/-- The bit at position b encodes the second coordinate (level 0 or 1).
For an interval [lo,hi], the lower layer is the ideal below hi. The upper
layer consists of the interval and the complement of that ideal. -/
def double (rows : List Nat) (c : Cut) : List Nat :=
  rows.bind fun x =>
    if submask x c.hi then
      if submask c.lo x then [x, x + 2^c.bit] else [x]
    else [x + 2^c.bit]

def c0 : Cut := ⟨0, 0, 0⟩
def c1 : Cut := ⟨1, 0, 1⟩
def c2 : Cut := ⟨2, 0, 3⟩
def c3 : Cut := ⟨3, 1, 3⟩
def c4 : Cut := ⟨4, 1, 11⟩
def c5 : Cut := ⟨5, 1, 29⟩
def c6 : Cut := ⟨6, 1, 61⟩

def s0 : List Nat := [0]
def s1 := double s0 c0
def s2 := double s1 c1
def s3 := double s2 c2
def s4 := double s3 c3
def s5 := double s4 c4
def s6 := double s5 c5
def s7 := double s6 c6

def steps : List (List Nat × Cut) :=
  [(s0,c0), (s1,c1), (s2,c2), (s3,c3), (s4,c4), (s5,c5), (s6,c6)]

def inInterval (c : Cut) (x : Nat) : Bool :=
  submask c.lo x && submask x c.hi

def fullInterval (s : List Nat) (c : Cut) : Bool :=
  s.all (inInterval c)

def intervalProjects (s : List Nat) (c : Cut) (p q : Nat) : Bool :=
  s.all fun x => inInterval c x == (x % 8 == p || x % 8 == q)

theorem intervalEndpoints :
    steps.all (fun (s,c) => s.contains c.lo && s.contains c.hi &&
      submask c.lo c.hi && s.all (fun x => x < 2^c.bit)) = true := by decide

theorem identifiedIntervals :
    (fullInterval s0 c0 && fullInterval s1 c1 && fullInterval s2 c2 &&
      intervalProjects s3 c3 1 3 && intervalProjects s4 c4 1 3 &&
      intervalProjects s5 c5 1 5 && intervalProjects s6 c6 1 5) = true := by decide

/-- Verify the order inherited from the product, including comparabilities
between the two different levels. The stronger test checks all copies,
even those subsequently excluded from the induced subposet. -/
def bitPreservesProduct (s : List Nat) (c : Cut) : Bool :=
  s.all fun x => s.all fun y => [0, 1].all fun u => [0, 1].all fun v =>
    submask (x + u * 2^c.bit) (y + v * 2^c.bit) ==
      (submask x y && decide (u ≤ v))

theorem inducedProductOrders :
    steps.all (fun (s,c) => bitPreservesProduct s c) = true := by decide

theorem stageCardinalities :
    ([s0,s1,s2,s3,s4,s5,s6,s7].map List.length = [1,2,4,8,10,14,19,29]) ∧
      [s0,s1,s2,s3,s4,s5,s6,s7].all (fun s => decide s.Nodup) = true := by decide

/-- Encode a labelled point of the displayed order by its three original bits
and four successive Day levels. An inactive coordinate is forced to zero
below the upper endpoint of the corresponding original interval and to one
off its ideal. -/
def toDay (i : Point) : Nat :=
  let (b,x,y) := displayedCoordinates i
  let x' := if x != 4 then x else if submask b 3 then 0 else 3
  let y' := if y != 4 then y else if submask b 5 then 0 else 3
  b + 8*x' + 32*y'

theorem sameCarrier :
    ∀ x : Nat, x ∈ s7 ↔ ∃ i : Point, toDay i = x := by
  have a : s7.all (fun x => points.any (fun i => toDay i == x)) = true := by decide
  have b : ∀ i : Point, toDay i ∈ s7 := by decide
  intro x
  constructor
  · intro hx
    have h := (List.all_eq_true.mp a) x hx
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    exact ⟨i, eq_of_beq hi⟩
  · rintro ⟨i, rfl⟩
    exact b i

theorem mapInjective : ∀ i j : Point, toDay i = toDay j → i = j := by decide

theorem mapOrder : ∀ i j : Point, below i j = submask (toDay i) (toDay j) := by decide

#print axioms intervalEndpoints
#print axioms identifiedIntervals
#print axioms inducedProductOrders
#print axioms stageCardinalities
#print axioms sameCarrier
#print axioms mapInjective
#print axioms mapOrder

end Zeta.Segovia29.DayCertificate
