import Std

/-! A finite model for the displayed 29-element order. The point numbers are
zero-based positions in `lattice29.json`. A code is the bit mask of the
generators below a point, in the order 1, 2, 3, 5, 9, 17, 22. The order is
subset inclusion of these seven-bit masks. All finite assertions are reduced
by the Lean kernel. Congruence uniformity and Day's theorem are outside this
file. -/

namespace Zeta.Segovia29

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

abbrev Point := Fin 29

def codes : Array Nat := #[0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25,
  27, 29, 31, 32, 39, 47, 55, 63, 64, 89, 91, 93, 95, 96, 127]

def code (x : Point) : Nat := codes[x.val]!
def below (x y : Point) : Bool := code x &&& code y == code x
def strictlyBelow (x y : Point) : Bool := below x y && x != y

def points : List Point := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
  15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

/- Direct coordinates in JSON order. The sentinel 4 represents inactive
coordinates (written -1 in JSON); active two-bit masks run from 0 to 3. -/
def displayedCoordinates (i : Point) : Nat × Nat × Nat :=
  let n := i.val
  if n == 0 then (0,4,4) else
  if n ≤ 16 then (1,(n-1)/4,(n-1)%4) else
  if n == 17 then (2,4,4) else
  if n ≤ 21 then (3,n-18,4) else
  if n == 22 then (4,4,4) else
  if n ≤ 26 then (5,4,n-23) else
  if n == 27 then (6,4,4) else (7,4,4)

def optionalBelow (s t : Nat) : Bool := s == 4 || t == 4 || s &&& t == s

def displayedBelow (i j : Point) : Bool :=
  let (b,s,t) := displayedCoordinates i
  let (c,u,v) := displayedCoordinates j
  b &&& c == b && optionalBelow s u && optionalBelow t v

theorem displayedOrderAgrees : ∀ x y : Point, below x y = displayedBelow x y := by decide

theorem completeEnumeration : points.length = 29 ∧ points.Nodup ∧
    ∀ x : Point, x ∈ points := by decide

def isLUB (x y z : Point) : Bool := below x z && below y z &&
  points.all (fun t => !(below x t && below y t) || below z t)

def isGLB (x y z : Point) : Bool := below z x && below z y &&
  points.all (fun t => !(below t x && below t y) || below t z)

def sup (x y : Point) : Point :=
  (points.find? (fun z => below x z && below y z)).getD 0

def inf (x y : Point) : Point :=
  (points.reverse.find? (fun z => below z x && below z y)).getD 0

theorem partialOrderCheck :
    points.all (fun x => below x x) = true ∧
    points.all (fun x => points.all (fun y =>
      !(below x y && below y x) || x == y)) = true ∧
    points.all (fun x => points.all (fun y => points.all (fun z =>
      !(below x y && below y z) || below x z))) = true := by decide

theorem latticeCheck :
    points.all (fun x => points.all (fun y => isLUB x y (sup x y))) = true ∧
    points.all (fun x => points.all (fun y => isGLB x y (inf x y))) = true ∧
    points.all (fun x => below 0 x) = true := by decide

def greatestStrictLower (x y : Point) : Bool := strictlyBelow y x &&
  points.all (fun t => !strictlyBelow t x || below t y)

/- In a finite lattice an element has a greatest strict predecessor iff it is
nonbottom and join-irreducible. The direct universal join definition is also
checked below. -/
def generator (x : Point) : Bool := points.any (greatestStrictLower x)

def binaryJoinIrreducible (j : Point) : Bool := j != 0 &&
  points.all (fun x => points.all (fun y =>
    !(strictlyBelow x j && strictlyBelow y j) || !isLUB x y j))

theorem binaryIrreduciblesAgree : ∀ j : Point,
    generator j = binaryJoinIrreducible j := by decide

def filterSize (x : Point) : Nat := (points.filter (below x)).length
def filterReport : List (Nat × Nat) :=
  (points.filter generator).map (fun x => (x.val, filterSize x))

theorem allFilters : filterReport =
    [(1,25), (2,15), (3,15), (5,15), (9,15), (17,7), (22,7)] := by decide

def witness (x : Point) : Bool := generator x && 2 * filterSize x ≤ points.length

theorem allWitnesses : (points.filter witness).map Fin.val = [17, 22] := by decide

theorem witnessJoinIsCoatom : isLUB 17 22 27 = true ∧
    (points.filter (below 27)).map Fin.val = [27, 28] ∧
    points.all (fun x => below x 28) = true := by decide

#print axioms completeEnumeration
#print axioms displayedOrderAgrees
#print axioms partialOrderCheck
#print axioms latticeCheck
#print axioms binaryIrreduciblesAgree
#print axioms allFilters
#print axioms allWitnesses
#print axioms witnessJoinIsCoatom

end Zeta.Segovia29
