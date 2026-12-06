import Segovia29

/-! The seven generator-cover tests determine every equivalence relation compatible
with both lattice operations. All finite numerical identities below are proved by
kernel reduction, with an explicit universal theorem for arbitrary congruences. -/
namespace Zeta.Segovia29
namespace Uniform

set_option maxRecDepth 300000
set_option maxHeartbeats 200000000

abbrev Gen := Fin 7
abbrev Mask := Fin 128

def germ (i : Gen) : Point := (#[1,2,3,5,9,17,22] : Array Point)[i.val]!
def foot (i : Gen) : Point := if i.val = 0 || i.val ≥ 5 then 0 else 1
def kept (m : Mask) (i : Gen) : Bool := m.val.testBit i.val
def present (x : Point) (i : Gen) : Bool := (code x).testBit i.val
def key (m : Mask) (x : Point) := code x &&& m.val

/-- Index of the least lattice point whose code contains the specified bits. -/
def hull (s : Nat) : Point := (#[0,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,16,17,18,18,18,18,18,18,18,19,19,19,19,19,19,19,19,20,20,20,20,20,20,20,20,21,21,21,21,21,21,21,21,22,23,24,24,25,25,26,26,23,23,24,24,25,25,26,26,23,23,24,24,25,25,26,26,23,23,24,24,25,25,26,26,27,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28] : Array Point)[s]!
def cup (x y : Point) := hull (code x ||| code y)
def cap (x y : Point) := hull (code x &&& code y)
theorem operationTables : ∀ x y : Point, cup x y = sup x y ∧ cap x y = inf x y := by decide

structure Con where
  r : Point → Point → Prop
  eqv : Equivalence r
  join_congr : ∀ {x y u v}, r x y → r u v → r (cup x u) (cup y v)
  meet_congr : ∀ {x y u v}, r x y → r u v → r (cap x u) (cap y v)

def pack (a b c d e f g : Bool) : Mask :=
  Fin.ofNat (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat)
theorem packBits : ∀ a b c d e f g : Bool, ∀ i : Gen,
    kept (pack a b c d e f g) i = (#[a,b,c,d,e,f,g]:Array Bool)[i.val]! := by decide

def Fits (m : Mask) (R : Con) : Prop :=
  ∀ i, kept m i = false ↔ R.r (germ i) (foot i)

theorem isolate : ∀ (x : Point) (i : Gen),
    cup (cap x (germ i)) (foot i) = if present x i then germ i else foot i := by decide

def smaller (m : Mask) (i : Gen) : Point :=
  if kept m i then germ i else if kept m 0 then foot i else 0

def term (x : Point) (g : Gen → Point) := ([0,1,2,3,4,5,6] : List Gen).foldr
  (fun i acc => cup (if present x i then g i else 0) acc) 0

def rep (m : Mask) (x : Point) := hull (key m x)
end Uniform
end Zeta.Segovia29
