import ConMasks

namespace Zeta.Segovia29.Uniform
set_option maxRecDepth 300000
set_option maxHeartbeats 200000000

def CodeJI (i : Id) : Prop := ∃ l : Id,
  LEcode l i ∧ ¬ LEcode i l ∧ ∀ a : Id, LEcode a i → ¬ LEcode i a → LEcode a l
def CodePrinc (a : Id) (x y : Point) : Prop :=
  key (maskOf a) x = key (maskOf a) y ∧
  ∀ b : Id, key (maskOf b) x = key (maskOf b) y → LEcode a b
instance (a : Id) : Decidable (CodeJI a) := inferInstanceAs (Decidable (∃ _ : Id, _))
instance (a : Id) (x y : Point) : Decidable (CodePrinc a x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

def principalId (i : Gen) : Id := (#[12,27,26,24,20,11,6] : Array Id)[i.val]!
def jPair (i : Gen) : Point × Point := (germ i,foot i)
def mPair (i : Gen) : Point × Point :=
  ((#[27,25,24,20,19,26,21] : Array Point)[i.val]!, (#[28,26,26,21,21,28,28] : Array Point)[i.val]!)
def jEdge (p : Point × Point) := greatestStrictLower p.1 p.2
def mEdge (p : Point × Point) := strictlyBelow p.1 p.2 &&
  points.all (fun t => !(strictlyBelow p.1 t) || below p.2 t)

theorem jiTable : ∀ a : Id, CodeJI a ↔ ∃ i, principalId i = a := by decide
theorem principalId_inj : ∀ i j : Gen, principalId i = principalId j → i=j := by decide
theorem edgeTables :
    (∀ (x y : Point), jEdge (x,y) = true ↔ ∃ i, jPair i = (x,y)) ∧
    (∀ (x y : Point), mEdge (x,y) = true ↔ ∃ i, mPair i = (x,y)) := by decide
theorem principalTables :
    (∀ (i : Gen) (a : Id), CodePrinc a (jPair i).1 (jPair i).2 ↔ a = principalId i) ∧
    (∀ (i : Gen) (a : Id), CodePrinc a (mPair i).1 (mPair i).2 ↔ a = principalId i) := by decide

end Zeta.Segovia29.Uniform
