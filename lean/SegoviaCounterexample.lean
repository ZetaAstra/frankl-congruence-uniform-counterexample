import CongruenceUniform29

namespace Zeta.Segovia29

/-- Segovia's nonbottom binary join-irreducibles with inclusive upfilter of size at most half. -/
def HalfWitness (j : Point) : Prop :=
  binaryJoinIrreducible j = true ∧ 2 * filterSize j ≤ 29

theorem halfWitnessesExactly (j : Point) : HalfWitness j ↔ j = 17 ∨ j = 22 := by
  unfold HalfWitness
  rw [← binaryIrreduciblesAgree]
  exact (by decide : ∀ t : Point,
    (generator t = true ∧ 2 * filterSize t ≤ 29) ↔ t = 17 ∨ t = 22) j

/-- The common upper bounds of all half witnesses are precisely the coatom and the top. -/
theorem halfWitnessUpperBounds (u : Point) :
    (∀ j, HalfWitness j → below j u = true) ↔ u = 27 ∨ u = 28 := by
  have h : (∀ j, HalfWitness j → below j u = true) ↔
      below 17 u = true ∧ below 22 u = true := by
    constructor
    · intro h
      exact ⟨h 17 ((halfWitnessesExactly 17).2 (Or.inl rfl)),
        h 22 ((halfWitnessesExactly 22).2 (Or.inr rfl))⟩
    · rintro ⟨h₁, h₂⟩ j hj
      rcases (halfWitnessesExactly j).1 hj with rfl | rfl
      · exact h₁
      · exact h₂
  exact h.trans ((by decide : ∀ t : Point,
    (below 17 t = true ∧ below 22 t = true) ↔ t = 27 ∨ t = 28) u)

/-- A concrete congruence-uniform counterexample to MathOverflow question 488778. -/
theorem segoviaCounterexample :
    (Uniform.EdgeBijection Uniform.jEdge ∧ Uniform.EdgeBijection Uniform.mEdge) ∧
    (∀ j : Point, HalfWitness j ↔ j = 17 ∨ j = 22) ∧
    (∀ u : Point, (∀ j, HalfWitness j → below j u = true) ↔ u = 27 ∨ u = 28) ∧
    sup 17 22 = 27 ∧ strictlyBelow 27 28 = true ∧
    (∀ u : Point, strictlyBelow 27 u = true → u = 28) ∧
    (∀ u : Point, below u 28 = true) :=
  ⟨Uniform.congruenceUniform, halfWitnessesExactly, halfWitnessUpperBounds, by decide,
    by decide, by decide, by decide⟩

#print axioms segoviaCounterexample

end Zeta.Segovia29
