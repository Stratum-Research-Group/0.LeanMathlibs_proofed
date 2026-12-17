import Desingularization.LogResolution.PurelyInseparableApproximation.SeparableAlgebraicClosureTower
open scoped TensorProduct IntermediateField

universe u

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {k : Type*} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem algebraicIndependent_adjoin_algebraicClosure (B : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent B y) :
    AlgebraicIndependent (IntermediateField.adjoin (algebraicClosure k Ω) (B : Set Ω)) y := by
  set ka := algebraicClosure k Ω
  set Bka := IntermediateField.adjoin ka (B : Set Ω)
  have hsub : (B : Set Ω) ⊆ Bka := IntermediateField.subset_adjoin ka (B : Set Ω)
  let _ : Algebra B Bka := (subfieldInclusionHom B Bka hsub).toAlgebra
  have : IsScalarTower B Bka Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let T : IntermediateField ka Ω := Subfield.toIntermediateField
    (algebraicClosure B Ω).toSubfield (fun x => by
      rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
      exact (mem_algebraicClosure_iff.mp x.2).tower_top B)
  have memT : ∀ x, x ∈ T ↔ IsAlgebraic B x := fun x => by
    show x ∈ (algebraicClosure B Ω).toSubfield ↔ _
    rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  have hle : Bka ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    intro b hb
    exact (memT b).mpr (isAlgebraic_algebraMap (⟨b, hb⟩ : B))
  have : Algebra.IsAlgebraic B Bka := ⟨fun s => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom B Bka Ω) (algebraMap Bka Ω).injective]
    exact (memT _).mp (hle s.2)⟩
  exact hy.extendScalars Bka

theorem linearDisjoint_of_isSeparable_adjoin_of_algebraicIndependent (p : ℕ) [ExpChar k p] [IsAlgClosed Ω] (sepField B : IntermediateField k Ω) {m : ℕ}
    (y : Fin m → Ω) (hyA : ∀ i, y i ∈ sepField) (hyB : AlgebraicIndependent B y)
    (hsepY : ∀ a ∈ sepField, IsSeparable (IntermediateField.adjoin k (Set.range y)) a)
    (hsep : ∀ a ∈ sepField, IsSeparable k a → a ∈ (⊥ : IntermediateField k Ω)) :
    sepField.LinearDisjoint B := by
  set ks := separableClosure k Ω
  set ka := algebraicClosure k Ω
  have hy : AlgebraicIndependent k y :=
    hyB.restrictScalars (R := k) (K := B) (algebraMap k B).injective
  have Hks : sepField.LinearDisjoint ks := linearDisjoint_separableClosure_of_primary sepField hsep
  have Hka' := linearDisjoint_adjoin_separableClosure_algebraicClosure p sepField y hy hsepY
  have Hka := linearDisjoint_restrictScalars_of_tower sepField ks _ Hks Hka'
  rw [IntermediateField.extendScalars_restrictScalars] at Hka
  have : IsAlgClosed ka := IsAlgClosure.isAlgClosed k
  set Bka := IntermediateField.adjoin ka (B : Set Ω)
  set Aka := IntermediateField.adjoin ka (sepField : Set Ω)
  set Y2 := IntermediateField.adjoin ka (Set.range y)
  have hY : ((IntermediateField.adjoin k (Set.range y) : IntermediateField k Ω) : Set Ω) ⊆ Y2 := by
    have h : IntermediateField.adjoin k (Set.range y) ≤ Y2.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff, IntermediateField.coe_restrictScalars]
      exact IntermediateField.subset_adjoin ka (Set.range y)
    intro z hz
    have := h hz
    rwa [IntermediateField.mem_restrictScalars] at this
  let T : IntermediateField ka Ω := Subfield.toIntermediateField
    (algebraicClosure Y2 Ω).toSubfield (fun x => by
      rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨x, Y2.algebraMap_mem x⟩ : Y2))
  have memT : ∀ x, x ∈ T ↔ IsAlgebraic Y2 x := fun x => by
    show x ∈ (algebraicClosure Y2 Ω).toSubfield ↔ _
    rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
  have hAT : Aka ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    exact (memT a).mpr (isAlgebraic_mono _ Y2 hY (hsepY a ha).isIntegral.isAlgebraic)
  have H2 : Aka.LinearDisjoint Bka := linearDisjointOfFreeOverAlgClosed ka Ω Aka Bka m y
    (fun i => IntermediateField.subset_adjoin ka _ (hyA i)) (algebraicIndependent_adjoin_algebraicClosure B y hyB)
    (fun a ha => (memT a).mp (hAT ha))
  have H := linearDisjoint_restrictScalars_of_tower sepField ka Bka Hka H2
  refine H.of_le_right ?_
  intro b hb
  rw [IntermediateField.mem_restrictScalars]
  exact IntermediateField.subset_adjoin ka (B : Set Ω) hb

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness
