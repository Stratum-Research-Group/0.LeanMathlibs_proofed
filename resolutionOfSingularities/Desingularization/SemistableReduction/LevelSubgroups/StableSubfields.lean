import Desingularization.SemistableReduction.LevelSubgroups.CoordinateFrames
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

def expansionCoeffSet : Set P := {x | ∃ (h : M) (I : Fin m →₀ ℕ), x = coeff I (S.ex h)}

lemma card_expansionCoeffSet_le : #S.expansionCoeffSet ≤ max #S.N ℵ₀ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Fin m →₀ ℕ)
  have h1 : #S.expansionCoeffSet ≤ #(M × (Fin m →₀ ℕ)) := by
    refine Cardinal.mk_le_of_surjective (f := fun p : M × (Fin m →₀ ℕ) =>
      (⟨coeff p.2 (S.ex p.1), p.1, p.2, rfl⟩ : S.expansionCoeffSet)) ?_
    rintro ⟨x, h, I, rfl⟩
    exact ⟨(h, I), rfl⟩
  have h2 : #(M × (Fin m →₀ ℕ)) ≤ #(S.N × ULift.{u} ℕ) := by
    refine Cardinal.mk_le_of_injective (f := fun p => (⟨η p.1, S.ηN _⟩, ULift.up (e p.2))) ?_
    rintro ⟨a, I⟩ ⟨b, J⟩ hab
    simp only [Prod.mk.injEq, Subtype.mk.injEq, ULift.up.injEq] at hab
    have hab1 : (a : K) = b := η.toRingHom.injective hab.1
    exact Prod.ext (Subtype.ext hab1) (he hab.2)
  refine h1.trans (h2.trans ?_)
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat,
    Cardinal.lift_aleph0]
  exact (Cardinal.mul_le_max _ _).trans
    (max_le (max_le (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))

end RestrictedExpansionData

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_subfield_stable_card_le (g : P ≃+* P) (T₀ : Set P) :
    ∃ A : Subfield P, T₀ ⊆ A ∧ (∀ x ∈ A, g x ∈ A) ∧ (∀ x ∈ A, g.symm x ∈ A) ∧
      #A ≤ max #T₀ ℵ₀ := by
  let G : RingAut P := g
  set T : Set P := Set.range (fun p : ULift.{u} ℤ × T₀ => (G ^ p.1.down) p.2) with hT
  have hTT : T₀ ⊆ T := fun x hx => ⟨(ULift.up 0, ⟨x, hx⟩), by simp⟩
  have hgT : ∀ x ∈ T, g x ∈ T := by
    rintro _ ⟨⟨n, y⟩, rfl⟩
    refine ⟨(ULift.up (1 + n.down), y), ?_⟩
    simp only
    rw [zpow_one_add, RingAut.mul_apply]
  have hgT' : ∀ x ∈ T, g.symm x ∈ T := by
    rintro _ ⟨⟨n, y⟩, rfl⟩
    refine ⟨(ULift.up (-1 + n.down), y), ?_⟩
    simp only
    rw [zpow_add, zpow_neg_one, RingAut.mul_apply]; rfl
  refine ⟨Subfield.closure T, hTT.trans Subfield.subset_closure, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · have : Subfield.closure T ≤ (Subfield.closure T).comap (g : P →+* P) :=
      Subfield.closure_le.2 fun y hy => Subfield.subset_closure (hgT y hy)
    exact this hx
  · have : Subfield.closure T ≤ (Subfield.closure T).comap (g.symm : P →+* P) :=
      Subfield.closure_le.2 fun y hy => Subfield.subset_closure (hgT' y hy)
    exact this hx
  · refine (Subfield.cardinalMk_closure_le_max T).trans (max_le ?_ (le_max_right _ _))
    refine (Cardinal.mk_range_le).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_int,
      Cardinal.lift_aleph0]
    exact (Cardinal.mul_le_max _ _).trans
      (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))

end

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
