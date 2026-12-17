import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DerivationSpec
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.BareResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.JacobianMinors
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueImagePreimage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.BoundaryConstant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem derivation_mem_away_of_mem_generators {A : Subalgebra vk.integer K} {s : Set K} (hs : Algebra.adjoin vk.integer s = A) {h : K} (hh : h ∈ A)
    (D : Derivation k K K) (hD : ∀ g ∈ s, D g ∈ away A h) : ∀ x ∈ away A h, D x ∈ away A h := by
  let T : Subalgebra vk.integer K :=
    { carrier := {x | x ∈ away A h ∧ D x ∈ away A h}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      algebraMap_mem' := fun r => ⟨Subalgebra.algebraMap_mem _ r, by
        rw [IsScalarTower.algebraMap_apply vk.integer k K, Derivation.map_algebraMap]; exact zero_mem _⟩ }
  have hAT : A ≤ T := by
    rw [← hs]
    refine Algebra.adjoin_le fun g hg => ⟨?_, hD g hg⟩
    have hgA : g ∈ A := hs ▸ Algebra.subset_adjoin hg
    exact Algebra.subset_adjoin (Or.inl hgA)
  have hinv : h⁻¹ ∈ away A h := Algebra.subset_adjoin (Or.inr rfl)
  have hle : away A h ≤ T := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | hx
    · exact hAT hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨hinv, ?_⟩
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem hinv 2)) (hAT hh).2
  exact fun x hx => (hle hx).2

theorem exists_away_forall_jacobianCriterion (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hA : GlobalPrincipalization.IsAffineChart A) (hR : R ∈ spec A) {I : Set K} {c : ℕ}
    (hIdealSubset : I ⊆ R) (hJ : JacobianCriterion R I c) : ∃ h ∈ A, IsUnitIn R h ∧ ∃ (f : Fin c → K) (D : Fin c → Derivation k K K),
      (∀ i, f i ∈ I) ∧ ∀ R' ∈ spec (away A h), (∀ i, f i ∈ R') ∧ (∀ l, ∀ g ∈ R', D l g ∈ R') ∧
        IsUnitIn R' (Matrix.of fun i l => D l (f i)).det := by
  obtain ⟨f, D, hf, hD, hdet⟩ := hJ
  obtain ⟨s, hs⟩ := hA.1
  have hAR : A ≤ R := ((hB.spec_iff.1 hR).2).1
  let T : Set K := (⋃ l, D l '' (s : Set K)) ∪ Set.range f ∪ {(Matrix.of fun i l => D l (f i)).det⁻¹}
  have hTf : T.Finite :=
    ((Set.finite_iUnion fun l => s.finite_toSet.image _).union (Set.finite_range f)).union (Set.finite_singleton _)
  have hTR : T ⊆ R := by
    rintro x ((hx | ⟨i, rfl⟩) | hx)
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      obtain ⟨g, hg, rfl⟩ := hl
      exact hD l g (hAR (hs ▸ Algebra.subset_adjoin hg))
    · exact hIdealSubset (hf i)
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hdet.2.2
  obtain ⟨h, hhA, hhU, hTh⟩ := hB.spread hR hTf hTR
  refine ⟨h, hhA, hhU, f, D, hf, fun R' hR' => ?_⟩
  have hle : away A h ≤ R' := ((hB.spec_iff.1 hR').2).1
  have hDa : ∀ l, ∀ x ∈ away A h, D l x ∈ away A h := fun l =>
    derivation_mem_away_of_mem_generators hs hhA (D l) fun g hg => hTh (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, g, hg, rfl⟩)))
  have hfa : ∀ i, f i ∈ away A h := fun i => hTh (Or.inl (Or.inr ⟨i, rfl⟩))
  refine ⟨fun i => hle (hfa i), fun l => CutOutProperties.derivation_mem_of_mem_spec hR' (D l) (hDa l), ?_⟩
  have hdm : (Matrix.of fun i l => D l (f i)).det ∈ away A h :=
    JacobianFailureLocusIsStable.det_mem _ _ fun i l => hDa l _ (hfa i)
  exact ⟨hle hdm, hdet.2.1, hle (hTh (Or.inr rfl))⟩

theorem le_of_closureIdeal_subset_nonunitsIn (hB : SpecLocalizationProperties vk) {R R₂ ξ : Subalgebra vk.integer K} (hR₂ : R₂ ∈ spec R) (hRξ : R ≤ ξ) (hsub : closureIdeal ξ R ⊆ nonunitsIn R₂) : R₂ ≤ ξ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hR₂).2.2 x hx
  have hbξ : IsUnitIn ξ b := by
    by_contra hn
    exact (hsub ⟨hb, fun _ => ⟨hRξ hb, hn⟩⟩).2 hbu
  rw [div_eq_mul_inv]; exact mul_mem (hRξ ha) hbξ.2.2

theorem mem_extendFrom_iff {V : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} {f : K} :
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R ↔ f ∈ R ∧ ∀ R' ∈ V, R ≤ R' → f ∈ J R' := Iff.rfl

theorem isOpenSubspace_self (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨le_rfl, fun _ hR => hV.pt hX hR⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
