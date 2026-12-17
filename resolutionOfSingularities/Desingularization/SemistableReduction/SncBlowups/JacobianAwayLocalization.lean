import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.SncBlowups.MinimalGeneratingOfDerivation
import Desingularization.SemistableReduction.SncBlowups.ResidueFieldEquiv
import Desingularization.SemistableReduction.SncBlowups.JacobianMinors
import Desingularization.SemistableReduction.SncBlowups.ComapSubalgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_apply_mem_away {A : Subalgebra k K} {s : Set K} (hs : Algebra.adjoin k s = A) {h : K} (hh : h ∈ A)
    (D : Derivation k K K) (hD : ∀ g ∈ s, D g ∈ away A h) : ∀ x ∈ away A h, D x ∈ away A h := by
  let T : Subalgebra k K :=
    { carrier := {x | x ∈ away A h ∧ D x ∈ away A h}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
      algebraMap_mem' := fun r => ⟨Subalgebra.algebraMap_mem _ r, by
        rw [Derivation.map_algebraMap]; exact zero_mem _⟩ }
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

theorem exists_away_jacobian_isUnitIn {A R : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hR : R ∈ Desingularization.LogRegularModels.spec A) {I : Set K} {c : ℕ}
    (hIdealSubset : I ⊆ R) (hJ : SatisfiesJacobianCriterion R I c) : ∃ h ∈ A, Desingularization.LogRegularModels.IsUnitIn R h ∧ ∃ (f : Fin c → K) (D : Fin c → Derivation k K K),
      (∀ i, f i ∈ I) ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec (away A h), (∀ i, f i ∈ R') ∧ (∀ l, ∀ g ∈ R', D l g ∈ R') ∧
        Desingularization.LogRegularModels.IsUnitIn R' (Matrix.of fun i l => D l (f i)).det := by
  have hB := subalgebraSpectrumProperties k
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
    derivation_apply_mem_away hs hhA (D l) fun g hg => hTh (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, g, hg, rfl⟩)))
  have hfa : ∀ i, f i ∈ away A h := fun i => hTh (Or.inl (Or.inr ⟨i, rfl⟩))
  refine ⟨fun i => hle (hfa i), fun l => ConsequencesOfCut.derivation_mem_of_mem_spec hR' (D l) (hDa l), ?_⟩
  have hdm : (Matrix.of fun i l => D l (f i)).det ∈ away A h :=
    JacobianFailureLocusIsStable.det_mem _ _ fun i l => hDa l _ (hfa i)
  exact ⟨hle hdm, hdet.2.1, hle (hTh (Or.inr rfl))⟩

theorem le_of_closureIdeal_subset_nonUnits {R R₂ ξ : Subalgebra k K} (hR₂ : R₂ ∈ Desingularization.LogRegularModels.spec R) (hRξ : R ≤ ξ) (hsub : closureIdeal ξ R ⊆ Desingularization.LogRegularModels.nonUnits R₂) : R₂ ≤ ξ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((subalgebraSpectrumProperties k).spec_iff.1 hR₂).2.2 x hx
  have hbξ : Desingularization.LogRegularModels.IsUnitIn ξ b := by
    by_contra hn
    exact (hsub ⟨hb, fun _ => ⟨hRξ hb, hn⟩⟩).2 hbu
  rw [div_eq_mul_inv]; exact mul_mem (hRξ ha) hbξ.2.2

theorem mem_extendByClosure {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {f : K} :
    f ∈ Desingularization.LogRegularModels.extendByClosure V J R ↔ f ∈ R ∧ ∀ R' ∈ V, R ≤ R' → f ∈ J R' := Iff.rfl

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨le_rfl, fun _ hR => hV.pt hX hR⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
