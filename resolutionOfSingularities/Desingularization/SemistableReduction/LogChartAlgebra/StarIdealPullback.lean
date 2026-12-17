import Desingularization.SemistableReduction.LogChartAlgebra.WeightedOrderSum
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K}

theorem pullback_subset_of_isGoodModelOver (hGS : IsGoodModelOver X π₀ V) (R : Subalgebra k K) : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R :=
  pullback_subset_of_isIdealSheaf hGS.1 hGS.2.1 R

theorem isIdealSheaf_pullback (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) :=
  (hI.pull_idl hGS.1 (isOpenIn_self hGS.2.2.1) hGS.2.2.2.1 hGS.2.1).1

theorem pullback_eq_spanIn_of_le (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : Desingularization.LogRegularModels.pullback X π₀ R' = Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.pullback X π₀ R) :=
  hI.gen hGS.2.2.1 (isIdealSheaf_pullback hI hGS) hR hR' hle

theorem monomials_subset_of_le (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R' :=
  mono_subset_of_le hle (pullback_eq_spanIn_of_le hI hGS hR hR' hle)

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (hle : A ≤ R) (S : Set K) : Desingularization.LogRegularModels.spanIn A S ⊆ Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : r • x = (⟨r, hle r.2⟩ : R) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem subset_spanIn_of_isUnitIn_mem {R : Subalgebra k K} {S : Set K} {t : K} (ht : t ∈ Desingularization.LogRegularModels.spanIn R S) (hu : Desingularization.LogRegularModels.IsUnitIn R t) :
    (R : Set K) ⊆ Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  have : x = (⟨x * t⁻¹, R.mul_mem hx hu.2.2⟩ : R) • t := by
    rw [Subalgebra.smul_def]; change x = x * t⁻¹ * t; field_simp [hu.2.1]
  rw [this]; exact Submodule.smul_mem _ _ ht

theorem spanIn_monomials_eq_self {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.monomials π R) = R := by
  apply Set.Subset.antisymm (spanIn_subset_of_subset fun m (hm : m ∈ Desingularization.LogRegularModels.monomials π R) => hm.1)
  exact subset_spanIn_of_isUnitIn_mem (Submodule.subset_span (one_mem_mono hπ)) (Localizations.isUnitIn_one R)

theorem starIdeal_eq_self_of_not_le {π : Desingularization.LogRegularModels.IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ} (hπ : π R ⊆ R)
    (h : ¬ R ≤ η) : starIdeal V π η w N R = R := by
  unfold starIdeal
  have : {m | m ∈ Desingularization.LogRegularModels.monomials π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrderSum V π η w m)} = Desingularization.LogRegularModels.monomials π R := by
    ext m; simp [h]
  rw [this, spanIn_monomials_eq_self hπ]

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Localizations.isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact Localizations.IsUnitIn.mul ih h

theorem mem_spec_of_le_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) {A R R' : Subalgebra k K}
    (hRA : R ∈ Desingularization.LogRegularModels.spec A) (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') : R' ∈ Desingularization.LogRegularModels.spec A :=
  hB.trans hRA ((hVar.gen hV hR).2 ⟨hR', hle⟩)
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
