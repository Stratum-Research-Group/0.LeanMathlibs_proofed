import Desingularization.SemistableReduction.SeriesFamilies.DescentHypotheses
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitsSubgroup (R : Subalgebra k K) : Subgroup Kˣ where
  carrier := {u | IsUnitIn R (u : K)}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by simp, by rw [Units.val_mul, mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩
  one_mem' := ⟨one_mem R, one_ne_zero, by simp⟩
  inv_mem' {a} ha := ⟨by rw [Units.val_inv_eq_inv_val]; exact ha.2.2, by simp, by
    rw [Units.val_inv_eq_inv_val, inv_inv]; exact ha.1⟩

theorem mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} {n₁ n₂ : K} (h₁ : n₁ ∈ Desingularization.LogRegularModels.monomials π z) (h₂ : n₂ ∈ Desingularization.LogRegularModels.monomials π z) :
    n₁ * n₂ ∈ Desingularization.LogRegularModels.monomials π z := by
  refine ⟨mul_mem h₁.1 h₂.1, mul_ne_zero h₁.2.1 h₂.2.1, fun f hf => ?_⟩
  obtain ⟨hfz, a, ha⟩ := h₁.2.2 hf
  obtain ⟨-, b, hb⟩ := h₂.2.2 hf
  obtain ⟨c, hc, hca⟩ := mem_span_singleton.mp ha
  obtain ⟨c', hc', hcb⟩ := mem_span_singleton.mp hb
  refine ⟨hfz, a + b, mem_span_singleton.mpr ⟨c * c', mul_mem hc hc', ?_⟩⟩
  rw [pow_add, hca, hcb]; ring

theorem one_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (h : π z ⊆ z) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π z :=
  ⟨one_mem z, one_ne_zero, fun f hf => ⟨h hf, 1, mem_span_singleton.mpr ⟨f, h hf, by ring⟩⟩⟩

theorem unit_mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} {u n : K} (hu : Desingularization.LogRegularModels.IsUnitIn z u) (hn : n ∈ Desingularization.LogRegularModels.monomials π z) :
    u * n ∈ Desingularization.LogRegularModels.monomials π z := by
  refine ⟨mul_mem hu.1 hn.1, mul_ne_zero hu.2.1 hn.2.1, fun f hf => ?_⟩
  obtain ⟨hfz, a, ha⟩ := hn.2.2 hf
  obtain ⟨c, hc, hca⟩ := mem_span_singleton.mp ha
  refine ⟨hfz, a, mem_span_singleton.mpr ⟨c * u⁻¹, mul_mem hc hu.2.2, ?_⟩⟩
  rw [hca]; field_simp [hu.2.1]

def monomialRatioSubgroup (π : Desingularization.LogRegularModels.IdealSheaf k K) (z : Subalgebra k K) (h : π z ⊆ z) : Subgroup Kˣ where
  carrier := {x | ∃ n₁ ∈ Desingularization.LogRegularModels.monomials π z, ∃ n₂ ∈ Desingularization.LogRegularModels.monomials π z, (x : K) = n₁ / n₂}
  mul_mem' := by
    rintro a b ⟨n₁, h₁, n₂, h₂, ha⟩ ⟨n₃, h₃, n₄, h₄, hb⟩
    refine ⟨n₁ * n₃, mul_mem_monomials h₁ h₃, n₂ * n₄, mul_mem_monomials h₂ h₄, ?_⟩
    rw [Units.val_mul, ha, hb]; field_simp
  one_mem' := ⟨1, one_mem_monomials h, 1, one_mem_monomials h, by simp⟩
  inv_mem' := by
    rintro a ⟨n₁, h₁, n₂, h₂, ha⟩
    exact ⟨n₂, h₂, n₁, h₁, by rw [Units.val_inv_eq_inv_val, ha, inv_div]⟩

section
variable {σ : Type} [Finite σ] {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.preservesCoeffs_span_singleton (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {n : K} (hn : n ∈ Desingularization.LogRegularModels.monomials π z) :
    PreservesCoeffs τ (Desingularization.LogRegularModels.spanIn z {n}) := by
  refine fun f hf => hK.kspan τ H.keep (S := {n}) (T := {n}) ?_ f hf
  rintro g rfl
  obtain ⟨u, hu, -, hτ⟩ := H.mapsToUnitMultiple_of_mem_monomials hK hn
  rw [hτ]; exact hasCoeffsIn_span_C_mul hu rfl

theorem DescentHypotheses.div_mem_of_mem_localization (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {n₁ n₂ : K} (h₁ : n₁ ∈ Desingularization.LogRegularModels.monomials π z)
    (h₂ : n₂ ∈ Desingularization.LogRegularModels.monomials π z) (h : n₂ / n₁ ∈ ξ) : n₂ / n₁ ∈ z := by
  have hs : ∀ n ∈ Desingularization.LogRegularModels.monomials π z, Desingularization.LogRegularModels.spanIn z {n} ⊆ z := fun n hn =>
    span_subset_subalgebra (Set.singleton_subset_iff.mpr hn.1)
  have := hK.ff τ H.move H.pt H.keep H.gen (hs n₁ h₁) (hs n₂ h₂) (span_idem _ _) (span_idem _ _)
    (H.preservesCoeffs_span_singleton hK h₁) (H.preservesCoeffs_span_singleton hK h₂) (by
      rw [span_span_of_le (H.le hB), span_span_of_le (H.le hB)]
      calc Desingularization.LogRegularModels.spanIn ξ {n₂} ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn ξ {n₁}) := span_mono (Set.singleton_subset_iff.mpr
            (mem_span_singleton.mpr ⟨n₂ / n₁, h, by field_simp [h₁.2.1]⟩))
        _ = _ := span_idem _ _)
  obtain ⟨c, hc, hcn⟩ := mem_span_singleton.mp (this (subset_span z {n₂} rfl))
  rw [hcn, mul_div_assoc, div_self h₁.2.1, mul_one]; exact hc

theorem DescentHypotheses.mem_unitsSubgroup_of_mem_localization (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {x : Kˣ}
    (hx : x ∈ monomialRatioSubgroup π z H.sub) (hu : x ∈ unitsSubgroup ξ) : x ∈ unitsSubgroup z := by
  obtain ⟨n₁, h₁, n₂, h₂, hx⟩ := hx
  change Desingularization.LogRegularModels.IsUnitIn ξ (x : K) at hu
  change Desingularization.LogRegularModels.IsUnitIn z (x : K)
  rw [hx] at hu ⊢
  refine ⟨H.div_mem_of_mem_localization hB hK h₂ h₁ hu.1, hu.2.1, ?_⟩
  have h2 := hu.2.2
  rw [inv_div] at h2 ⊢
  exact H.div_mem_of_mem_localization hB hK h₁ h₂ h2

end
end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
