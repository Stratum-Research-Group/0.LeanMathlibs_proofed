import Desingularization.SemistableReduction.SeriesFamilies.FractionFieldSpanning
import Desingularization.SemistableReduction.SeriesFamilies.TorusInvariantCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun a ha => Algebra.subset_adjoin (Or.inl ha)

lemma le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun a ha =>
  Algebra.subset_adjoin (show IsIntegral A a from isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))

lemma mem_of_mem_spec_normalization {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A)) {f : K} (hf : f ∈ A) : f ∈ R :=
  le_of_mem_spec h (le_normalization A hf)

lemma exists_boundaryIdeal_eq_spanIn_singleton (hI : CoherentIdealProperties k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (hpp : IsPrincipalUniformizer F) {x : Subalgebra k K} (hx : x ∈ F.X) :
    ∃ g, g ∈ x ∧ g ≠ 0 ∧ F.π x = Desingularization.LogRegularModels.spanIn x {g} := by
  obtain ⟨g, hg⟩ := hpp x hx
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self F.var) F.idl hx
  have hgπ : g ∈ F.π x := by rw [hg]; exact Submodule.subset_span rfl
  refine ⟨g, hsub hgπ, ?_, hg⟩
  rintro rfl
  have hf : f ∈ F.π x := by rw [hT]; exact Submodule.subset_span hfT
  rw [hg] at hf
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
  exact hf0 (by rw [← ha, smul_zero])

lemma div_mem_of_forall_toFun_le (hV : ValuativeCriterion k) {z : Subalgebra k K} (hz : IsPoint z) {c j : K}
    (h : ∀ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ → w.HasCenter z → w.v c ≤ w.v j) : c / j ∈ z := by
  refine (hV.mem hz).mpr fun w hw hc => ?_
  have hm : ∀ x y : K, w.v (x * y) = w.v x * w.v y := fun x y => w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)
  by_cases hj : j = 0
  · rw [hj, div_zero]
    have h0 : w.v 0 = 0 := (w.supp 0 (by rw [hw]; trivial)).mpr (fun h => h.2.1 rfl)
    rw [h0]; exact zero_le_one
  · rw [div_eq_mul_inv, hm]
    have h1 : w.v j * w.v j⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ hj, w.one]
    calc w.v c * w.v j⁻¹ ≤ w.v j * w.v j⁻¹ := mul_le_mul_of_nonneg_right (h w hw hc) (w.nonneg _)
      _ = 1 := h1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma hasCoeffsIn_expand_div (hS : CoeffSpanProperties k) (τ : SeriesAlgHom k K σ) (z : Subalgebra k K) {j f : K} (hj : j ≠ 0)
    (hjc : ∀ d, coeff d (τ j) / j ∈ z) (hfc : ∀ d, coeff d (τ f) / j ∈ z) (hτj : constantCoeff (τ j) = j) :
    HasCoeffsIn (z : Set K) (τ (f / j)) := by
  set u : MvPowerSeries σ K := fun d => coeff d (τ j) / j with hu
  set F' : MvPowerSeries σ K := fun d => coeff d (τ f) / j with hF'
  have hτj' : τ j = C j * u := by
    ext d; rw [coeff_C_mul]; change _ = j * (coeff d (τ j) / j); field_simp
  have hτf : τ f = C j * F' := by
    ext d; rw [coeff_C_mul]; change _ = j * (coeff d (τ f) / j); field_simp
  have hu1 : constantCoeff u = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (τ j) / j = 1
    rw [coeff_zero_eq_constantCoeff_apply, hτj, div_self hj]
  have hτ : τ f = τ (f / j) * τ j := by rw [← map_mul, div_mul_cancel₀ f hj]
  have hF'u : F' = τ (f / j) * u := by
    have e : C j * F' = C j * (τ (f / j) * u) := by rw [← hτf, hτ, hτj']; ring
    have hC : C j⁻¹ * C j = (1 : MvPowerSeries σ K) := by rw [← map_mul, inv_mul_cancel₀ hj, map_one]
    calc F' = C j⁻¹ * C j * F' := by rw [hC, one_mul]
      _ = C j⁻¹ * (C j * (τ (f / j) * u)) := by rw [mul_assoc, e]
      _ = _ := by rw [← mul_assoc, hC, one_mul]
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv (R := z) (F := u) (fun d => hjc d)
    (by rw [hu1]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩)
  have : τ (f / j) = F' * u⁻¹ := by rw [hF'u, mul_assoc, hmul, mul_one]
  rw [this]
  exact hasCoeffsIn_mul (fun d => hfc d) hinv

end
end Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
