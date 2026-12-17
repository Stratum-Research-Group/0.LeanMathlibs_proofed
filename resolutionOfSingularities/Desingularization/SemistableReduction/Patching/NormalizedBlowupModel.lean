import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
namespace Desingularization.SemistableReduction.Cubes.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isOpenSubspace_self (L : LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hv : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => L.var.pt hv hR⟩

theorem isOpenSubspace_of_subset {V U W : Desingularization.LogRegularModels.Model k K} (h : Desingularization.LogRegularModels.IsOpenSubspace V U) (hU : U ⊆ W) : Desingularization.LogRegularModels.IsOpenSubspace V W :=
  ⟨h.1.trans hU, h.2⟩

theorem isNormalizedBlowupModel_normalizedBlowup (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s} (hs : F.IsAdmissibleIdeal F.X s) : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X s) :=
  L.model.isModel_blowup (L.model.self F).1 hs

theorem isNormalVariety_normalizedBlowup (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s} (hs : F.IsAdmissibleIdeal F.X s) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X s) :=
  (L.model.var (isNormalizedBlowupModel_normalizedBlowup L F hs)).1

theorem isAdmissibleIdeal_pullback_normalizedBlowup (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s a} (hs : F.IsAdmissibleIdeal F.X s) (ha : F.IsAdmissibleIdeal F.X a) :
    F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X s) (Desingularization.LogRegularModels.pullback F.X a) :=
  L.model.pullbackIdealQuasiCoherent K j F _ _ a (isNormalizedBlowupModel_normalizedBlowup L F hs) (isOpenSubspace_self L (isNormalVariety_normalizedBlowup L F hs)) ha

theorem mem_top_of_isCoherentIdeal {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (L : LocalAlgebraInputs k) (hv : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (ht : (⊤ : Subalgebra k K) ∈ W) (x : K) : x ∈ J ⊤ := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := L.idls.at_pt (isOpenSubspace_self L hv) hJ ht
  rw [hT]
  have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) T)
    (⟨x / f, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (Submodule.subset_span hfT)
  rw [Subalgebra.smul_def] at h
  have h2 : x ∈ Submodule.span (⊤ : Subalgebra k K) T := by
    simpa [smul_eq_mul, div_mul_cancel₀ x hf0] using h
  exact h2

theorem top_mem_variety (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : (⊤ : Subalgebra k K) ∈ F.X := L.var.top F.var

theorem one_mem_boundaryIdeal_top (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : (1 : K) ∈ F.π ⊤ :=
  mem_top_of_isCoherentIdeal L F.var F.idl (top_mem_variety L F) 1

theorem mem_tube_of_ring_eq_top (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {w : Desingularization.LogRegularModels.SeminormPoint k K} {R} (h : w.R = ⊤) (c : w.HasCenter R) :
    w ∈ F.tube {R} :=
  ⟨by rw [h]; exact top_mem_variety L F, by rw [h]; exact one_mem_boundaryIdeal_top L F, R, rfl, c⟩

theorem isLogRegular_boundaryIdeal_top (L : LocalAlgebraInputs k) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ⊤ := by
  show Nonempty (Desingularization.LogRegularModels.LogCoordinates ⊤ (Desingularization.LogRegularModels.pullback F.X F.π ⊤))
  rw [L.idls.pull_self F.var F.idl (top_mem_variety L F)]
  exact F.reg ⊤ (top_mem_variety L F) (one_mem_boundaryIdeal_top L F)

theorem isOpenSubspace_setOf_isPrincipalAt (L : LocalAlgebraInputs k) (G : Desingularization.LogRegularModels.TorusGrading k K j) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hv : Desingularization.LogRegularModels.IsNormalVariety W)
    (hG : G.IsCoveredByInvariantCharts W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hJG : G.IsInvariantIdeal W J) :
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧ G.IsCoveredByInvariantCharts {R ∈ W | IsPrincipalAt J R} ∧
      (⊤ : Subalgebra k K) ∈ {R ∈ W | IsPrincipalAt J R} := by
  have e : {R ∈ W | IsPrincipalAt J R} = W ∩ Desingularization.LogRegularModels.normalizedBlowup W J := by
    ext R
    constructor
    · rintro ⟨hR, hp⟩; exact ⟨hR, (L.normalizedBlowupChartDescription.of_princ hv hJ hR).2 hp⟩
    · rintro ⟨hR, hp⟩; exact ⟨hR, (L.normalizedBlowupChartDescription.of_princ hv hJ hR).1 hp⟩
  have hn := L.normalizedBlowupChartDescription.var hv hJ
  refine ⟨(L.idls.unit_open (isOpenSubspace_self L hv) hJ).2.1, ?_, ?_⟩
  · rw [e]; exact L.resolutionHypotheses_of_logRegularChartProperties.ii K j G W _ hG (hn.2.2.2 G hG hJG)
  · have ht := L.var.top hv
    exact ⟨ht, (L.normalizedBlowupChartDescription.of_princ hv hJ ht).1 (L.var.top hn.1)⟩

section
variable {w : Desingularization.LogRegularModels.SeminormPoint k K} (h : w.R = ⊤)
include h

theorem mem_ring (x : K) : x ∈ w.R := by rw [h]; exact Algebra.mem_top

theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y := w.mul x (mem_ring h x) y (mem_ring h y)

theorem toFun_pos {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  refine lt_of_le_of_ne (w.nonneg x) (Ne.symm fun h0 => ?_)
  have := ((w.supp x (mem_ring h x)).1 h0)
  rw [h] at this
  exact this ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

theorem toFun_inv {x : K} (hx : x ≠ 0) : w.v x⁻¹ = (w.v x)⁻¹ := by
  have h1 : w.v x * w.v x⁻¹ = 1 := by rw [← toFun_mul h, mul_inv_cancel₀ hx, w.one]
  field_simp [(toFun_pos h hx).ne'] at h1 ⊢
  linarith

theorem toFun_pow (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, toFun_mul h, ih, pow_succ]

theorem toFun_div {x y : K} (hy : y ≠ 0) : w.v (x / y) = w.v x / w.v y := by
  rw [div_eq_mul_inv, toFun_mul h, toFun_inv h hy, div_eq_mul_inv]

end
end Desingularization.SemistableReduction.Cubes.NormalizedBlowup
