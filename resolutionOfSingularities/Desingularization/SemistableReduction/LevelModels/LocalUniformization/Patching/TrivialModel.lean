import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PrincipalLocus
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isOpenSubspace_self (L : AlgebraicLemmas vk) {W : ModelSpace vk K} (hv : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => L.var.pt hv hR⟩

theorem isOpenSubspace_of_subset {V U W : ModelSpace vk K} (h : IsOpenSubspace V U) (hU : U ⊆ W) : IsOpenSubspace V W :=
  ⟨h.1.trans hU, h.2⟩

theorem isAdmissibleBlowup_normalizedBlowup (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) {s} (hs : F.IsAdmissibleIdeal F.X s) : F.IsAdmissibleBlowup (normalizedBlowup F.X s) :=
  L.model.isModel_normalizedBlowup (L.model.self F).1 hs

theorem isSeparatedVariety_normalizedBlowup (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) {s} (hs : F.IsAdmissibleIdeal F.X s) : IsSeparatedVariety (normalizedBlowup F.X s) :=
  (L.model.var (isAdmissibleBlowup_normalizedBlowup L F hs)).1

theorem isAdmissibleIdeal_pullback (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) {s a} (hs : F.IsAdmissibleIdeal F.X s) (ha : F.IsAdmissibleIdeal F.X a) :
    F.IsAdmissibleIdeal (normalizedBlowup F.X s) (pullback F.X a) :=
  L.model.pullbackIdealQuasiCoherent K j F _ _ a (isAdmissibleBlowup_normalizedBlowup L F hs) (isOpenSubspace_self L (isSeparatedVariety_normalizedBlowup L F hs)) ha

theorem mem_top_of_isCoherentIdealSheaf {W : ModelSpace vk K} {J : IdealSheaf vk K} (L : AlgebraicLemmas vk) (hv : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J)
    (ht : (⊤ : Subalgebra vk.integer K) ∈ W) (x : K) : x ∈ J ⊤ := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := L.idls.at_pt (isOpenSubspace_self L hv) hJ ht
  rw [hT]
  have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra vk.integer K) T)
    (⟨x / f, Algebra.mem_top⟩ : (⊤ : Subalgebra vk.integer K)) (Submodule.subset_span hfT)
  rw [Subalgebra.smul_def] at h
  have h2 : x ∈ Submodule.span (⊤ : Subalgebra vk.integer K) T := by
    simpa [smul_eq_mul, div_mul_cancel₀ x hf0] using h
  exact h2

theorem top_mem_variety (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) : (⊤ : Subalgebra vk.integer K) ∈ F.X := L.var.top F.var

theorem one_mem_boundaryIdeal_top (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) : (1 : K) ∈ F.π ⊤ := mem_top_of_isCoherentIdealSheaf L F.var F.idl (top_mem_variety L F) 1

theorem mem_tube_of_support_eq_top (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) {w : SeminormPoint vk K} {R} (h : w.R = ⊤) (c : w.HasCenter R) :
    w ∈ F.tube {R} :=
  ⟨by rw [h]; exact top_mem_variety L F, by rw [h]; exact one_mem_boundaryIdeal_top L F, R, rfl, c⟩

theorem hasLogCoordinates_top (L : AlgebraicLemmas vk) (F : EquivariantVarietyWithBoundary vk K j) : HasLogCoordinates (pullback F.X F.π) ⊤ := by
  show Nonempty (LogCoordinates ⊤ (pullback F.X F.π ⊤))
  rw [L.idls.pull_self F.var F.idl (top_mem_variety L F)]
  exact F.reg ⊤ (top_mem_variety L F) (one_mem_boundaryIdeal_top L F)

theorem isOpenSubspace_principalLocus (L : AlgebraicLemmas vk) (G : TorusGrading vk K j) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hv : IsSeparatedVariety W)
    (hG : G.IsCoveredByHomogeneousCharts W) (hJ : IsCoherentIdealSheaf W J) (hJG : G.IsHomogeneousIdeal W J) :
    IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧ G.IsCoveredByHomogeneousCharts {R ∈ W | IsPrincipalAt J R} ∧
      (⊤ : Subalgebra vk.integer K) ∈ {R ∈ W | IsPrincipalAt J R} := by
  have e : {R ∈ W | IsPrincipalAt J R} = W ∩ normalizedBlowup W J := by
    ext R
    constructor
    · rintro ⟨hR, hp⟩; exact ⟨hR, (L.normalizedBlowup_properties.of_princ hv hJ hR).2 hp⟩
    · rintro ⟨hR, hp⟩; exact ⟨hR, (L.normalizedBlowup_properties.of_princ hv hJ hR).1 hp⟩
  have hn := L.normalizedBlowup_properties.var hv hJ
  refine ⟨(L.idls.unit_open (isOpenSubspace_self L hv) hJ).2.1, ?_, ?_⟩
  · rw [e]; exact L.standing_hypotheses.ii K j G W _ hG (hn.2.2.2 G hG hJG)
  · have ht := L.var.top hv
    exact ⟨ht, (L.normalizedBlowup_properties.of_princ hv hJ ht).1 (L.var.top hn.1)⟩

section
variable {w : SeminormPoint vk K} (h : w.R = ⊤)
include h
theorem mem_support (x : K) : x ∈ w.R := by rw [h]; exact Algebra.mem_top
theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y := w.mul x (mem_support h x) y (mem_support h y)
theorem toFun_pos {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  refine lt_of_le_of_ne (w.nonneg x) (Ne.symm fun h0 => ?_)
  have := ((w.supp x (mem_support h x)).1 h0)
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
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PrincipalLocus
