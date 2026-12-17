import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.RadicandRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem pow_mul_pow_eq_of_le_iff {Λ na nb v1 v2 : ℝ} {M Nr : ℕ} (hM : 0 < M) (hNr : 0 < Nr) (hnb : 0 < nb) (hna : 0 ≤ na)
    (hv2 : 0 < v2) (hv1 : 0 ≤ v1) (h12 : v1 ≤ v2) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (hΛ : Λ ^ M * nb = na)
    (hiff : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r ≤ Λ ↔ r ^ Nr * v2 ≤ v1)) : nb ^ Nr * v1 ^ M = na ^ Nr * v2 ^ M := by
  set q := v1 / v2 with hq
  have hq0 : 0 ≤ q := div_nonneg hv1 hv2.le
  have hq1 : q ≤ 1 := (div_le_one hv2).2 h12
  set ρ := q ^ ((Nr : ℝ)⁻¹) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hq0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hq0 hq1 (by positivity)
  have hρN : ρ ^ Nr = q := Real.rpow_inv_natCast_pow hq0 hNr.ne'
  have h1 : Λ ^ Nr * v2 ≤ v1 := (hiff Λ hΛ0 hΛ1).1 le_rfl
  have h2 : ρ ≤ Λ := (hiff ρ hρ0 hρ1).2 (by rw [hρN, hq, div_mul_cancel₀ _ hv2.ne'])
  have h3 : Λ ^ Nr = q := by
    apply le_antisymm
    · rw [hq, le_div_iff₀ hv2]; exact h1
    · rw [← hρN]; exact pow_le_pow_left₀ hρ0 h2 Nr
  have e1 : na ^ Nr = Λ ^ (M * Nr) * nb ^ Nr := by rw [← hΛ, mul_pow, pow_mul]
  have e2 : v1 ^ M = Λ ^ (M * Nr) * v2 ^ M := by
    rw [mul_comm M Nr, pow_mul, h3, hq, div_pow, div_mul_cancel₀ _ (pow_pos hv2 M).ne']
  rw [e1, e2]; ring

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)

set_option maxHeartbeats 1000000 in
theorem exists_isGeneratedByMonomialsAt_of_radicand_monomial (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.variety) {z : A.Point} (hz : IsRestriction D.i u z) (hrho : A.BallRadiusIsMonomialRoot t W z) (hsee : A.BoundsIdealAt t A.unitIdeal z)
    {ys y' x3 : Subalgebra vk.integer D.B.K} (hys : IsCenterOnModel D.B.F D.s u ys) (gys : HasLogCoordinates D.B.boundaryIdeal ys) (hy' : IsCenterOnModel D.B.F D.s' u y')
    (dy'ys : Dominates y' ys) (hx3 : IsCenterOnModel D.B.F D.wallLevelIdealMulRefined u x3) (hx3x : ∀ x, IsCenterOnModel A.F W z x → Dominates x3 (x.map D.i))
    {ga : D.B.K} (hga : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.a x3 {ga})
    (htb : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.variety ∧ w.HasCenter x3 ∧ HasLogCoordinatesAtCenter D.B.F D.s w ∧ w.HasCenter y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga) :
    ∃ gb, IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.b x3 {gb} := by
  have hzt : z ∈ A.F.tube A.variety := mem_tube_of_isRestriction Fm D.cube hu hz
  obtain ⟨x, hxW, hzx, -, yA, hyA, hxy, m₁, hm₁, m₂, hm₂, Nr, hNr, cc, τ, hconst, htaylor, hP⟩ := hrho
  have hCzx : IsCenterOnModel A.F W z x := ⟨hxW, hzx⟩
  have hCzy : IsCenterOnModel A.F t z yA := ⟨hyA, hasCenter_of_dominates hzx hxy⟩
  have goodyA : HasLogCoordinates A.boundaryIdeal yA := hasLogCoordinates_of_isCenterOnModel C ht.1 hzt (hasLogCoordinatesAtCenter_of_boundsIdealAt_unitIdeal C ht hzt hsee) hCzy
  have qsB := (D.isStableIdeal_pulledCenterIdeal Fm ht).1
  have qsW := (D.isStableIdeal_pulledWallIdeal Fm hW).1
  have qs := D.st_s.1
  have qQs := (D.isStableIdeal_wallLevelIdealMulRefined Fm C hW).1
  obtain ⟨Rx, hRx, hxRx⟩ := exists_dominates_of_mem_normalizedBlowup hxW
  obtain ⟨R3, hMemBlowup, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have locx := L.valuation_point.cen_loc hzx
  have loc3 := L.valuation_point.cen_loc hx3.2
  have d3x := hx3x x hCzx
  have mt : ∀ m ∈ monomials A.boundaryIdeal x, D.i m ∈ monomials D.B.boundaryIdeal x3 := fun m hm =>
    map_mem_monomials_pullbackIdeal L D.i A.pp (fun R' hR' => exists_dominates_map_of_isCube D.cube hR') D.cube.π_eq hRx locx hxRx hm hMemBlowup loc3 hx3R3 d3x
  have hgaM : ga ∈ monomials D.B.boundaryIdeal x3 := hga.1 rfl
  refine ⟨_, C.cn.pr_mono qQs D.st_b.1 hx3.1 (C.cn.pr_of_norm qQs D.st_b.1 hx3.1 hNr
    (m₁ := ga ^ Nr * D.i m₂ ^ D.M) (m₂ := D.i m₁ ^ D.M)
    (mul_mem_monomials (pow_mem_monomials hgaM Nr hNr) (pow_mem_monomials (mt m₂ hm₂) D.M D.M_pos)) (pow_mem_monomials (mt m₁ hm₁) D.M D.M_pos) ?_)
    |>.choose_spec |> fun h => ⟨Set.singleton_subset_iff.2 h.1, h.2.1⟩⟩
  intro w hw
  obtain ⟨hw', hc3, hgs, hcy', hl, hna⟩ := htb w hw
  obtain ⟨wA, hwA, hr, -, hJeq, -⟩ := (Fm.cube_properties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw'
  have hcx : wA.HasCenter x := hasCenter_of_restriction hr hc3 d3x
  have hwAx : wA ∈ A.F.tube {x} := mem_tube_singleton_of_hasCenter hwA hcx
  have hCw : IsCenterOnModel A.F t wA yA := ⟨hyA, hasCenter_of_dominates hcx hxy⟩
  have hgtw : HasLogCoordinatesAtCenter A.F t wA := ⟨yA, hCw, goodyA⟩
  obtain ⟨h12, hPr⟩ := hP wA hwAx
  have tay := C.taylor_expansion A.K A.j A.F t W ht.1 hW.1 wA hwA yA hCw cc τ hconst htaylor
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 w hw' wA hr hgtw
  obtain ⟨yw, hyw⟩ := exists_isCenterOnModel C qsB hw'
  have hysw : IsCenterOnModel D.B.F D.s w ys := ⟨hys.1, hasCenter_of_dominates hcy' dy'ys⟩
  have lbw := (D.lref₁ w hw' yw ys hyw hysw).2 (hasLogCoordinates_of_isCenterOnModel C qsB hw' cg.1 hyw)
  have gw := C.lb.good D.B.pp qsB qs hw' hyw hysw (hasLogCoordinates_of_isCenterOnModel C qsB hw' cg.1 hyw) lbw
  have hNw := D.idealNorm_eq_of_commonCoordinate_small L Fm C hW hw' hgs hl
  have hnb := idealNorm_pos C D.B hw' D.st_s D.st_b hgs
  have hna0 := idealNorm_nonneg L D.B hw' D.st_a
  set Λ := (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
  have hΛeq : Λ ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
    rw [hΛdef, Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
  have hwV : w ∈ D.B.F.tube D.dominatingModels := ⟨hw'.1, hw'.2.1, y', ⟨hy'.1, ys, hys.1, gys, dy'ys⟩, hcy'⟩
  have hΛ1 : Λ ≤ 1 := (D.rad.num w hwV Λ hΛ0 hΛeq).1
  have hv2 : 0 < wA.v m₂ := toFun_pos_of_mem_monomials L A.pp hRx hxRx hm₂ hwAx
  have hiff : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r ≤ Λ ↔ r ^ Nr * wA.v m₂ ≤ wA.v m₁) := by
    intro r h0 h1
    rw [← hPr r h0 h1, ← (D.spec w hw' hgs).2.2 Λ hΛ0 hΛeq r h0 h1, hNw.2.2.2.1]
    have e1 : supNormOnBall D.B.F D.s D.pulledWallIdeal r w = supNormOnBall A.F t W r wA := by
      rw [← (cg.2 W hW.1).2 r h0 h1]; exact ((gw.2.2 D.pulledWallIdeal qsW).2 r h0 h1)
    have e2 : D.B.idealNorm D.pulledWallIdeal w = A.idealNorm W wA := hJeq W hW.1.1
    rw [e1, e2]
    obtain ⟨hle, f, hf, d, hfd⟩ := tay.2 r h0 h1
    constructor
    · intro h f hf d; exact (hle f hf d).trans h
    · intro h; rw [← hfd]; exact h f hf d
  have key := pow_mul_pow_eq_of_le_iff D.M_pos hNr hnb hna0 hv2 (wA.nonneg _) h12 hΛ0 hΛ1 hΛeq hiff
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  have hi1 : D.i m₁ ∈ w.R := mR _ (mt m₁ hm₁).1
  have hi2 : D.i m₂ ∈ w.R := mR _ (mt m₂ hm₂).1
  have hgaR : ga ∈ w.R := mR _ hgaM.1
  show D.B.idealNorm D.b w ^ Nr * w.v (D.i m₁ ^ D.M) = w.v (ga ^ Nr * D.i m₂ ^ D.M)
  rw [w.mul _ (pow_mem hgaR _) _ (pow_mem hi2 _), toFun_pow w hi1, toFun_pow w hgaR, toFun_pow w hi2, ← hna, ← hr.2, ← hr.2]
  exact key
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
