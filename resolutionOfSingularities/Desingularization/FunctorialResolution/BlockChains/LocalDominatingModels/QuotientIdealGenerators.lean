import Desingularization.SemistableReduction.LocalDominatingModels.QuotientIdealGenerators
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PowerIdealGenerators
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.exists_isMonomialGenerators_quotientIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) {z : A.Point} (hz : IsRestriction D.i u z) (hrho : A.HasTaylorRadiusFormula t W z) (hsee : A.ModelBoundsTaylorNorm t A.unitIdeal z)
    {ys y' x3 : Subalgebra k D.B.K} (hys : IsCenterOnNormalizedBlowup D.B.F D.s u ys) (gys : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal ys) (hy' : IsCenterOnNormalizedBlowup D.B.F D.s' u y')
    (dy'ys : Desingularization.LogRegularModels.Dominates y' ys) (hx3 : IsCenterOnNormalizedBlowup D.B.F D.wallLevelCenterIdeal u x3) (hx3x : ∀ x, IsCenterOnNormalizedBlowup A.F W z x → Desingularization.LogRegularModels.Dominates x3 (x.map D.i))
    {ga : D.B.K} (hga : IsMonomialGenerators D.B.space D.B.F.π D.a x3 {ga})
    (htb : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenter x3 ∧ IsLogRegularAtCenterOnBlowup D.B.F D.s w ∧ w.HasCenter y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga) :
    ∃ gb, IsMonomialGenerators D.B.space D.B.F.π D.b x3 {gb} := by
  have hzt : z ∈ A.F.tube A.space := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_tube_of_isRestriction Fm D.cube hu hz
  obtain ⟨x, hxW, hzx, -, yA, hyA, hxy, m₁, hm₁, m₂, hm₂, Nr, hNr, cc, τ, hconst, htaylor, hP⟩ := hrho
  have hCzx : IsCenterOnNormalizedBlowup A.F W z x := ⟨hxW, hzx⟩
  have hCzy : IsCenterOnNormalizedBlowup A.F t z yA := ⟨hyA, hasCenter_of_dominates hzx hxy⟩
  have goodyA : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal yA := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C ht.1 hzt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGoodAtCenter_of_modelBoundsTaylorNorm_unitIdeal C ht hzt hsee) hCzy
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qs := D.st_s.1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨Rx, hRx, hxRx⟩ := exists_dominates_of_mem_normalizedBlowup hxW
  obtain ⟨R3, hMemBlowup, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have locx := L.valuation_point.cen_loc hzx
  have loc3 := L.valuation_point.cen_loc hx3.2
  have d3x := hx3x x hCzx
  have mt : ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal x, D.i m ∈ Desingularization.LogRegularModels.monomials D.B.uniformizerIdeal x3 := fun m hm =>
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.map_mem_monomials_of_dominates_map L D.i A.pp (fun R' hR' => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_dominates_map_of_isCube D.cube hR') D.cube.π_eq hRx locx hxRx hm hMemBlowup loc3 hx3R3 d3x
  have hgaM : ga ∈ Desingularization.LogRegularModels.monomials D.B.uniformizerIdeal x3 := hga.1 rfl
  refine ⟨_, C.cn.pr_mono qQs D.st_b.1 hx3.1 (C.cn.pr_of_norm qQs D.st_b.1 hx3.1 hNr
    (m₁ := ga ^ Nr * D.i m₂ ^ D.M) (m₂ := D.i m₁ ^ D.M)
    (mul_mem_monomials (pow_mem_monomials hgaM Nr hNr) (pow_mem_monomials (mt m₂ hm₂) D.M D.M_pos)) (pow_mem_monomials (mt m₁ hm₁) D.M D.M_pos) ?_)
    |>.choose_spec |> fun h => ⟨Set.singleton_subset_iff.2 h.1, h.2.1⟩⟩
  intro w hw
  obtain ⟨hw', hc3, hgs, hcy', hl, hna⟩ := htb w hw
  obtain ⟨wA, hwA, hr, -, hJeq, -⟩ := (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw'
  have hcx : wA.HasCenter x := hasCenter_of_comap_of_dominates hr hc3 d3x
  have hwAx : wA ∈ A.F.tube {x} := mem_tube_singleton_of_hasCenter hwA hcx
  have hCw : IsCenterOnNormalizedBlowup A.F t wA yA := ⟨hyA, hasCenter_of_dominates hcx hxy⟩
  have hgtw : IsLogRegularAtCenterOnBlowup A.F t wA := ⟨yA, hCw, goodyA⟩
  obtain ⟨h12, hPr⟩ := hP wA hwAx
  have tay := C.taylorExpansion A.K A.j A.F t W ht.1 hW.1 wA hwA yA hCw cc τ hconst htaylor
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 w hw' wA hr hgtw
  obtain ⟨yw, hyw⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qsB hw'
  have hysw : IsCenterOnNormalizedBlowup D.B.F D.s w ys := ⟨hys.1, hasCenter_of_dominates hcy' dy'ys⟩
  have lbw := (D.lref₁ w hw' yw ys hyw hysw).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C qsB hw' cg.1 hyw)
  have gw := C.lb.good D.B.pp qsB qs hw' hyw hysw (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C qsB hw' cg.1 hyw) lbw
  have hNw := D.idealNorm_eq_of_commonValue_le L Fm C hW hw' hgs hl
  have hnb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_pos_of_isGoodAtCenter C D.B hw' D.st_s D.st_b hgs
  have hna0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_nonneg L D.B hw' D.st_a
  set Λ := (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
  have hΛeq : Λ ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
    rw [hΛdef, Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
  have hwV : w ∈ D.B.F.tube D.centerSpace := ⟨hw'.1, hw'.2.1, y', ⟨hy'.1, ys, hys.1, gys, dy'ys⟩, hcy'⟩
  have hΛ1 : Λ ≤ 1 := (D.rad.num w hwV Λ hΛ0 hΛeq).1
  have hv2 : 0 < wA.v m₂ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.toFun_pos_of_mem_monomials L A.pp hRx hxRx hm₂ hwAx
  have hiff : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r ≤ Λ ↔ r ^ Nr * wA.v m₂ ≤ wA.v m₁) := by
    intro r h0 h1
    rw [← hPr r h0 h1, ← (D.spec w hw' hgs).2.2 Λ hΛ0 hΛeq r h0 h1, hNw.2.2.2.1]
    have e1 : ballSup D.B.F D.s D.pullbackOfW r w = ballSup A.F t W r wA := by
      rw [← (cg.2 W hW.1).2 r h0 h1]; exact ((gw.2.2 D.pullbackOfW qsW).2 r h0 h1)
    have e2 : D.B.idealNorm D.pullbackOfW w = A.idealNorm W wA := hJeq W hW.1.1
    rw [e1, e2]
    obtain ⟨hle, f, hf, d, hfd⟩ := tay.2 r h0 h1
    constructor
    · intro h f hf d; exact (hle f hf d).trans h
    · intro h; rw [← hfd]; exact h f hf d
  have key := pow_mul_pow_eq_of_radius_iff D.M_pos hNr hnb hna0 hv2 (wA.nonneg _) h12 hΛ0 hΛ1 hΛeq hiff
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  have hi1 : D.i m₁ ∈ w.R := mR _ (mt m₁ hm₁).1
  have hi2 : D.i m₂ ∈ w.R := mR _ (mt m₂ hm₂).1
  have hgaR : ga ∈ w.R := mR _ hgaM.1
  show D.B.idealNorm D.b w ^ Nr * w.v (D.i m₁ ^ D.M) = w.v (ga ^ Nr * D.i m₂ ^ D.M)
  rw [w.mul _ (pow_mem hgaR _) _ (pow_mem hi2 _), toFun_pow w hi1, toFun_pow w hgaR, toFun_pow w hi2, ← hna, ← hr.2, ← hr.2]
  exact key
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
