import Desingularization.SemistableReduction.LocalDominatingModels.PowerIdealGenerators
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CommonValueIdealNorm
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal_of_one_mem_monomials (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {S : Subalgebra k K} (hS : BirationalAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S R) {I : Desingularization.LogRegularModels.IdealSheaf k K} {m : K} (h : IsMonomialGenerators X π I S {m})
    (h1 : (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π) S) (n : ℕ) : IsMonomialGenerators X π (powIdeal I n) S {m ^ n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simpa using h1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGeneratedBy_powIdeal L hX hS hb h.2 0⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal L hX hS hb h hn

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.exists_isMonomialGenerators_powerIdeal_firstPowerIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hW : A.IsStable W) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.space)
    (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1)) {ys y' x3 : Subalgebra k D.B.K}
    (hys : IsCenterOnNormalizedBlowup D.B.F D.s u ys) (gys : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal ys) (hy' : IsCenterOnNormalizedBlowup D.B.F D.s' u y') (dy'ys : Desingularization.LogRegularModels.Dominates y' ys)
    (hx3 : IsCenterOnNormalizedBlowup D.B.F D.wallLevelCenterIdeal u x3) (d3 : Desingularization.LogRegularModels.Dominates x3 y') :
    ∃ ga gc gs' : D.B.K, IsMonomialGenerators D.B.space D.B.F.π D.a x3 {ga} ∧ IsMonomialGenerators D.B.space D.B.F.π D.c x3 {gc} ∧
      IsMonomialGenerators D.B.space D.B.F.π D.s' x3 {gs'} ∧ (1 : D.B.K) ∈ Desingularization.LogRegularModels.monomials D.B.uniformizerIdeal x3 ∧
      ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenter x3 ∧ IsLogRegularAtCenterOnBlowup D.B.F D.s w ∧ w.HasCenter y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga := by
  have sπ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_boundaryIdeal C D.B
  have sW := D.isStable_pullbackOfW Fm hW
  have qsW := sW.1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStable_levelIdeal C).1
  have qQ := (D.isStable_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨R3, hMemBlowup, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.space, Desingularization.LogRegularModels.Dominates x3 R := ⟨R3, hMemBlowup, hx3R3⟩
  have prQs := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨prQ, prs'⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  obtain ⟨prsW, prlev⟩ := (C.cn.pr_mul qQs qsW qlev hx3.1).1 prQ
  have d3s : Desingularization.LogRegularModels.Dominates x3 ys := dominates_trans d3 dy'ys
  have prs : IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B.space D.s) x3 := C.cn.pr_up qs qQs hys.1 hx3.1 d3s (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup L qs hys.1)
  obtain ⟨p₀, -, hpMS⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_boundaryIdeal L D.B hMemBlowup loc3 hx3R3
  obtain ⟨gW, hgWm, hgWs, hgWn⟩ := C.cn.pr_mono qQs qsW hx3.1 prsW
  obtain ⟨gs, hgsm, hgss, hgsn⟩ := C.cn.pr_mono qQs qs hx3.1 prs
  obtain ⟨p, hpm, hps, hpn⟩ := C.cn.pr_mono qQs sπ.1 hx3.1 ⟨p₀, hpMS.2⟩
  obtain ⟨gs', hgs'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_singleton_of_isPrincipalAt C qQs qs' hx3.1 prs'
  have h1 : (1 : D.B.K) ∈ Desingularization.LogRegularModels.monomials D.B.uniformizerIdeal x3 := by
    apply one_mem_monomials_of_subset
    intro f hf
    change f ∈ Desingularization.LogRegularModels.pullback D.B.F.X D.B.F.π x3 at hf
    rw [hps, mem_spanIn_singleton_iff] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    exact mul_mem hr hpm.1
  have msW : IsMonomialGenerators D.B.space D.B.F.π D.pullbackOfW x3 {gW} := ⟨Set.singleton_subset_iff.2 hgWm, hgWs⟩
  have mss : IsMonomialGenerators D.B.space D.B.F.π D.s x3 {gs} := ⟨Set.singleton_subset_iff.2 hgsm, hgss⟩
  have msπ : IsMonomialGenerators D.B.space D.B.F.π D.B.F.π x3 {p} := ⟨Set.singleton_subset_iff.2 hpm, hps⟩
  have htube : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenter x3 := fun w hw => mem_tube_and_hasCenter_of_mem_tube_singleton hMemBlowup hx3R3 hw
  have hgs_w : ∀ w ∈ D.B.F.tube {x3}, IsLogRegularAtCenterOnBlowup D.B.F D.s w := fun w hw =>
    ⟨ys, ⟨hys.1, hasCenter_of_dominates (htube w hw).2 d3s⟩, gys⟩
  have hlevel := fun w hw => C.cn.level qQs (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ (D.M₀ + 1)).1 D.lam_st.1 hx3.1 prlev (w := w) hw
  have hsub := (hlevel u (mem_tube_singleton_of_hasCenter hu hx3.2)).2 (hlu.trans_eq (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hu sπ _).symm)
  have hlw : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) := fun w hw => by
    exact ((hlevel w hw).1 hsub).trans_eq (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B (htube w hw).1 sπ _)
  have hN := fun w hw => D.idealNorm_eq_of_commonValue_le L Fm C hW (htube w hw).1 (hgs_w w hw) (hlw w hw)
  have sHc : D.B.IsStable (mulIdeal D.pullbackOfW (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.B.F.π D.d₂))) :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ sW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _))
  have msHc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var loc3 b3 msW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var loc3 b3 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal_of_one_mem_monomials L D.B.F.var loc3 b3 mss h1 D.d₁)
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal_of_one_mem_monomials L D.B.F.var loc3 b3 msπ h1 D.d₂))
  simp only [Set.singleton_mul_singleton] at msHc
  have nmHc : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (mulIdeal D.pullbackOfW (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.B.F.π D.d₂))) w =
      D.B.idealNorm D.c w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal L D.B hw' sW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _)),
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal L D.B hw' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw' D.st_s, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw' sπ]
  have ec := C.cn.pr_of_le qQs D.st_c.1 sHc.1 hx3.1 ⟨_, msHc.2⟩ (fun w hw => (nmHc w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHc u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  have sHa : D.B.IsStable (mulIdeal (powIdeal D.pullbackOfW D.M) (mulIdeal (powIdeal D.s D.d₃) (powIdeal D.B.F.π D.d₄))) :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sW _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _))
  have msHa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var loc3 b3 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal_of_one_mem_monomials L D.B.F.var loc3 b3 msW h1 D.M)
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var loc3 b3 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal_of_one_mem_monomials L D.B.F.var loc3 b3 mss h1 D.d₃) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal_of_one_mem_monomials L D.B.F.var loc3 b3 msπ h1 D.d₄))
  simp only [Set.singleton_mul_singleton] at msHa
  have nmHa : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (mulIdeal (powIdeal D.pullbackOfW D.M) (mulIdeal (powIdeal D.s D.d₃) (powIdeal D.B.F.π D.d₄))) w =
      D.B.idealNorm D.a w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.2.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal L D.B hw' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sW _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _)),
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal L D.B hw' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw' D.st_s, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw' sπ,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw' sW]
  have ea := C.cn.pr_of_le qQs D.st_a.1 sHa.1 hx3.1 ⟨_, msHa.2⟩ (fun w hw => (nmHa w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHa u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  refine ⟨_, _, gs', ⟨msHa.1, ea.trans msHa.2⟩, ⟨msHc.1, ec.trans msHc.2⟩, hgs', h1, fun w hw => ?_⟩
  obtain ⟨hw', hc3⟩ := htube w hw
  refine ⟨hw', hc3, hgs_w w hw, hasCenter_of_dominates hc3 d3, hlw w hw, ?_⟩
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  rw [(hN w hw).2.2.2.2.2.1, (show D.B.idealNorm D.pullbackOfW w = w.v gW from hgWn w hw),
    (show D.B.idealNorm D.s w = w.v gs from hgsn w hw), (show D.B.idealNorm D.B.F.π w = w.v p from hpn w hw),
    w.mul _ (pow_mem (mR _ hgWm.1) _) _
    (mul_mem (pow_mem (mR _ hgsm.1) _) (pow_mem (mR _ hpm.1) _)), w.mul _ (pow_mem (mR _ hgsm.1) _) _
    (pow_mem (mR _ hpm.1) _), toFun_pow w (mR _ hgWm.1), toFun_pow w (mR _ hgsm.1), toFun_pow w (mR _ hpm.1)]
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
