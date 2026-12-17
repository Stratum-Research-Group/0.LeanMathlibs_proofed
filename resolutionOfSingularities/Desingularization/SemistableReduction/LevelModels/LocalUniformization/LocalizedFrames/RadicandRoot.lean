import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.IdealNormArithmetic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem one_mem_monomials {K : Type u} [Field K] [Algebra k K] {π' : IdealSheaf vk K} {S : Subalgebra vk.integer K} (h : π' S ⊆ S) :
    (1 : K) ∈ monomials π' S :=
  ⟨one_mem _, one_ne_zero, fun f hf => ⟨h hf, 1, mem_span_singleton_iff.2 ⟨f, h hf, by ring⟩⟩⟩

theorem isGeneratedByMonomialsAt_idealPow_of_one_mem (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K}
    {S : Subalgebra vk.integer K} (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf vk K} {m : K} (h : IsGeneratedByMonomialsAt X π I S {m})
    (h1 : (1 : K) ∈ monomials (pullback X π) S) (n : ℕ) : IsGeneratedByMonomialsAt X π (idealPow I n) S {m ^ n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simpa using h1, isGeneratedAt_idealPow L hX hS hb h.2 0⟩
  · exact isGeneratedByMonomialsAt_idealPow L hX hS hb h hn

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)

set_option maxHeartbeats 1000000 in
theorem exists_radicand_root_isGeneratedByMonomialsAt (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hW : A.IsStableIdeal W) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.variety)
    (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1)) {ys y' x3 : Subalgebra vk.integer D.B.K}
    (hys : IsCenterOnModel D.B.F D.s u ys) (gys : HasLogCoordinates D.B.boundaryIdeal ys) (hy' : IsCenterOnModel D.B.F D.s' u y') (dy'ys : Dominates y' ys)
    (hx3 : IsCenterOnModel D.B.F D.wallLevelIdealMulRefined u x3) (d3 : Dominates x3 y') :
    ∃ ga gc gs' : D.B.K, IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.a x3 {ga} ∧ IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.c x3 {gc} ∧
      IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.s' x3 {gs'} ∧ (1 : D.B.K) ∈ monomials D.B.boundaryIdeal x3 ∧
      ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.variety ∧ w.HasCenter x3 ∧ HasLogCoordinatesAtCenter D.B.F D.s w ∧ w.HasCenter y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga := by
  have sπ := isStableIdeal_boundaryIdeal C D.B
  have sW := D.isStableIdeal_pulledWallIdeal Fm hW
  have qsW := sW.1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStableIdeal_levelIdeal C).1
  have qQ := (D.isStableIdeal_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStableIdeal_wallLevelIdealMulRefined Fm C hW).1
  obtain ⟨R3, hMemBlowup, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.variety, Dominates x3 R := ⟨R3, hMemBlowup, hx3R3⟩
  have prQs := isPrincipalAt_pullback_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨prQ, prs'⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  obtain ⟨prsW, prlev⟩ := (C.cn.pr_mul qQs qsW qlev hx3.1).1 prQ
  have d3s : Dominates x3 ys := dominates_trans d3 dy'ys
  have prs : IsPrincipalAt (pullback D.B.variety D.s) x3 := C.cn.pr_up qs qQs hys.1 hx3.1 d3s (isPrincipalAt_pullback_of_mem_normalizedBlowup L qs hys.1)
  obtain ⟨p₀, -, hpMS⟩ := exists_boundaryIdeal_isGeneratedByMonomialsAt L D.B hMemBlowup loc3 hx3R3
  obtain ⟨gW, hgWm, hgWs, hgWn⟩ := C.cn.pr_mono qQs qsW hx3.1 prsW
  obtain ⟨gs, hgsm, hgss, hgsn⟩ := C.cn.pr_mono qQs qs hx3.1 prs
  obtain ⟨p, hpm, hps, hpn⟩ := C.cn.pr_mono qQs sπ.1 hx3.1 ⟨p₀, hpMS.2⟩
  obtain ⟨gs', hgs'⟩ := exists_isGeneratedByMonomialsAt_of_isPrincipalAt C qQs qs' hx3.1 prs'
  have h1 : (1 : D.B.K) ∈ monomials D.B.boundaryIdeal x3 := by
    apply one_mem_monomials
    intro f hf
    change f ∈ pullback D.B.F.X D.B.F.π x3 at hf
    rw [hps, mem_span_singleton_iff] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    exact mul_mem hr hpm.1
  have msW : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.pulledWallIdeal x3 {gW} := ⟨Set.singleton_subset_iff.2 hgWm, hgWs⟩
  have mss : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.s x3 {gs} := ⟨Set.singleton_subset_iff.2 hgsm, hgss⟩
  have msπ : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.B.F.π x3 {p} := ⟨Set.singleton_subset_iff.2 hpm, hps⟩
  have htube : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.variety ∧ w.HasCenter x3 := fun w hw => mem_tube_and_hasCenter_of_mem_tube_singleton hMemBlowup hx3R3 hw
  have hgs_w : ∀ w ∈ D.B.F.tube {x3}, HasLogCoordinatesAtCenter D.B.F D.s w := fun w hw =>
    ⟨ys, ⟨hys.1, hasCenter_of_dominates (htube w hw).2 d3s⟩, gys⟩
  have hlevel := fun w hw => C.cn.level qQs (isStableIdeal_idealPow C _ sπ (D.M₀ + 1)).1 D.lam_st.1 hx3.1 prlev (w := w) hw
  have hsub := (hlevel u (mem_tube_singleton_of_hasCenter hu hx3.2)).2 (hlu.trans_eq (idealNorm_idealPow L D.B hu sπ _).symm)
  have hlw : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) := fun w hw => by
    exact ((hlevel w hw).1 hsub).trans_eq (idealNorm_idealPow L D.B (htube w hw).1 sπ _)
  have hN := fun w hw => D.idealNorm_eq_of_commonCoordinate_small L Fm C hW (htube w hw).1 (hgs_w w hw) (hlw w hw)
  have sHc : D.B.IsStableIdeal (idealMul D.pulledWallIdeal (idealMul (idealPow D.s D.d₁) (idealPow D.B.F.π D.d₂))) :=
    isStableIdeal_idealMul C _ sW (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ sπ _))
  have msHc := isGeneratedByMonomialsAt_idealMul L D.B.F.var loc3 b3 msW (isGeneratedByMonomialsAt_idealMul L D.B.F.var loc3 b3 (isGeneratedByMonomialsAt_idealPow_of_one_mem L D.B.F.var loc3 b3 mss h1 D.d₁)
    (isGeneratedByMonomialsAt_idealPow_of_one_mem L D.B.F.var loc3 b3 msπ h1 D.d₂))
  simp only [Set.singleton_mul_singleton] at msHc
  have nmHc : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (idealMul D.pulledWallIdeal (idealMul (idealPow D.s D.d₁) (idealPow D.B.F.π D.d₂))) w =
      D.B.idealNorm D.c w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.1, idealNorm_idealMul L D.B hw' sW (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ sπ _)),
      idealNorm_idealMul L D.B hw' (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ sπ _), idealNorm_idealPow L D.B hw' D.st_s, idealNorm_idealPow L D.B hw' sπ]
  have ec := C.cn.pr_of_le qQs D.st_c.1 sHc.1 hx3.1 ⟨_, msHc.2⟩ (fun w hw => (nmHc w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHc u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  have sHa : D.B.IsStableIdeal (idealMul (idealPow D.pulledWallIdeal D.M) (idealMul (idealPow D.s D.d₃) (idealPow D.B.F.π D.d₄))) :=
    isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ sW _) (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ sπ _))
  have msHa := isGeneratedByMonomialsAt_idealMul L D.B.F.var loc3 b3 (isGeneratedByMonomialsAt_idealPow_of_one_mem L D.B.F.var loc3 b3 msW h1 D.M)
    (isGeneratedByMonomialsAt_idealMul L D.B.F.var loc3 b3 (isGeneratedByMonomialsAt_idealPow_of_one_mem L D.B.F.var loc3 b3 mss h1 D.d₃) (isGeneratedByMonomialsAt_idealPow_of_one_mem L D.B.F.var loc3 b3 msπ h1 D.d₄))
  simp only [Set.singleton_mul_singleton] at msHa
  have nmHa : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (idealMul (idealPow D.pulledWallIdeal D.M) (idealMul (idealPow D.s D.d₃) (idealPow D.B.F.π D.d₄))) w =
      D.B.idealNorm D.a w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.2.1, idealNorm_idealMul L D.B hw' (isStableIdeal_idealPow C _ sW _) (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ sπ _)),
      idealNorm_idealMul L D.B hw' (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ sπ _), idealNorm_idealPow L D.B hw' D.st_s, idealNorm_idealPow L D.B hw' sπ,
      idealNorm_idealPow L D.B hw' sW]
  have ea := C.cn.pr_of_le qQs D.st_a.1 sHa.1 hx3.1 ⟨_, msHa.2⟩ (fun w hw => (nmHa w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHa u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  refine ⟨_, _, gs', ⟨msHa.1, ea.trans msHa.2⟩, ⟨msHc.1, ec.trans msHc.2⟩, hgs', h1, fun w hw => ?_⟩
  obtain ⟨hw', hc3⟩ := htube w hw
  refine ⟨hw', hc3, hgs_w w hw, hasCenter_of_dominates hc3 d3, hlw w hw, ?_⟩
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  rw [(hN w hw).2.2.2.2.2.1, (show D.B.idealNorm D.pulledWallIdeal w = w.v gW from hgWn w hw),
    (show D.B.idealNorm D.s w = w.v gs from hgsn w hw), (show D.B.idealNorm D.B.F.π w = w.v p from hpn w hw), w.mul _ (pow_mem (mR _ hgWm.1) _) _
    (mul_mem (pow_mem (mR _ hgsm.1) _) (pow_mem (mR _ hpm.1) _)), w.mul _ (pow_mem (mR _ hgsm.1) _) _
    (pow_mem (mR _ hpm.1) _), toFun_pow w (mR _ hgWm.1), toFun_pow w (mR _ hgsm.1), toFun_pow w (mR _ hpm.1)]
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
