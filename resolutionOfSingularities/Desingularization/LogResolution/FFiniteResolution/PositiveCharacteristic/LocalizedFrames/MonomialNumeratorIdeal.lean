import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.IdealNorm
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem one_mem_monomials {K : Type u} [Field K] [Algebra k K] {π' : IdealSheaf k K} {S : Subalgebra k K} (h : π' S ⊆ S) :
    (1 : K) ∈ monomials π' S :=
  ⟨one_mem _, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton_iff.2 ⟨f, h hf, by ring⟩⟩⟩

theorem isGeneratedByMonomials_powIdeal_singleton_pow (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K}
    {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf k K} {m : K} (h : IsGeneratedByMonomials X π I S {m})
    (h1 : (1 : K) ∈ monomials (pullback X π) S) (n : ℕ) : IsGeneratedByMonomials X π (powIdeal I n) S {m ^ n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simpa using h1, isGeneratedBy_powIdeal L hX hS hb h.2 0⟩
  · exact isGeneratedByMonomials_powIdeal L hX hS hb h hn

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

set_option maxHeartbeats 1000000 in
theorem exists_isGeneratedByMonomials_numeratorIdeal_scaledIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.space)
    (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1)) {ys y' x3 : Subalgebra k D.B.K}
    (hys : IsCenterOnBlowup D.B.F D.s u ys) (gys : IsLogRegular D.B.boundaryIdeal ys) (hy' : IsCenterOnBlowup D.B.F D.s' u y') (dy'ys : Dominates y' ys)
    (hx3 : IsCenterOnBlowup D.B.F D.weightedLevelRefinedIdeal u x3) (d3 : Dominates x3 y') :
    ∃ ga gc gs' : D.B.K, IsGeneratedByMonomials D.B.space D.B.F.π D.a x3 {ga} ∧ IsGeneratedByMonomials D.B.space D.B.F.π D.c x3 {gc} ∧
      IsGeneratedByMonomials D.B.space D.B.F.π D.s' x3 {gs'} ∧ (1 : D.B.K) ∈ monomials D.B.boundaryIdeal x3 ∧
      ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenterOn x3 ∧ IsLogRegularAtCenter D.B.F D.s w ∧ w.HasCenterOn y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga := by
  have sπ := isStable_boundaryIdeal C D.B
  have sW := D.isStable_pullbackOfW Fm hW
  have qsW := sW.1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStable_levelIdeal C).1
  have qQ := (D.isStable_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨R3, hMemSpace, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.space, Dominates x3 R := ⟨R3, hMemSpace, hx3R3⟩
  have prQs := isPrincipalAt_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨prQ, prs'⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  obtain ⟨prsW, prlev⟩ := (C.cn.pr_mul qQs qsW qlev hx3.1).1 prQ
  have d3s : Dominates x3 ys := dominates_trans d3 dy'ys
  have prs : IsPrincipalAt (pullback D.B.space D.s) x3 := C.cn.pr_up qs qQs hys.1 hx3.1 d3s (isPrincipalAt_of_mem_normalizedBlowup L qs hys.1)
  obtain ⟨p₀, -, hpMS⟩ := exists_boundaryIdeal_isGeneratedByMonomials L D.B hMemSpace loc3 hx3R3
  obtain ⟨gW, hgWm, hgWs, hgWn⟩ := C.cn.pr_mono qQs qsW hx3.1 prsW
  obtain ⟨gs, hgsm, hgss, hgsn⟩ := C.cn.pr_mono qQs qs hx3.1 prs
  obtain ⟨p, hpm, hps, hpn⟩ := C.cn.pr_mono qQs sπ.1 hx3.1 ⟨p₀, hpMS.2⟩
  obtain ⟨gs', hgs'⟩ := exists_isGeneratedByMonomials_of_isPrincipalAt C qQs qs' hx3.1 prs'
  have h1 : (1 : D.B.K) ∈ monomials D.B.boundaryIdeal x3 := by
    apply one_mem_monomials
    intro f hf
    change f ∈ pullback D.B.F.X D.B.F.π x3 at hf
    rw [hps, mem_spanIn_singleton_iff] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    exact mul_mem hr hpm.1
  have msW : IsGeneratedByMonomials D.B.space D.B.F.π D.pullbackWeightIdeal x3 {gW} := ⟨Set.singleton_subset_iff.2 hgWm, hgWs⟩
  have mss : IsGeneratedByMonomials D.B.space D.B.F.π D.s x3 {gs} := ⟨Set.singleton_subset_iff.2 hgsm, hgss⟩
  have msπ : IsGeneratedByMonomials D.B.space D.B.F.π D.B.F.π x3 {p} := ⟨Set.singleton_subset_iff.2 hpm, hps⟩
  have htube : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenterOn x3 := fun w hw => mem_tube_and_hasCenter_of_mem_tube_singleton hMemSpace hx3R3 hw
  have hgs_w : ∀ w ∈ D.B.F.tube {x3}, IsLogRegularAtCenter D.B.F D.s w := fun w hw =>
    ⟨ys, ⟨hys.1, hasCenter_of_dominates (htube w hw).2 d3s⟩, gys⟩
  have hlevel := fun w hw => C.cn.level qQs (isStable_powIdeal C _ sπ (D.M₀ + 1)).1 D.lam_st.1 hx3.1 prlev (w := w) hw
  have hsub := (hlevel u (mem_tube_singleton_of_hasCenter hu hx3.2)).2 (hlu.trans_eq (idealNorm_powIdeal L D.B hu sπ _).symm)
  have hlw : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) := fun w hw => by
    exact ((hlevel w hw).1 hsub).trans_eq (idealNorm_powIdeal L D.B (htube w hw).1 sπ _)
  have hN := fun w hw => D.idealNorm_formulas_of_coordinate_le L Fm C hW (htube w hw).1 (hgs_w w hw) (hlw w hw)
  have sHc : D.B.IsStable (mulIdeal D.pullbackWeightIdeal (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.B.F.π D.d₂))) :=
    isStable_mulIdeal C _ sW (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _))
  have msHc := isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 msW (isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 mss h1 D.d₁)
    (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 msπ h1 D.d₂))
  simp only [Set.singleton_mul_singleton] at msHc
  have nmHc : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (mulIdeal D.pullbackWeightIdeal (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.B.F.π D.d₂))) w =
      D.B.idealNorm D.c w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.1, idealNorm_mulIdeal L D.B hw' sW (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _)),
      idealNorm_mulIdeal L D.B hw' (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _), idealNorm_powIdeal L D.B hw' D.st_s, idealNorm_powIdeal L D.B hw' sπ]
  have ec := C.cn.pr_of_le qQs D.st_c.1 sHc.1 hx3.1 ⟨_, msHc.2⟩ (fun w hw => (nmHc w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHc u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  have sHa : D.B.IsStable (mulIdeal (powIdeal D.pullbackWeightIdeal D.M) (mulIdeal (powIdeal D.s D.d₃) (powIdeal D.B.F.π D.d₄))) :=
    isStable_mulIdeal C _ (isStable_powIdeal C _ sW _) (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _))
  have msHa := isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 msW h1 D.M)
    (isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 mss h1 D.d₃) (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 msπ h1 D.d₄))
  simp only [Set.singleton_mul_singleton] at msHa
  have nmHa : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (mulIdeal (powIdeal D.pullbackWeightIdeal D.M) (mulIdeal (powIdeal D.s D.d₃) (powIdeal D.B.F.π D.d₄))) w =
      D.B.idealNorm D.a w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.2.1, idealNorm_mulIdeal L D.B hw' (isStable_powIdeal C _ sW _) (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _)),
      idealNorm_mulIdeal L D.B hw' (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _), idealNorm_powIdeal L D.B hw' D.st_s, idealNorm_powIdeal L D.B hw' sπ,
      idealNorm_powIdeal L D.B hw' sW]
  have ea := C.cn.pr_of_le qQs D.st_a.1 sHa.1 hx3.1 ⟨_, msHa.2⟩ (fun w hw => (nmHa w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHa u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  refine ⟨_, _, gs', ⟨msHa.1, ea.trans msHa.2⟩, ⟨msHc.1, ec.trans msHc.2⟩, hgs', h1, fun w hw => ?_⟩
  obtain ⟨hw', hc3⟩ := htube w hw
  refine ⟨hw', hc3, hgs_w w hw, hasCenter_of_dominates hc3 d3, hlw w hw, ?_⟩
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  rw [(hN w hw).2.2.2.2.2.1, (show D.B.idealNorm D.pullbackWeightIdeal w = w.v gW from hgWn w hw),
    (show D.B.idealNorm D.s w = w.v gs from hgsn w hw), (show D.B.idealNorm D.B.F.π w = w.v p from hpn w hw), w.mul _ (pow_mem (mR _ hgWm.1) _) _
    (mul_mem (pow_mem (mR _ hgsm.1) _) (pow_mem (mR _ hpm.1) _)), w.mul _ (pow_mem (mR _ hgsm.1) _) _
    (pow_mem (mR _ hpm.1) _), toFun_pow w (mR _ hgWm.1), toFun_pow w (mR _ hgsm.1), toFun_pow w (mR _ hpm.1)]
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
