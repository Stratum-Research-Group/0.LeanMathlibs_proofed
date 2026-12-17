import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.LambdaVariable
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedTorsorMapOfDeformation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.HomogeneousExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ModUniformizerHom
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPolynomial DirectSum

universe u

namespace LocalTranslationGrading
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TorsorGrading (HasCoeffsOfWeight HasWeightInLocalization quotientGrading coeffwiseGradedProj hasCoeffsOfWeight_coeffwiseGradedProj coeffwiseGradedProj_mul_left coeffwiseGradedProj_eq_self gradedProj_eval₂Hom mul_mem_grade_add
  hasCoeffsOfWeight_mul hasCoeffsOfWeight_pow hasWeightInLocalization_algebraMap hasWeightInLocalization_mul hasWeightInLocalization_pow hasWeightInLocalization_one hasWeightInLocalization_zero hasWeightInLocalization_add hasWeightInLocalization_neg hasWeightInLocalization_prod exists_prod_inv_hasWeightInLocalization right_inv_eq_mul_of_mul_eq eq_of_mul_eq_one_of_eq)

theorem isHomogeneous_zero_of_mul_eq_one {ι σ : Type} [DecidableEq ι] [AddCommGroup ι] {A : Type u} [CommRing A] (H : ι → AddSubgroup A)
    [GradedRing H] {h₀ : MvPolynomial σ A} (hh : HasCoeffsOfWeight H 0 h₀) {y y' : Localization.Away h₀} (hy : HasWeightInLocalization H h₀ 0 y)
    (hyy : y * y' = 1) : HasWeightInLocalization H h₀ 0 y' := by
  have one : (1 : A) ∈ H 0 := SetLike.GradedOne.one_mem
  obtain ⟨m, P, hP, e⟩ := hy
  obtain ⟨k, Q, hq⟩ := IsLocalization.Away.surj h₀ y'
  set hA := algebraMap (MvPolynomial σ A) (Localization.Away h₀) with hAdef
  have key : hA (P * Q) = hA (h₀ ^ (m + k)) := by
    rw [map_mul, ← e, ← hq, map_pow]
    linear_combination (hA h₀ ^ m * hA h₀ ^ k) * hyy
  obtain ⟨⟨c, hc⟩, hc'⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers h₀) key
  obtain ⟨e', rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
  simp only at hc'
  have hA0 : HasCoeffsOfWeight H 0 (h₀ ^ e' * P) := by
    simpa using hasCoeffsOfWeight_mul (mul_mem_grade_add H) (hasCoeffsOfWeight_pow (mul_mem_grade_add H) one hh e') hP
  have hD : h₀ ^ e' * P * Q = h₀ ^ (e' + m + k) := by linear_combination hc'
  have hD0 := congrArg (coeffwiseGradedProj H 0) hD
  rw [coeffwiseGradedProj_mul_left H 0 hA0, coeffwiseGradedProj_eq_self H (hasCoeffsOfWeight_pow (mul_mem_grade_add H) one hh _)] at hD0
  have E1 := congrArg hA hD0
  simp only [map_mul, map_pow] at E1
  refine ⟨k, coeffwiseGradedProj H 0 Q, hasCoeffsOfWeight_coeffwiseGradedProj H 0 Q, ?_⟩
  have hu : IsUnit (hA h₀ ^ (e' + m)) := (IsLocalization.Away.algebraMap_isUnit h₀).pow _
  apply hu.mul_left_cancel
  set Z := hA (coeffwiseGradedProj H 0 Q)
  rw [← hAdef]
  linear_combination (-y') * E1 - (hA h₀ ^ e' * Z * y') * e + (hA h₀ ^ e' * Z * hA h₀ ^ m) * hyy

theorem gradedMonoid_of_gradedRing_quotient_pow {ι : Type} [DecidableEq ι] [AddCommGroup ι] {A : Type u} [CommRing A] (𝒜 : ι → AddSubgroup A) (I : Ideal A)
    (gr : ∀ M : ℕ, GradedRing (quotientGrading 𝒜 (I ^ M))) (cl : ∀ l s, (∀ M : ℕ, ∃ s' ∈ 𝒜 l, s - s' ∈ I ^ M) → s ∈ 𝒜 l) :
    SetLike.GradedMonoid 𝒜 where
  one_mem := cl _ _ fun M => by
    obtain ⟨s, hs, e⟩ : (1 : A ⧸ I ^ M) ∈ quotientGrading 𝒜 (I ^ M) 0 := (gr M).toGradedMonoid.one_mem
    exact ⟨s, hs, Ideal.Quotient.eq.1 (Eq.symm e)⟩
  mul_mem := fun _ _ x y hx hy => cl _ _ fun M => by
    obtain ⟨s, hs, e⟩ := (gr M).toGradedMonoid.mul_mem (show _ ∈ quotientGrading 𝒜 (I ^ M) _ from ⟨x, hx, rfl⟩)
      (show _ ∈ quotientGrading 𝒜 (I ^ M) _ from ⟨y, hy, rfl⟩)
    exact ⟨s, hs, Ideal.Quotient.eq.1 (Eq.symm e)⟩

def gradedRingCast {ι : Type} [DecidableEq ι] [AddCommGroup ι] {A : Type u} [CommRing A] (𝒜 : ι → AddSubgroup A) {I J : Ideal A}
    (h : I = J) (g : GradedRing (quotientGrading 𝒜 I)) : GradedRing (quotientGrading 𝒜 J) := by subst h; exact g

section
variable {p : ℕ} [Fact p.Prime] {n nB lv : ℕ} {S : Type u} [CommRing S] {SB : Type u} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB lv C} {N : ℕ} {S₁ : Type u} [CommRing S₁]
  (G : NaturalPolydiscChart p B N S₁)

noncomputable def reductionMap : G.O' →+* Localization.Away G.h₀ := G.modπ.toRingHom.comp (Ideal.Quotient.mk _)

theorem reductionMap_apply (x : G.O') : reductionMap G x = G.modπ (Ideal.Quotient.mk _ x) := rfl

theorem psiM_toTarget_chartMap_eq_zero (s : S) (hs : s ∈ C.completionIdeal) : reductionMap G (G.φ (Ideal.Quotient.mk _ (G.ι₁ s))) = 0 := by
  rw [reductionMap_apply, G.hmod_s, show (Ideal.Quotient.mk _ s : QuotientPMonomial p C) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hs,
    map_zero, map_zero]

theorem span_le_ker_reductionMap_comp : Ideal.span {(p : S₁), G.ι₁ C.monomial} ≤
    RingHom.ker ((reductionMap G).comp (G.φ.comp (Ideal.Quotient.mk (Ideal.span {G.FFn})))) := by
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  · rw [← map_natCast G.ι₁]; exact psiM_toTarget_chartMap_eq_zero G _ (Ideal.subset_span (Set.mem_insert _ _))
  · exact psiM_toTarget_chartMap_eq_zero G _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

variable {ι : Type} [DecidableEq ι] [AddCommGroup ι] (𝒜 : ι → AddSubgroup S) (𝒜₁ : ι → AddSubgroup S₁)
  [GradedRing (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k}))]
  [GradedRing (quotientGrading 𝒜₁ (Ideal.span {(p : S₁), G.ι₁ C.monomial}))]

theorem reductionMap_map_mk_hasWeight (hι : ∀ i s, s ∈ 𝒜 i → G.ι₁ s ∈ 𝒜₁ i) (hb : ∀ b, G.bv b ∈ 𝒜₁ 0) {i : ι} {z : S₁} (hz : z ∈ 𝒜₁ i) :
    HasWeightInLocalization (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})) G.h₀ i (reductionMap G (G.φ (Ideal.Quotient.mk _ z))) := by
  let I₁ : Ideal S₁ := Ideal.span {(p : S₁), G.ι₁ C.monomial}
  let f : QuotientPMonomial p C →+* S₁ ⧸ I₁ := Ideal.quotientMap I₁ G.ι₁ (Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    · show G.ι₁ (p : S) ∈ I₁
      rw [map_natCast]; exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  let Ψ : S₁ ⧸ I₁ →+* Localization.Away G.h₀ := Ideal.Quotient.lift _ _ (span_le_ker_reductionMap_comp G)
  have hΨ : Ψ.comp (eval₂Hom f fun b => Ideal.Quotient.mk I₁ (G.bv b)) = algebraMap _ _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [RingHom.comp_apply, eval₂Hom_C]; exact G.hmod_s s
    · intro b; rw [RingHom.comp_apply, eval₂Hom_X']; exact G.hmod_b b
  obtain ⟨y, hy⟩ := G.c3 1 z
  rw [pow_one, ← Ideal.Quotient.eq] at hy
  have e : (Ideal.Quotient.mk I₁).comp (eval₂Hom G.ι₁ G.bv) =
      (eval₂Hom f fun b => Ideal.Quotient.mk I₁ (G.bv b)).comp (MvPolynomial.map (Ideal.Quotient.mk _)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, eval₂Hom_C, map_C]; rfl
    · intro b; simp only [RingHom.comp_apply, eval₂Hom_X', map_X]
  have h1 := gradedProj_eval₂Hom (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})) (quotientGrading 𝒜₁ I₁) f
    (by rintro i _ ⟨s, hs, rfl⟩; exact ⟨_, hι i s hs, rfl⟩) (fun b => Ideal.Quotient.mk I₁ (G.bv b))
    (fun b => ⟨_, hb b, rfl⟩) i (MvPolynomial.map (Ideal.Quotient.mk _) y)
  rw [← RingHom.comp_apply, ← e, RingHom.comp_apply, ← hy, GradedRing.proj_apply,
    decompose_of_mem_same _ (show Ideal.Quotient.mk (Ideal.span {(p : S₁), G.ι₁ C.monomial}) z ∈ quotientGrading 𝒜₁ I₁ i from ⟨z, hz, rfl⟩)] at h1
  refine ⟨0, _, hasCoeffsOfWeight_coeffwiseGradedProj _ i (MvPolynomial.map (Ideal.Quotient.mk _) y), ?_⟩
  rw [pow_zero, mul_one, ← hΨ, RingHom.comp_apply, ← h1]; rfl

theorem reductionMap_hasWeight_of_mul_pow_sub_mem (hι : ∀ i s, s ∈ 𝒜 i → G.ι₁ s ∈ 𝒜₁ i) (hb : ∀ b, G.bv b ∈ 𝒜₁ 0) (hg : G.g ∈ 𝒜₁ 0)
    (hh : HasCoeffsOfWeight (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})) 0 G.h₀) {i : ι} {z : S₁} (hz : z ∈ 𝒜₁ i) {m : ℕ}
    {x : G.O'} (hx : x * G.φ (Ideal.Quotient.mk _ G.g) ^ m - G.φ (Ideal.Quotient.mk _ z) ∈
      (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ 1) :
    HasWeightInLocalization (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})) G.h₀ i (reductionMap G x) := by
  have hmul := mul_mem_grade_add (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k}))
  obtain ⟨g', hg'⟩ := (G.loc.unit.map (reductionMap G)).exists_right_inv
  have hg'T := isHomogeneous_zero_of_mul_eq_one _ hh (reductionMap_map_mk_hasWeight G 𝒜 𝒜₁ hι hb hg) hg'
  have hk : (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ≤ RingHom.ker (reductionMap G) := by
    rw [Ideal.map_le_iff_le_comap, adicIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {G.FFn}))]
      exact span_le_ker_reductionMap_comp G (Ideal.subset_span (Set.mem_insert _ _))
    · exact span_le_ker_reductionMap_comp G (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [pow_one] at hx
  have h0 := hk hx
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0
  have : reductionMap G x = reductionMap G (G.φ (Ideal.Quotient.mk _ z)) * g' ^ m := by
    rw [← h0, map_mul, map_pow, mul_assoc, ← mul_pow, hg', one_pow, mul_one]
  rw [this]
  simpa using hasWeightInLocalization_mul hmul hh G.h₀0 (reductionMap_map_mk_hasWeight G 𝒜 𝒜₁ hι hb hz) (hasWeightInLocalization_pow hmul hh G.h₀0 hg'T m)
end

set_option maxHeartbeats 800000 in
theorem isGraded_localTranslation_of_isTauOfNaturalChart {p : ℕ} [Fact p.Prime] {n nB l lv r' : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB lv C} {N : ℕ} (G : NaturalPolydiscChart p B N S₁) (τL : LocalTranslation p C r' nB)
    (hnat : IsTauOfNaturalChart G τL) (hfix : FixesTorsorCoords B τL) (hfixu : FixesUnusedVars τL)
    (𝒜 : (Fin l → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜] (𝒜₁ : (Fin l → ℤ) → AddSubgroup S₁)
    [GradedRing (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k}))]
    [GradedRing (quotientGrading 𝒜₁ (Ideal.span {(p : S₁), G.ι₁ C.monomial}))]
    (hι : ∀ l s, s ∈ 𝒜 l → G.ι₁ s ∈ 𝒜₁ l) (hb : ∀ i, G.bv i ∈ 𝒜₁ 0) (hg : G.g ∈ 𝒜₁ 0)
    (htS : ∀ l s, s ∈ 𝒜 l → ∃ z ∈ 𝒜₁ l, ∃ m : ℕ, G.tS s * G.φ (Ideal.Quotient.mk _ G.g) ^ m -
      G.φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ 1)
    (hu0 : ∀ i ∈ C.xs, ∃ z ∈ 𝒜₁ 0, ∃ m : ℕ, G.u i * G.φ (Ideal.Quotient.mk _ G.g) ^ m -
      G.φ (Ideal.Quotient.mk _ z) ∈ (adicIdeal p G.toNaturalPolydiscAlgebra).map G.φ ^ 1)
    (hh0 : ∀ d, ∃ s ∈ 𝒜 0, G.h₀.coeff d = Ideal.Quotient.mk _ s)
    {W : Type} [AddCommGroup W] (wS : (Fin l → ℤ) →+ W) (wL : Fin n ⊕ Fin r' → W) :
    IsHomogeneousExpansion p C r' 𝒜 wS wL τL := by
  have hhI : HasCoeffsOfWeight (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})) 0 G.h₀ := fun d => by
    obtain ⟨s, hs, e⟩ := hh0 d; rw [e]; exact ⟨s, hs, rfl⟩
  have hmulE : ∀ (w₁ w₂ : W) (x y : TorsorCoordRing p C r'), x ∈ homogeneousSubgroup p C r' 𝒜 wS wL w₁ → y ∈ homogeneousSubgroup p C r' 𝒜 wS wL w₂ →
      x * y ∈ homogeneousSubgroup p C r' 𝒜 wS wL (w₁ + w₂) := fun _ _ _ _ hx hy => mul_mem_homogeneousSubgroup C r' 𝒜 wS wL hx hy
  obtain ⟨hhe, hnat2⟩ := hnat
  have hhE : HasCoeffsOfWeight (homogeneousSubgroup p C r' 𝒜 wS wL) 0 τL.h := by
    intro d; rw [hhe, coeff_map]; obtain ⟨s, hs, e⟩ := hh0 d; rw [e, algebraMap_quotientPMonomial_mk]
    simpa using ofChartRing_mem_homogeneousSubgroup C r' 𝒜 wS wL hs
  have h0 := τL.h0
  have hunit : IsUnit (((algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)).comp
      (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')))) G.h₀) := by
    rw [RingHom.comp_apply, ← hhe]; exact IsLocalization.Away.algebraMap_isUnit _
  set φ : Localization.Away G.h₀ →+* Localization.Away τL.h := IsLocalization.Away.lift G.h₀ hunit with hφ
  have φ_eq : ∀ z, φ (algebraMap _ _ z) =
      algebraMap _ _ (MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) z) := fun z =>
    IsLocalization.Away.lift_eq G.h₀ hunit z
  obtain ⟨hs, hlam⟩ := hnat2 (Localization.Away τL.h) (RingHom.id _) φ (fun z => (φ_eq z).symm)
  simp only [RingHom.id_apply] at hs hlam
  have tr : ∀ {i : Fin l → ℤ} {y : Localization.Away G.h₀}, HasWeightInLocalization (quotientGrading 𝒜 (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k})) G.h₀ i y →
      HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h (wS i) (φ y) := by
    rintro i y ⟨m, P, hP, e⟩
    refine ⟨m, MvPolynomial.map (algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r')) P, fun d => ?_, ?_⟩
    · rw [coeff_map]; obtain ⟨s, hs', hse⟩ := AddSubgroup.mem_map.mp (hP d); rw [← hse]
      show algebraMap _ _ (Ideal.Quotient.mk _ s) ∈ _
      rw [algebraMap_quotientPMonomial_mk]; exact ofChartRing_mem_homogeneousSubgroup C r' 𝒜 wS wL hs'
    · have := congrArg φ e; rw [map_mul, map_pow, φ_eq, φ_eq, ← hhe] at this; exact this
  have toOm_T : ∀ {w : W} {x : TorsorCoordRing p C r'}, x ∈ homogeneousSubgroup p C r' 𝒜 wS wL w → HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h w (structureMap τL x) := by
    intro w x hx
    have e : structureMap τL x = algebraMap _ (Localization.Away τL.h) (MvPolynomial.C x : MvPolynomial (Fin nB) (TorsorCoordRing p C r')) := rfl
    rw [e]
    refine hasWeightInLocalization_algebraMap hmulE hhE h0 fun d => ?_
    rw [coeff_C]; split_ifs
    · exact hx
    · exact zero_mem _
  have tS_T : ∀ {l' : Fin l → ℤ} {s : S}, s ∈ 𝒜 l' → HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h (wS l') (τL.tau (ofChartRing C s)) := by
    intro l' s hs'
    obtain ⟨z, hz, m, hm⟩ := htS l' s hs'
    rw [hs s, ← reductionMap_apply]
    exact tr (reductionMap_hasWeight_of_mul_pow_sub_mem G 𝒜 𝒜₁ hι hb hg hhI hz hm)
  have u_T : ∀ i ∈ C.xs, ∃ u', φ (reductionMap G (G.u i)) * u' = 1 ∧ HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h 0 u' := by
    intro i hi
    obtain ⟨z, hz, m, hm⟩ := hu0 i hi
    have h1 := reductionMap_hasWeight_of_mul_pow_sub_mem G 𝒜 𝒜₁ hι hb hg hhI hz hm
    obtain ⟨u', hu'⟩ := ((G.hu i hi).1.map (reductionMap G)).exists_right_inv
    have h2 := isHomogeneous_zero_of_mul_eq_one _ hhI h1 hu'
    exact ⟨φ u', by rw [← map_mul, hu', map_one], by simpa using tr h2⟩
  have lamT : ∀ v, HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h (wL v) (τL.tau (lambdaVar C r' v)) := by
    rintro (i | e)
    · by_cases hi : i ∈ C.xs
      · obtain ⟨u', hu', hu'T⟩ := u_T i hi
        have h1 := hlam i hi
        rw [← reductionMap_apply] at h1
        have eq : τL.tau (lambdaVar C r' (Sum.inl i)) = structureMap τL (lambdaVar C r' (Sum.inl i)) * u' := by
          rw [← h1, mul_assoc, hu', mul_one]
        rw [eq]; simpa using hasWeightInLocalization_mul hmulE hhE h0 (toOm_T (lambdaVar_mem_homogeneousSubgroup C r' 𝒜 wS wL _)) hu'T
      · rw [hfixu i hi]; exact toOm_T (lambdaVar_mem_homogeneousSubgroup C r' 𝒜 wS wL _)
    · rw [hfix.2.1 e]; exact toOm_T (lambdaVar_mem_homogeneousSubgroup C r' 𝒜 wS wL _)
  have laminvT : ∀ v, (∀ i, v = Sum.inl i → i ∈ C.xs) →
      ∃ y', τL.tau (lambdaVar C r' v) * y' = 1 ∧ HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h (-wL v) y' := by
    intro v hv
    obtain ⟨μ, hμ⟩ := (isUnit_lambdaVar (p := p) C r' v hv).exists_right_inv
    have hμE := mem_homogeneousSubgroup_neg_of_lambdaVar_mul_eq_one C r' 𝒜 wS wL v hv hμ
    refine ⟨τL.tau μ, by rw [← map_mul, hμ, map_one], ?_⟩
    have h1 : structureMap τL (lambdaVar C r' v) * structureMap τL μ = 1 := by rw [← map_mul, hμ, map_one]
    have h2 : τL.tau (lambdaVar C r' v) * τL.tau μ = 1 := by rw [← map_mul, hμ, map_one]
    rcases v with i | e
    · obtain ⟨u', hu', hu'T⟩ := u_T i (hv i rfl)
      have h3 := hlam i (hv i rfl)
      rw [← reductionMap_apply] at h3
      have eq : τL.tau μ = structureMap τL μ * φ (reductionMap G (G.u i)) := by
        exact right_inv_eq_mul_of_mul_eq h1 h2 h3
      have hU : HasWeightInLocalization (homogeneousSubgroup p C r' 𝒜 wS wL) τL.h 0 (φ (reductionMap G (G.u i))) := by
        obtain ⟨z, hz, m, hm⟩ := hu0 i (hv i rfl)
        simpa using tr (reductionMap_hasWeight_of_mul_pow_sub_mem G 𝒜 𝒜₁ hι hb hg hhI hz hm)
      rw [eq]; simpa using hasWeightInLocalization_mul hmulE hhE h0 (toOm_T hμE) hU
    · have hf := hfix.2.1 e
      have eq : τL.tau μ = structureMap τL μ := by
        exact eq_of_mul_eq_one_of_eq h1 h2 hf
      rw [eq]; exact toOm_T hμE
  refine ⟨hhE, fun w x hx => ?_⟩
  induction hx using AddSubgroup.closure_induction with
  | mem x hx' =>
    obtain ⟨l0, s, ap, am, hs', ham, hw, he⟩ := hx'
    have heT := congrArg τL.tau he
    simp only [map_mul, map_prod, map_pow] at heT
    obtain ⟨Y, hY, hYT⟩ := exists_prod_inv_hasWeightInLocalization hmulE hhE h0 Finset.univ (fun v => -(am v • wL v))
      (fun v => τL.tau (lambdaVar C r' v) ^ am v) (fun v _ => by
        by_cases h : am v = 0
        · exact ⟨1, by simp [h], by simpa [h] using hasWeightInLocalization_one hmulE hhE h0⟩
        · have hv : ∀ i, v = Sum.inl i → i ∈ C.xs := by
            rintro i rfl; by_contra hi; exact h (ham i hi)
          obtain ⟨y', hy', hT⟩ := laminvT v hv
          exact ⟨y' ^ am v, by rw [← mul_pow, hy', one_pow], by simpa [smul_neg] using hasWeightInLocalization_pow hmulE hhE h0 hT (am v)⟩)
    have hP := hasWeightInLocalization_prod hmulE hhE h0 Finset.univ (fun v => ap v • wL v) (fun v => τL.tau (lambdaVar C r' v) ^ ap v)
      (fun v _ => hasWeightInLocalization_pow hmulE hhE h0 (lamT v) (ap v))
    have eqx : τL.tau x = τL.tau (ofChartRing C s) * (∏ v, τL.tau (lambdaVar C r' v) ^ ap v) * Y := by
      rw [← heT, mul_assoc, hY, mul_one]
    have hwe : wS l0 + ∑ v, ap v • wL v + ∑ v, -(am v • wL v) = w := by
      rw [← hw, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sub_smul, natCast_zsmul, natCast_zsmul]; abel
    have := hasWeightInLocalization_mul hmulE hhE h0 (hasWeightInLocalization_mul hmulE hhE h0 (tS_T hs') hP) hYT
    rw [hwe, ← eqx] at this
    exact this
  | zero => rw [map_zero]; exact hasWeightInLocalization_zero hmulE hhE h0 w
  | add a b _ _ ha hb => rw [RingHom.map_add]; exact hasWeightInLocalization_add hmulE hhE h0 ha hb
  | neg a _ ha => rw [RingHom.map_neg]; exact hasWeightInLocalization_neg hmulE hhE h0 ha

end LocalTranslationGrading

theorem isGraded_translationOfNaturalChart (k : Type u) [CommRing k] : ExpansionIsHomogeneousOfPosLevel k := by
  intro K K' _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp r' R D _ _ hH0 W _ wS wL
  haveI := LocalTranslationGrading.gradedMonoid_of_gradedRing_quotient_pow D.𝒢.𝒜 D.c.C.completionIdeal D.𝒢.graded D.𝒢.closed
  letI := LocalTranslationGrading.gradedRingCast D.𝒢.𝒜 (J := Ideal.span {(p : D.c.S), ∏ k, D.c.C.coord k ^ D.c.C.α k}) (pow_one D.c.C.completionIdeal) (D.𝒢.graded 1)
  letI := LocalTranslationGrading.gradedRingCast D.𝒢₁.𝒜 (pow_one _) (D.𝒢₁.graded 1)
  exact LocalTranslationGrading.isGraded_localTranslation_of_isTauOfNaturalChart D.G D.τL D.isNat D.expansion_fixes_base D.fixu D.𝒢.𝒜 D.𝒢₁.𝒜 D.hι₁ D.hb0 D.hg0 (fun l s h => D.htS l s h 1)
    (fun i h => D.hu0 i h 1) hH0 wS wL

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
