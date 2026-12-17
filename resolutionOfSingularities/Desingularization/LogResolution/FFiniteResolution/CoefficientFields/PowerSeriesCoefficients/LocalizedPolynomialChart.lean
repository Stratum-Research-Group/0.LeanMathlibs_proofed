import Desingularization.MathlibCompat.RingHom
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.Polynomial
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartExistence
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartOfAdjoinWithInverse
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataOfZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundedHigherDerivation
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.SmallValueLocalization
open Polynomial Ideal IsLocalRing

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

theorem exists_monic_isRegularLocalRing_localization {m : ℕ} (z : Fin m → R) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (hd : ringKrullDim R = m) (P : Ideal R[X]) [P.IsPrime] (hP : P.comap C = maximalIdeal R)
    (hne : ∃ F : R[X], F.Monic ∧ F ∈ P) :
    ∃ π : R[X], π.Monic ∧ π ∈ P ∧ IsRegularLocalRing (Localization.AtPrime P) ∧
      Ideal.span (algebraMap R[X] (Localization.AtPrime P) '' (C '' Set.range z ∪ {π})) =
        maximalIdeal (Localization.AtPrime P) ∧
      ringKrullDim (Localization.AtPrime P) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have hmax : (P.comap C).IsMaximal := hP ▸ maximalIdeal.isMaximal R
  have hle : (maximalIdeal R).map C ≤ P := by rw [← hP]; exact map_comap_le
  have hne' : P ≠ (P.comap C).map C := by
    obtain ⟨F, hF, hFP⟩ := hne
    intro h
    rw [h, hP] at hFP
    have := (Ideal.mem_map_C_iff.1 hFP) F.natDegree
    rw [Polynomial.coeff_natDegree, hF.leadingCoeff] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨π, hπm, hPeq⟩ := exists_monic_span_sup_map_eq R P hmax hne'
  rw [hP] at hPeq
  have hreg := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R P hP
  have hπP : π ∈ P := by rw [hPeq]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hspanP : Ideal.span (C '' Set.range z ∪ {π}) = P := by
    rw [Ideal.span_union, hPeq, ← hz, Ideal.map_span]
  have hspan : Ideal.span (algebraMap R[X] (Localization.AtPrime P) '' (C '' Set.range z ∪ {π})) =
      maximalIdeal (Localization.AtPrime P) := by
    rw [← Ideal.map_span, hspanP, Localization.AtPrime.map_eq_maximalIdeal]
  refine ⟨π, hπm, hπP, hreg, hspan, ?_⟩
  have hdimP : ringKrullDim (Localization.AtPrime P) = (P.height : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← IsLocalization.height_under P.primeCompl,
      IsLocalization.AtPrime.under_maximalIdeal _ P]
  apply le_antisymm
  · rw [← (isRegularLocalRing_iff _).1 hreg, ← hspan]
    have fin : (algebraMap R[X] (Localization.AtPrime P) '' (C '' Set.range z ∪ {π})).Finite :=
      (((Set.finite_range z).image _).union (Set.finite_singleton π)).image _
    refine WithBot.coe_le_coe.2 (Nat.cast_le.2 ?_)
    refine (Submodule.spanFinrank_span_le_ncard_of_finite fin).trans ?_
    refine (Set.ncard_image_le (((Set.finite_range z).image _).union (Set.finite_singleton π))).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_singleton, add_le_add_iff_right]
    refine (Set.ncard_image_le (Set.finite_range z)).trans ?_
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  · rw [hdimP]
    have hlt : (maximalIdeal R).map C < P := lt_of_le_of_ne hle (by rw [← hP]; exact hne'.symm)
    have : ((maximalIdeal R).map C).IsPrime := Ideal.isPrime_map_C_of_isPrime
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hm : (maximalIdeal R).height = (m : ℕ∞) := by
      have := maximalIdeal_height_eq_ringKrullDim (R := R); rw [hd] at this; exact_mod_cast this
    rw [height_map_C, hm] at h1
    exact_mod_cast h1
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.SmallValueLocalization

open Polynomial IsLocalRing

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.SmallValueLocalization

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) {R : Type*} [CommRing R]
  (ι : R →+* Ω) (T : Ω)

theorem valuation_eval₂_le_one (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) (G : R[X]) : w (G.eval₂ ι T) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hle _) (pow_le_one' hT1 _)

def smallValueIdeal (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) : Ideal R[X] where
  carrier := {F | w (F.eval₂ ι T) < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, eval₂_add] at *
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  smul_mem' := fun c F hF => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, eval₂_mul] at *
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_eval₂_le_one w ι T hle hT1 c)) hF

variable {w ι T}

theorem mem_smallValueIdeal {hle : ∀ r, w (ι r) ≤ 1} {hT1 : w T ≤ 1} {F : R[X]} :
    F ∈ smallValueIdeal w ι T hle hT1 ↔ w (F.eval₂ ι T) < 1 := Iff.rfl

theorem valuation_eval₂_eq_one_of_not_mem {hle : ∀ r, w (ι r) ≤ 1} {hT1 : w T ≤ 1} {F : R[X]} (h : F ∉ smallValueIdeal w ι T hle hT1) :
    w (F.eval₂ ι T) = 1 :=
  le_antisymm (valuation_eval₂_le_one w ι T hle hT1 F) (not_lt.1 h)

instance instIsPrimeSmallValueIdeal (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) : (smallValueIdeal w ι T hle hT1).IsPrime where
  ne_top' := by
    intro h
    have : (1 : R[X]) ∈ smallValueIdeal w ι T hle hT1 := h ▸ Submodule.mem_top
    rw [mem_smallValueIdeal, eval₂_one, map_one] at this
    exact lt_irrefl _ this
  mem_or_mem' := by
    intro a b hab
    by_contra hc
    rw [not_or] at hc
    rw [mem_smallValueIdeal, eval₂_mul, map_mul, valuation_eval₂_eq_one_of_not_mem hc.1, valuation_eval₂_eq_one_of_not_mem hc.2, one_mul] at hab
    exact lt_irrefl _ hab

theorem comap_smallValueIdeal [IsLocalRing R] (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1)
    (hmaxR : ∀ r, r ∈ maximalIdeal R ↔ w (ι r) < 1) :
    (smallValueIdeal w ι T hle hT1).comap C = maximalIdeal R := by
  ext r
  rw [Ideal.mem_comap, mem_smallValueIdeal, eval₂_C, hmaxR]

theorem isUnit_eval₂RingHom_of_mem_primeCompl (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) (y : (smallValueIdeal w ι T hle hT1).primeCompl) :
    IsUnit ((eval₂RingHom ι T) (y : R[X])) := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := valuation_eval₂_eq_one_of_not_mem y.2
  rw [coe_eval₂RingHom] at h0
  rw [h0, map_zero] at this
  exact zero_ne_one this

noncomputable def smallValueLocalizationLift (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) :
    Localization.AtPrime (smallValueIdeal w ι T hle hT1) →+* Ω :=
  IsLocalization.lift (M := (smallValueIdeal w ι T hle hT1).primeCompl) (isUnit_eval₂RingHom_of_mem_primeCompl hle hT1)

theorem smallValueLocalizationLift_algebraMap (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) (F : R[X]) :
    smallValueLocalizationLift hle hT1 (algebraMap R[X] _ F) = F.eval₂ ι T := by
  rw [smallValueLocalizationLift, IsLocalization.lift_eq, coe_eval₂RingHom]

theorem smallValueLocalizationLift_injective [IsDomain R] (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1)
    (hφ : Function.Injective (eval₂RingHom ι T)) : Function.Injective (smallValueLocalizationLift hle hT1) := by
  rw [smallValueLocalizationLift, IsLocalization.lift_injective_iff]
  intro x y
  have hinj : Function.Injective (algebraMap R[X] (Localization.AtPrime (smallValueIdeal w ι T hle hT1))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (smallValueIdeal w ι T hle hT1))
  exact ⟨fun h => by rw [hinj h], fun h => by rw [hφ h]⟩

theorem mem_range_smallValueLocalizationLift (hle : ∀ r, w (ι r) ≤ 1) (hT1 : w T ≤ 1) (f : Ω) :
    f ∈ (smallValueLocalizationLift hle hT1).range ↔ ∃ G H : R[X], w (H.eval₂ ι T) = 1 ∧ f = G.eval₂ ι T / H.eval₂ ι T := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨G, H⟩, rfl⟩ := IsLocalization.mk'_surjective (smallValueIdeal w ι T hle hT1).primeCompl z
    have hH := valuation_eval₂_eq_one_of_not_mem H.2
    have hH0 : (H : R[X]).eval₂ ι T ≠ 0 := by intro h; rw [h, map_zero] at hH; exact zero_ne_one hH
    refine ⟨G, H, hH, ?_⟩
    rw [eq_div_iff hH0, smallValueLocalizationLift]
    have := (IsLocalization.lift_mk'_spec (M := (smallValueIdeal w ι T hle hT1).primeCompl)
      (S := Localization.AtPrime (smallValueIdeal w ι T hle hT1)) (g := eval₂RingHom ι T) (isUnit_eval₂RingHom_of_mem_primeCompl hle hT1) G _ H).1 rfl
    rw [coe_eval₂RingHom] at this
    rw [this, mul_comm]
  · rintro ⟨G, H, hH, rfl⟩
    have hHn : H ∈ (smallValueIdeal w ι T hle hT1).primeCompl := by
      intro h; have h' : w (H.eval₂ ι T) < 1 := h; rw [hH] at h'; exact lt_irrefl _ h'
    refine ⟨IsLocalization.mk' _ G (⟨H, hHn⟩ : (smallValueIdeal w ι T hle hT1).primeCompl), ?_⟩
    have hH0 : H.eval₂ ι T ≠ 0 := by intro h; rw [h, map_zero] at hH; exact zero_ne_one hH
    rw [eq_div_iff hH0, smallValueLocalizationLift]
    have := (IsLocalization.lift_mk'_spec (M := (smallValueIdeal w ι T hle hT1).primeCompl)
      (S := Localization.AtPrime (smallValueIdeal w ι T hle hT1)) (g := eval₂RingHom ι T) (isUnit_eval₂RingHom_of_mem_primeCompl hle hT1) G _
      ⟨H, hHn⟩).1 rfl
    rw [coe_eval₂RingHom] at this
    rw [this, mul_comm]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.SmallValueLocalization

open scoped NNReal IntermediateField
open Polynomial IsLocalRing Desingularization.LogResolution.LocalMonomialization

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def LocalizedPolynomialChart : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (Sp : CoordinateChart p w κ l) (U c b : Ω), ThickLocalUniformization.IsFFinite κ p → Transcendental l U →
    c ∈ Sp.ambientSubring → b ∈ Sp.ambientSubring → b ≠ 0 → w (U - c) ≤ w b →
    (∃ (n : ℕ) (a : Fin n → Ω), (∀ i, a i ∈ Sp.ambientSubring) ∧ w (((U - c) / b) ^ n + ∑ i, a i * ((U - c) / b) ^ (i : ℕ)) < 1) →
    ∀ (hr : Desingularization.rationalRank (Desingularization.restrict w (l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω)) = Desingularization.rationalRank (Desingularization.restrict w l)),
    Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω)) = Desingularization.residueTrdeg κ (Desingularization.restrict w l) →
    ∃ C : CoordinateChart p w κ (l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω),
      (Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring ∧ (U - c) / b ∈ C.ambientSubring ∧
      (∀ i, C.boundary p w i = Sp.boundary p w (Fin.cast hr i)) ∧
      (∀ e ∈ C.ambientSubring, w e = 1 → e⁻¹ ∈ C.ambientSubring) ∧
      (∀ f ∈ C.ambientSubring, ∃ a ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}), ∃ e ∈ C.ambientSubring, w e = 1 ∧ ∃ N : ℕ,
        e * b ^ N ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) ∧ f = a / (e * b ^ N))

variable {p}

set_option maxHeartbeats 1000000 in
theorem localizedPolynomialChart : LocalizedPolynomialChart.{u} p := by
  intro Ω _ _ w κ l Sp U c b hF hU hc hb hb0 hcb hAlg hr hd
  classical
  set L : IntermediateField κ Ω := l ⊔ IntermediateField.adjoin κ {U} with hL
  set T : Ω := (U - c) / b with hT
  obtain ⟨hregS, hEssS, hfrS, hleS, hmaxS, hspanS, hdimS⟩ := Sp.regm
  have := hregS
  let ι : Sp.S →+* Ω := (l.val : l →ₐ[κ] Ω).toRingHom.comp (Sp.S.val : Sp.S →ₐ[κ] l).toRingHom
  have hι : ∀ r : Sp.S, ι r = ((r : l) : Ω) := fun _ => rfl
  have hle : ∀ r, w (ι r) ≤ 1 := hleS
  have hmaxR : ∀ r, r ∈ maximalIdeal Sp.S ↔ w (ι r) < 1 := hmaxS
  have hring : ∀ f : Ω, f ∈ Sp.ambientSubring ↔ ∃ r : Sp.S, ι r = f := fun f =>
    ⟨fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩, fun ⟨r, e⟩ => ⟨r, r.2, e⟩⟩
  obtain ⟨rb, hrb⟩ := (hring b).1 hb
  obtain ⟨rc, hrc⟩ := (hring c).1 hc
  have hwb : w b ≠ 0 := (map_ne_zero w).2 hb0
  have hT1 : w T ≤ 1 := by
    rw [hT, map_div₀]; exact div_le_one_of_le₀ hcb zero_le
  have hUT : U = b * T + c := by rw [hT, mul_div_cancel₀ _ hb0, sub_add_cancel]
  have hTtr : Transcendental l T := by
    intro hTa
    apply hU
    have e1 : U = algebraMap l Ω (rb : l) * T + algebraMap l Ω (rc : l) := by
      rw [hUT, ← hrb, ← hrc]; rfl
    rw [e1]
    exact ((isAlgebraic_algebraMap _).mul hTa).add (isAlgebraic_algebraMap _)
  have hφ : Function.Injective (eval₂RingHom ι T) := by
    rw [RingHom.injective_iff_map_eq_zero (eval₂RingHom ι T)]
    intro F hF0
    by_contra hne
    apply hTtr
    refine ⟨F.map (Sp.S.val : Sp.S →ₐ[κ] l).toRingHom, ?_, ?_⟩
    · rw [Ne, Polynomial.map_eq_zero_iff Subtype.val_injective]; exact hne
    · rw [aeval_def, eval₂_map]; exact hF0
  set P := SmallValueLocalization.smallValueIdeal w ι T hle hT1 with hPdef
  have hP : P.comap C = maximalIdeal Sp.S := SmallValueLocalization.comap_smallValueIdeal hle hT1 hmaxR
  have hne : ∃ F : Sp.S[X], F.Monic ∧ F ∈ P := by
    obtain ⟨n, a, ha, hlt⟩ := hAlg
    choose ra hra using fun i => (hring (a i)).1 (ha i)
    refine ⟨X ^ n + ∑ i : Fin n, C (ra i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    show w (eval₂ ι T _) < 1
    simpa [eval₂_finsetSum, hra] using hlt
  obtain ⟨π, hπm, hπP, hregL, hspanL, hdimL⟩ :=
    SmallValueLocalization.exists_monic_isRegularLocalRing_localization (Fin.append Sp.x Sp.y) hspanS hdimS P hP hne
  set ψ := SmallValueLocalization.smallValueLocalizationLift hle hT1 with hψ
  have hψinj : Function.Injective ψ := SmallValueLocalization.smallValueLocalizationLift_injective hle hT1 hφ
  have hψalg : ∀ F : Sp.S[X], ψ (algebraMap Sp.S[X] _ F) = F.eval₂ ι T :=
    SmallValueLocalization.smallValueLocalizationLift_algebraMap hle hT1
  have hrange : ∀ f, f ∈ ψ.range ↔ ∃ G H : Sp.S[X], w (H.eval₂ ι T) = 1 ∧ f = G.eval₂ ι T / H.eval₂ ι T :=
    SmallValueLocalization.mem_range_smallValueLocalizationLift hle hT1
  obtain ⟨s0, hs0⟩ := Sp.fg
  set Gz : Finset Ω := s0.image (fun g : l => (g : Ω)) ∪ {T} with hGz
  set BT : Subalgebra κ Ω := Algebra.adjoin κ (Gz : Set Ω) with hBT
  have hBS : ∀ g ∈ Sp.B, g ∈ Sp.S := fun g hg =>
    (Sp.loc g).2 ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  have hBBT : ∀ g ∈ Sp.B, (g : Ω) ∈ BT := by
    intro g hg
    have h1 : (g : Ω) ∈ Sp.B.map l.val := ⟨g, hg, rfl⟩
    rw [← hs0, AlgHom.map_adjoin] at h1
    refine Algebra.adjoin_mono ?_ h1
    rintro _ ⟨x, hx, rfl⟩
    rw [hGz, Finset.coe_union, Finset.coe_image]
    exact Or.inl ⟨x, hx, rfl⟩
  have hTBT : T ∈ BT := Algebra.subset_adjoin (by rw [hGz]; simp)
  have hιctr : ∀ r : Sp.S, ι r ∈ centerSubalgebra w BT := by
    intro r
    obtain ⟨g, hg, h, hh, h1, e⟩ := (Sp.loc r).1 r.2
    exact ⟨g, hBBT g hg, h, hBBT h hh, h1, by rw [hι, e, IntermediateField.coe_div]⟩
  have hTctr : T ∈ centerSubalgebra w BT := le_centerSubalgebra (w := w) BT hTBT
  have hφctr : ∀ G : Sp.S[X], G.eval₂ ι T ∈ centerSubalgebra w BT := by
    intro G
    rw [eval₂_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hιctr _) (Subalgebra.pow_mem _ hTctr _)
  let SR : Subalgebra κ Ω :=
    { carrier := {f | ∃ G : Sp.S[X], G.eval₂ ι T = f}
      mul_mem' := by rintro _ _ ⟨G, rfl⟩ ⟨H, rfl⟩; exact ⟨G * H, eval₂_mul _ _⟩
      add_mem' := by rintro _ _ ⟨G, rfl⟩ ⟨H, rfl⟩; exact ⟨G + H, eval₂_add _ _⟩
      algebraMap_mem' := fun a => ⟨C (algebraMap κ Sp.S a), by rw [eval₂_C]; rfl⟩ }
  have hBTSR : BT ≤ SR := by
    rw [hBT, Algebra.adjoin_le_iff]
    intro f hf
    rw [hGz, Finset.coe_union, Finset.coe_image] at hf
    rcases hf with ⟨g, hg, rfl⟩ | hf
    · exact ⟨C ⟨g, hBS g (by rw [← hs0]; exact Algebra.subset_adjoin hg)⟩, by rw [eval₂_C]; rfl⟩
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hf
      exact ⟨X, by rw [hf, eval₂_X]⟩
  have hBT1 : ∀ g ∈ BT, w g ≤ 1 := by
    intro g hg
    obtain ⟨G, rfl⟩ := hBTSR hg
    exact SmallValueLocalization.valuation_eval₂_le_one w ι T hle hT1 G
  have hset : ∀ f, f ∈ ψ.range ↔ f ∈ centerSubalgebra w BT := by
    intro f
    constructor
    · intro hf
      obtain ⟨G, H, hH, rfl⟩ := (hrange f).1 hf
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (hφctr G) (inv_mem_centerSubalgebra (hφctr H) hH)
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      obtain ⟨G, rfl⟩ := hBTSR hg
      obtain ⟨H, rfl⟩ := hBTSR hh
      exact (hrange _).2 ⟨G, H, h1, rfl⟩
  have hlL : ∀ f ∈ l, f ∈ L := fun f hf => (le_sup_left : l ≤ L) hf
  have hUL : U ∈ L := (le_sup_right : IntermediateField.adjoin κ {U} ≤ L)
    (IntermediateField.mem_adjoin_simple_self κ U)
  have hbL : b ∈ L := by rw [← hrb]; exact hlL _ (rb : l).2
  have hcL : c ∈ L := by rw [← hrc]; exact hlL _ (rc : l).2
  have hTL : T ∈ L := L.div_mem (L.sub_mem hUL hcL) hbL
  have hBTL : BT ≤ L.toSubalgebra := by
    rw [hBT, Algebra.adjoin_le_iff]
    intro f hf
    rw [hGz, Finset.coe_union, Finset.coe_image] at hf
    rcases hf with ⟨g, -, rfl⟩ | hf
    · exact hlL _ g.2
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hf; rw [hf]; exact hTL
  have hctrL : ∀ f ∈ centerSubalgebra w BT, f ∈ L := fun f hf => centerSubalgebra_le_toSubalgebra (w := w) hBTL hf
  set S2 : Subalgebra κ L := (centerSubalgebra w BT).comap L.val with hS2
  let e1 : S2 ≃+* ψ.range :=
    { toFun := fun s => ⟨((s : L) : Ω), (hset _).2 s.2⟩
      invFun := fun f => ⟨⟨f, hctrL _ ((hset _).1 f.2)⟩, (hset _).1 f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e0 : Localization.AtPrime P ≃+* ψ.range :=
    RingEquiv.ofBijective ψ.rangeRestrict ⟨fun a b h => hψinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let e : S2 ≃+* Localization.AtPrime P := e1.trans e0.symm
  have hesymm : ∀ z, ((e.symm z : L) : Ω) = ψ z := fun z => by
    show (((e0 z : ψ.range)) : Ω) = ψ z
    rfl
  haveI hregL' := hregL
  have hreg2 : IsRegularLocalRing S2 := IsRegularLocalRing.of_ringEquiv e.symm
  haveI : IsLocalRing S2 := inferInstance
  let mkφ : Sp.S[X] → S2 := fun G => ⟨⟨G.eval₂ ι T, hctrL _ (hφctr G)⟩, hφctr G⟩
  have hemk : ∀ G, e (mkφ G) = algebraMap Sp.S[X] (Localization.AtPrime P) G := by
    intro G
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext; apply Subtype.ext
    show G.eval₂ ι T = ((e.symm _ : L) : Ω)
    rw [hesymm, hψalg]
  let g0 : Fin (Desingularization.rationalRank (Desingularization.restrict w L) + (Sp.c + 1)) → Sp.S[X] :=
    Fin.append (fun i => C (Sp.x (Fin.cast hr i))) (Fin.snoc (fun j => C (Sp.y j)) π)
  let x2 : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → S2 := fun i => mkφ (C (Sp.x (Fin.cast hr i)))
  let y2 : Fin (Sp.c + 1) → S2 := Fin.snoc (fun j => mkφ (C (Sp.y j))) (mkφ π)
  have happ : Fin.append x2 y2 = mkφ ∘ g0 := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simp only [Function.comp, g0, Fin.append_left, x2]
    · simp only [Function.comp, g0, Fin.append_right, y2]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
  have hg0 : Set.range g0 = C '' Set.range (Fin.append Sp.x Sp.y) ∪ {π} := by
    ext F; constructor
    · rintro ⟨t, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · left
        simp only [g0, Fin.append_left]
        exact ⟨Sp.x (Fin.cast hr i), ⟨Fin.castAdd _ (Fin.cast hr i), Fin.append_left _ _ _⟩, rfl⟩
      · simp only [g0, Fin.append_right]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · right; simp only [Fin.snoc_last, Set.mem_singleton_iff]
        · left; simp only [Fin.snoc_castSucc]
          exact ⟨Sp.y k, ⟨Fin.natAdd _ k, Fin.append_right _ _ _⟩, rfl⟩
    · rintro (⟨_, ⟨t, rfl⟩, rfl⟩ | hF)
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · refine ⟨Fin.castAdd _ (Fin.cast hr.symm i), ?_⟩
          simp only [g0, Fin.append_left, Fin.cast_cast, Fin.cast_eq_self]
        · refine ⟨Fin.natAdd _ (Fin.castSucc j), ?_⟩
          simp only [g0, Fin.append_right, Fin.snoc_castSucc]
      · rw [Set.mem_singleton_iff] at hF
        subst hF
        exact ⟨Fin.natAdd _ (Fin.last _), by simp only [g0, Fin.append_right, Fin.snoc_last]⟩
  have h1 : Ideal.map (e : S2 →+* Localization.AtPrime P) (Ideal.span (Set.range (Fin.append x2 y2))) =
      maximalIdeal _ := by
    rw [Ideal.map_span, happ, Set.range_comp, Set.image_image]
    have : (fun G => (e : S2 →+* Localization.AtPrime P) (mkφ G)) = algebraMap Sp.S[X] _ := funext hemk
    rw [this, hg0, hspanL]
  have h2 : Ideal.map (e : S2 →+* Localization.AtPrime P) (maximalIdeal S2) = maximalIdeal _ :=
    map_maximalIdeal_of_surjective _ e.surjective
  have hspan2 : Ideal.span (Set.range (Fin.append x2 y2)) = maximalIdeal S2 := by
    rw [← Ideal.comap_map_of_bijective (e : S2 →+* Localization.AtPrime P) e.bijective
      (I := Ideal.span _), h1, ← h2]
    exact Ideal.comap_map_of_bijective _ e.bijective
  have hdim2 : ringKrullDim S2 = ((Desingularization.rationalRank (Desingularization.restrict w L) + (Sp.c + 1) : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e, hdimL, hr, Nat.add_assoc]
  have hle2 : ∀ f : S2, Desingularization.restrict w L (f : L) ≤ 1 := fun f => centerSubalgebra_le_one hBT1 _ f.2
  have hmax2 : ∀ f : S2, f ∈ maximalIdeal S2 ↔ Desingularization.restrict w L (f : L) < 1 := by
    intro f
    show _ ↔ w ((f : L) : Ω) < 1
    rw [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      by_contra hlt
      have h1 : w ((f : L) : Ω) = 1 := le_antisymm (hle2 f) (not_lt.1 hlt)
      have hf0 : ((f : L) : Ω) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
      apply hnu
      refine isUnit_iff_exists_inv.2 ⟨⟨⟨((f : L) : Ω)⁻¹, L.inv_mem (f : L).2⟩, inv_mem_centerSubalgebra f.2 h1⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact mul_inv_cancel₀ hf0
    · intro hlt hu
      obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hu
      have hfg : ((f : L) : Ω) * ((g : L) : Ω) = 1 := congrArg (fun t : S2 => ((t : L) : Ω)) hg
      have h3 := congrArg w hfg
      rw [map_mul, map_one] at h3
      exact absurd h3 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (hle2 g)) hlt))
  let e2 : S2 ≃ₐ[κ] centerSubalgebra w BT :=
    { toFun := fun s => ⟨((s : L) : Ω), s.2⟩
      invFun := fun f => ⟨⟨f, hctrL _ f.2⟩, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hBTfg : BT.FG := ⟨Gz, hBT.symm⟩
  have hEss : Algebra.EssFiniteType κ S2 :=
    (Algebra.EssFiniteType.iff_of_algEquiv e2).2 (Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.essFiniteType_centerSubalgebra hBTfg)
  have hLle : L ≤ IntermediateField.adjoin κ ((centerSubalgebra w BT : Subalgebra κ Ω) : Set Ω) := by
    refine sup_le (fun f hf => ?_) ?_
    · obtain ⟨a, s, -, hfa⟩ := IsFractionRing.div_surjective (A := Sp.S) (⟨f, hf⟩ : l)
      have : f = ι a / ι s := by
        have := congrArg Subtype.val hfa
        rw [IntermediateField.coe_div] at this
        exact this.symm
      rw [this]
      exact div_mem (IntermediateField.subset_adjoin _ _ (hιctr a)) (IntermediateField.subset_adjoin _ _ (hιctr s))
    · rw [IntermediateField.adjoin_simple_le_iff, hUT, ← hrb, ← hrc]
      exact add_mem (mul_mem (IntermediateField.subset_adjoin _ _ (hιctr rb))
        (IntermediateField.subset_adjoin _ _ hTctr)) (IntermediateField.subset_adjoin _ _ (hιctr rc))
  have hfr : IsFractionRing S2 L := Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.isFractionRing_of_forall_eq_div fun f => by
    have hf : (f : Ω) ∈ (IntermediateField.adjoin κ ((centerSubalgebra w BT : Subalgebra κ Ω) : Set Ω)).toSubfield := hLle f.2
    rw [IntermediateField.adjoin_toSubfield] at hf
    have hcl : Subfield.closure (Set.range (algebraMap κ Ω) ∪ ((centerSubalgebra w BT : Subalgebra κ Ω) : Set Ω)) ≤
        Subfield.closure ((centerSubalgebra w BT : Subalgebra κ Ω) : Set Ω) := by
      apply Subfield.closure_mono
      rintro g (⟨a, rfl⟩ | hg)
      · exact (centerSubalgebra w BT).algebraMap_mem a
      · exact hg
    obtain ⟨a, ha, b', hb', hab⟩ := Subfield.mem_closure_iff.1 (hcl hf)
    have hcR : Subring.closure ((centerSubalgebra w BT : Subalgebra κ Ω) : Set Ω) = (centerSubalgebra w BT).toSubring :=
      Subring.closure_eq (centerSubalgebra w BT).toSubring
    rw [hcR] at ha hb'
    by_cases hb0' : b' = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [← hab, hb0']; simp
    · refine ⟨⟨a, hctrL a ha⟩, ha, ⟨b', hctrL b' hb'⟩, hb', fun h => hb0' (congrArg Subtype.val h), ?_⟩
      apply Subtype.ext
      rw [IntermediateField.coe_div]; exact hab.symm
  have hx2 : ∀ i, (((x2 i : S2) : L) : Ω) = ((Sp.x (Fin.cast hr i) : l) : Ω) := fun i => by
    show (C _).eval₂ ι T = _
    rw [eval₂_C]; rfl
  have hreg2' : Desingularization.IsRegularLocalModel (Desingularization.restrict w L) S2 (Fin.append x2 y2) :=
    ⟨hreg2, hEss, hfr, hle2, hmax2, hspan2, hdim2⟩
  have hVI := (multiplicativelyIndependentValues_restrict_iff _).1 Sp.chart.2.1
  have hVI' : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) (fun i => ((x2 i : S2) : L)) := by
    refine (multiplicativelyIndependentValues_restrict_iff _).2 ⟨fun i => ?_, fun a ha => ?_⟩
    · show (((x2 i : S2) : L) : Ω) ≠ 0
      rw [hx2]; exact hVI.1 _
    · simp only [hx2] at ha
      have h3 := hVI.2 (a ∘ (finCongr hr).symm) (by
        rw [← ha]
        exact (Fintype.prod_equiv (finCongr hr) _ _ (fun i => by simp)).symm)
      funext i
      have := congrFun h3 (finCongr hr i)
      simpa using this
  obtain ⟨W0, hW0⟩ := Sp.chart.2.2
  let Wc : Fin (Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → S2 := fun k => mkφ (C (W0 (Fin.cast hd k)))
  have hWI : Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) (fun k => ((Wc k : S2) : L)) := by
    refine (algebraicIndependentResidues_restrict_iff _).2 fun Q hQ => ?_
    have hQ' : MvPolynomial.rename (finCongr hd) Q ≠ 0 := by
      rw [← map_zero (MvPolynomial.rename (finCongr hd))]
      exact (MvPolynomial.rename_injective _ (finCongr hd).injective).ne hQ
    have h0 := (algebraicIndependentResidues_restrict_iff _).1 hW0 _ hQ'
    rw [MvPolynomial.aeval_rename] at h0
    convert h0 using 3
    congr 1
    funext k
    show (C _).eval₂ ι T = _
    rw [eval₂_C]; rfl
  have hchart : Desingularization.IsValuationChart (Desingularization.restrict w L) S2 x2 := ⟨⟨Sp.c + 1, y2, hreg2'⟩, hVI', Wc, hWI⟩
  set B2 : Subalgebra κ L := BT.comap L.val with hB2
  have hB2fg : B2.FG := by
    refine ⟨Gz.subtype (· ∈ L), ?_⟩
    apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
    rw [AlgHom.map_adjoin]
    have h1 : (L.val '' ((Gz.subtype (· ∈ L) : Finset L) : Set L)) = (Gz : Set Ω) := by
      ext f; constructor
      · rintro ⟨g, hg, rfl⟩; exact (Finset.mem_subtype.1 hg)
      · intro hf
        exact ⟨⟨f, hBTL (by rw [hBT]; exact Algebra.subset_adjoin hf)⟩, Finset.mem_subtype.2 hf, rfl⟩
    rw [h1, ← hBT]
    ext f; constructor
    · intro hf; exact ⟨⟨f, hBTL hf⟩, hf, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  have hloc : ∀ f : L, f ∈ S2 ↔ ∃ g ∈ B2, ∃ h ∈ B2, Desingularization.restrict w L h = 1 ∧ f = g / h := by
    intro f
    constructor
    · rintro ⟨g, hg, h, hh, h1, hf⟩
      refine ⟨⟨g, hBTL hg⟩, hg, ⟨h, hBTL hh⟩, hh, h1, Subtype.ext ?_⟩
      rw [IntermediateField.coe_div]; exact hf
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, h1, by show ((g / h : L) : Ω) = (g : Ω) / h; rw [IntermediateField.coe_div]⟩
  obtain ⟨s', Wr, hWr⟩ := ResidueCoordPBasis.exists_isPBasis_residue p (k := κ) (R := S2) hF
  let vR : S2 → ℝ≥0 := fun f => Desingularization.restrict w L (f : L)
  have hcoe : ∀ (a : (Fin s' → Fin p) → S2),
      ((∑ I, (∏ k, Wr k ^ (I k : ℕ)) * a I ^ p : S2) : L) =
        ∑ I, (∏ k, ((Wr k : S2) : L) ^ (I k : ℕ)) * ((a I : S2) : L) ^ p := by
    intro a; push_cast; rfl
  let C2 : CoordinateChart p w κ L :=
    { B := B2, S := S2, x := x2, c := Sp.c + 1, y := y2, s := s', W := Wr
      fg := hB2fg
      loc := hloc
      chart := hchart
      regm := hreg2'
      resInd := fun a ha => by
        rw [← hcoe]; exact ResidueCoordPBasis.apply_sum_prod_mul_pow_eq_one_of_isPBasis p vR hle2 hmax2 Wr hWr a ha
      resSpan := fun f => by
        obtain ⟨a, ha⟩ := ResidueCoordPBasis.exists_apply_sub_sum_prod_mul_pow_lt_one p vR hmax2 Wr hWr f
        exact ⟨a, by rw [← hcoe]; exact ha⟩ }
  have hCring : ∀ f, f ∈ C2.ambientSubring ↔ f ∈ centerSubalgebra w BT := fun f =>
    ⟨by rintro ⟨g, hg, rfl⟩; exact hg, fun hf => ⟨⟨f, hctrL _ hf⟩, hf, rfl⟩⟩
  have hcl : ∀ (N : ℕ) (F : Sp.S[X]), F.natDegree ≤ N →
      b ^ N * F.eval₂ ι T ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) := by
    intro N F hFN
    rw [eval₂_eq_sum_range' ι (Nat.lt_succ_of_le hFN), Finset.mul_sum]
    refine sum_mem fun i hi => ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e3 : b ^ N * (ι (F.coeff i) * T ^ i) = ι (F.coeff i) * (U - c) ^ i * b ^ (N - i) := by
      have : b ^ N = b ^ (N - i) * b ^ i := by rw [← pow_add, Nat.sub_add_cancel hiN]
      rw [this, hT, div_pow]
      field_simp
    rw [e3]
    have hm : ∀ x, x ∈ (Sp.ambientSubring : Set Ω) ∪ {U} → x ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) :=
      fun x hx => Subring.subset_closure hx
    have hcoef : ι (F.coeff i) ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) :=
      hm _ (Or.inl ((hring _).2 ⟨_, rfl⟩))
    have hUc : U - c ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) :=
      sub_mem (hm _ (Or.inr (Set.mem_singleton U))) (hm _ (Or.inl hc))
    have hbc : b ∈ Subring.closure ((Sp.ambientSubring : Set Ω) ∪ {U}) := hm _ (Or.inl hb)
    exact mul_mem (mul_mem hcoef (pow_mem hUc _)) (pow_mem hbc _)
  refine ⟨C2, ?_, (hCring _).2 hTctr, fun i => hx2 i, ?_, ?_⟩
  · intro f hf
    rw [SetLike.mem_coe, hCring]
    obtain ⟨r, rfl⟩ := (hring f).1 hf
    exact hιctr r
  · intro f hf h1
    rw [hCring] at hf ⊢
    exact inv_mem_centerSubalgebra hf h1
  · intro f hf
    rw [hCring, ← hset] at hf
    obtain ⟨G, H, hH, rfl⟩ := (hrange _).1 hf
    refine ⟨b ^ (max G.natDegree H.natDegree) * G.eval₂ ι T, hcl _ G (le_max_left _ _), H.eval₂ ι T,
      (hCring _).2 (hφctr H), hH, max G.natDegree H.natDegree, ?_, ?_⟩
    · rw [mul_comm]; exact hcl _ H (le_max_right _ _)
    · rw [mul_comm (H.eval₂ ι T), mul_div_mul_left _ _ (pow_ne_zero _ hb0)]

theorem exists_monic_valuation_lt_one_of_residueTrdeg_eq {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω)
    (l L : IntermediateField κ Ω) (Sp : CoordinateChart p w κ l) (hlL : l ≤ L)
    (hB : BddAbove {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W})
    (hd : Desingularization.residueTrdeg κ (Desingularization.restrict w L) = Desingularization.residueTrdeg κ (Desingularization.restrict w l)) (T : Ω) (hTL : T ∈ L) (hT1 : w T ≤ 1) :
    ∃ (n : ℕ) (a : Fin n → Ω), (∀ i, a i ∈ Sp.ambientSubring) ∧ w (T ^ n + ∑ i, a i * T ^ (i : ℕ)) < 1 := by
  classical
  by_contra hno
  push_neg at hno
  set d := Desingularization.residueTrdeg κ (Desingularization.restrict w l) with hdd
  obtain ⟨W0, hW0⟩ := Sp.chart.2.2
  obtain ⟨hregS, -, -, hleS, hmaxS, -, -⟩ := Sp.regm
  have := hregS
  let WΩ : Fin d → Ω := fun i => ((W0 i : l) : Ω)
  have hWI : Desingularization.AlgebraicIndependentResidues κ w WΩ := (algebraicIndependentResidues_restrict_iff _).1 hW0
  let ι : Sp.S →ₐ[κ] Ω := l.val.comp Sp.S.val
  have hmem : ∀ P : MvPolynomial (Fin d) κ, MvPolynomial.aeval WΩ P ∈ Sp.ambientSubring := fun P => by
    have : MvPolynomial.aeval WΩ P = ι (MvPolynomial.aeval W0 P) :=
      (DFunLike.congr_fun (MvPolynomial.comp_aeval W0 ι) P).symm
    rw [this]; exact ⟨_, (MvPolynomial.aeval W0 P).2, rfl⟩
  have hle : ∀ u ∈ Sp.ambientSubring, w u ≤ 1 := by
    rintro u ⟨g, hg, rfl⟩; exact hleS ⟨g, hg⟩
  have hinv : ∀ u ∈ Sp.ambientSubring, w u = 1 → u⁻¹ ∈ Sp.ambientSubring := by
    rintro u ⟨g, hg, rfl⟩ hu
    have hnm : (⟨g, hg⟩ : Sp.S) ∉ maximalIdeal Sp.S := fun h => absurd hu (ne_of_lt ((hmaxS _).1 h))
    have hunit : IsUnit (⟨g, hg⟩ : Sp.S) := by
      by_contra hnu
      exact hnm ((mem_maximalIdeal _).2 hnu)
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hunit
    refine ⟨(v : l), v.2, ?_⟩
    have h1 : ((g : l) : Ω) * (((v : Sp.S) : l) : Ω) = 1 := congrArg (fun t : Sp.S => ((t : l) : Ω)) hv
    exact (eq_inv_of_mul_eq_one_right h1)
  let Wc : Fin (d + 1) → Ω := Fin.cons T WΩ
  have key : ∀ Q : MvPolynomial (Fin (d + 1)) κ, MvPolynomial.aeval Wc Q =
      (MvPolynomial.finSuccEquiv κ d Q).eval₂ (MvPolynomial.aeval WΩ : MvPolynomial (Fin d) κ →ₐ[κ] Ω).toRingHom T := by
    intro Q
    have : (MvPolynomial.aeval Wc : MvPolynomial (Fin (d + 1)) κ →ₐ[κ] Ω).toRingHom =
        (Polynomial.eval₂RingHom (MvPolynomial.aeval WΩ : MvPolynomial (Fin d) κ →ₐ[κ] Ω).toRingHom T).comp
          (MvPolynomial.finSuccEquiv κ d).toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [MvPolynomial.finSuccEquiv_apply]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Wc, MvPolynomial.finSuccEquiv_X_zero]
        · simp [Wc, WΩ, MvPolynomial.finSuccEquiv_X_succ]
    exact DFunLike.congr_fun this Q
  have hres : Desingularization.AlgebraicIndependentResidues κ w Wc := by
    intro Q hQ
    set Qp := MvPolynomial.finSuccEquiv κ d Q with hQpd
    have hQp : Qp ≠ 0 := by
      rw [hQpd, Ne, ← map_zero (MvPolynomial.finSuccEquiv κ d)]
      exact fun h => hQ ((MvPolynomial.finSuccEquiv κ d).injective h)
    set m := Qp.natDegree
    have hlead : Qp.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQp
    set u := MvPolynomial.aeval WΩ (Qp.coeff m) with hud
    have hu : w u = 1 := hWI _ hlead
    have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
    let a : Fin m → Ω := fun i => MvPolynomial.aeval WΩ (Qp.coeff i) * u⁻¹
    have ha : ∀ i, a i ∈ Sp.ambientSubring := fun i => mul_mem (hmem _) (hinv _ (hmem _) hu)
    have hexp : MvPolynomial.aeval Wc Q = u * (T ^ m + ∑ i : Fin m, a i * T ^ (i : ℕ)) := by
      rw [key, eval₂_eq_sum_range, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range (fun i => (MvPolynomial.aeval WΩ).toRingHom (Qp.coeff i) * T ^ i) m,
        mul_add, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        field_simp
        try ring
    have h1 := hno m a ha
    have h2 : w (T ^ m + ∑ i : Fin m, a i * T ^ (i : ℕ)) ≤ 1 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (by rw [map_pow]; exact pow_le_one' hT1 _) ?_)
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul, map_pow]; exact mul_le_one' (hle _ (ha i)) (pow_le_one' hT1 _)
    rw [hexp, map_mul, hu, one_mul]
    exact le_antisymm h2 h1
  have hWcL : ∀ i, Wc i ∈ L := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Wc] using hTL
    · simpa [Wc, WΩ] using hlL (W0 j : l).2
  have hmemS : d + 1 ∈ {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W} :=
    ⟨fun i => ⟨Wc i, hWcL i⟩, (algebraicIndependentResidues_restrict_iff _).2 hres⟩
  have h3 := le_csSup hB hmemS
  change d + 1 ≤ Desingularization.residueTrdeg κ (Desingularization.restrict w L) at h3
  rw [hd] at h3
  omega

theorem thickUniformizationState_exists_monic_valuation_lt_one {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (T : Ω)
    (hTL : T ∈ (σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω)) (hT1 : w T ≤ 1) :
    ∃ (n : ℕ) (a : Fin n → Ω), (∀ i, a i ∈ Sp.ambientSubring) ∧ w (T ^ n + ∑ i, a i * T ^ (i : ℕ)) < 1 :=
  exists_monic_valuation_lt_one_of_residueTrdeg_eq w σ.κ σ.l _ Sp le_sup_left
    (ExchangeFieldConditions.bddAbove_algebraicIndependentResidues_card σ.κ _ (GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff)) (by rw [σ.ddU, σ.dd]) T hTL hT1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
