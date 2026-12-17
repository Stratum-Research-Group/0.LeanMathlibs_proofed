import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ValuationCentersAndLocalizations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeminormOnFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledDeformationMapsCoeffsIntoNormalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem prod_const_pow_eq_pow_degree (d : σ →₀ ℕ) (v : K) : d.prod (fun _ n => v ^ n) = v ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const (v : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => v) F) = v ^ d.degree * coeff d F := by
  rw [coeff_rescale, prod_const_pow_eq_pow_degree]

noncomputable def rescaleHom (v : K) (β : PowerSeriesHom vk K σ) : PowerSeriesHom vk K σ :=
  ((rescaleAlgHom (fun _ => v)).restrictScalars k).comp β

theorem rescaleHom_apply (v : K) (β : PowerSeriesHom vk K σ) (f : K) : rescaleHom v β f = rescaleBy (fun _ => v) β f :=
  rescaleAlgHom_apply _ _

theorem hasCoeffsIn_one (Z : Subalgebra vk.integer K) : HasCoeffsIn (Z : Set K) (1 : MvPowerSeries σ K) := by
  have h := DirectionConclusionOfNotBallInvariant.MonomialDenominators.hasCoeffsIn_C (σ := σ) Z.one_mem
  rwa [map_one] at h

theorem scalesByUnit_one (Z : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) : ScalesByUnit (Z : Set K) τ 1 :=
  ⟨1, hasCoeffsIn_one Z, map_one _, by rw [map_one, map_one, one_mul]⟩

theorem scalesByUnit_mul {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {x y : K} (hx : ScalesByUnit (Z : Set K) τ x)
    (hy : ScalesByUnit (Z : Set K) τ y) : ScalesByUnit (Z : Set K) τ (x * y) := by
  obtain ⟨u, hu, hu1, hxu⟩ := hx
  obtain ⟨w, hw, hw1, hyw⟩ := hy
  refine ⟨u * w, DirectionConclusionOfNotBallInvariant.MonomialDenominators.hasCoeffsIn_mul hu hw, by rw [map_mul, hu1, hw1, one_mul], ?_⟩
  rw [map_mul, hxu, hyw, map_mul]; ring

theorem scalesByUnit_inv (hS : CoeffSpanProperties vk) {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {x : K} (hx0 : x ≠ 0)
    (hx : ScalesByUnit (Z : Set K) τ x) : ScalesByUnit (Z : Set K) τ x⁻¹ := by
  obtain ⟨u, hu, hu1, hxu⟩ := hx
  have hU : IsUnitIn Z (constantCoeff u) := by rw [hu1]; exact DirectionConclusionOfNotBallInvariant.MonomialDenominators.isUnitIn_one Z
  obtain ⟨hcf, hinv⟩ := hS.coefIn_inv (R := Z) hu hU
  refine ⟨u⁻¹, hcf, ?_, ?_⟩
  · have h := congrArg constantCoeff hinv
    rw [map_mul, map_one, hu1, one_mul] at h; exact h
  · have h1 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have hC : (C x⁻¹ : MvPowerSeries σ K) * C x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    calc τ x⁻¹ = (C x⁻¹ * C x) * (u * u⁻¹) * τ x⁻¹ := by rw [hC, hinv, one_mul, one_mul]
      _ = (C x⁻¹ * u⁻¹) * (τ x * τ x⁻¹) := by rw [hxu]; ring
      _ = C x⁻¹ * u⁻¹ := by rw [h1, mul_one]

theorem scalesByUnit_pow {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {x : K} (hx : ScalesByUnit (Z : Set K) τ x) (n : ℕ) :
    ScalesByUnit (Z : Set K) τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact scalesByUnit_one Z τ
  | succ n ih => rw [pow_succ]; exact scalesByUnit_mul ih hx

theorem scalesByUnit_zpow (hS : CoeffSpanProperties vk) {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {x : K} (hx0 : x ≠ 0)
    (hx : ScalesByUnit (Z : Set K) τ x) (n : ℤ) : ScalesByUnit (Z : Set K) τ (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact scalesByUnit_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact scalesByUnit_inv hS (pow_ne_zero _ hx0) (scalesByUnit_pow hx _)

theorem scalesByUnit_prod {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {ι : Type} (s : Finset ι) (y : ι → K)
    (h : ∀ l ∈ s, ScalesByUnit (Z : Set K) τ (y l)) : ScalesByUnit (Z : Set K) τ (∏ l ∈ s, y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact scalesByUnit_one Z τ
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact scalesByUnit_mul (h b (Finset.mem_insert_self b s)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem scalesByUnit_mono {Z Z' : Subalgebra vk.integer K} (hle : Z ≤ Z') {τ : PowerSeriesHom vk K σ} {x : K} (hx : ScalesByUnit (Z : Set K) τ x) :
    ScalesByUnit (Z' : Set K) τ x := by
  obtain ⟨u, hu, hu1, e⟩ := hx; exact ⟨u, fun d => hle (hu d), hu1, e⟩

theorem hasCoeffsIn_of_mem_of_scalesByUnit {Z : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {x : K} (hxZ : x ∈ Z) (hx : ScalesByUnit (Z : Set K) τ x) :
    HasCoeffsIn (Z : Set K) (τ x) := by
  obtain ⟨u, hu, -, e⟩ := hx
  rw [e]; exact DirectionConclusionOfNotBallInvariant.MonomialDenominators.hasCoeffsIn_mul (DirectionConclusionOfNotBallInvariant.MonomialDenominators.hasCoeffsIn_C hxZ) hu

theorem isDeformationMap_rescaleHom {τ : PowerSeriesHom vk K σ} (hτ : IsDeformationMap τ) (h : K) : IsDeformationMap (rescaleHom h τ) := by
  intro f
  rw [rescaleHom_apply]
  show constantCoeff (rescale (fun _ => h) (τ f)) = f
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply, hτ f]
  simp

theorem mapsFieldOfDefinitionToPowerSeries_rescaleHom {τ : PowerSeriesHom vk K σ} (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (h : K) : MapsFieldOfDefinitionToPowerSeries vk ⇑(rescaleHom h τ) := by
  obtain ⟨L, hL, hH, hτL⟩ := BallFamilies.exists_isFieldOfDefinition_coeff_mem_of_finset τ hlev {h}
  refine ⟨L, hL, fun f hf d => ?_⟩
  rw [rescaleHom_apply]
  show coeff d (rescale (fun _ => h) (τ f)) ∈ L
  rw [coeff_rescale_const]
  exact L.mul_mem (L.pow_mem (hH h (Finset.mem_singleton_self h)) _) (hτL f hf d)

theorem scalesByUnit_rescaleBy_of_mem_monomials [Finite σ] (hK : CoeffPreservationProperties vk) {τ : PowerSeriesHom vk K σ} (hτ : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) {R : Subalgebra vk.integer K} (hR : IsPoint R)
    {p h a : K} (hp0 : p ≠ 0) (hk : MapsCoeffsInto (rescaleBy (fun _ => h) τ) (R : Set K))
    (hsp : ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) p) (ha : a ∈ monomials (CubeTowers.principalIdeal p) R) :
    ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) a := by
  have e : (⇑(rescaleHom h τ) : K → MvPowerSeries σ K) = rescaleBy (fun _ => h) τ := funext (rescaleHom_apply h τ)
  have hk' : MapsCoeffsInto (rescaleHom h τ) (R : Set K) := by rw [e]; exact hk
  have hsp' : ScalesByUnit (R : Set K) (rescaleHom h τ) p := by rw [e]; exact hsp
  have hpa : p ∈ radical R {a} := ha.2.2 (Submodule.subset_span (Set.mem_singleton p))
  have H := ScalesByUnit.scalesByUnit_of_mem_radical hK (rescaleHom h τ) (isDeformationMap_rescaleHom hτ h) (mapsFieldOfDefinitionToPowerSeries_rescaleHom hlev h) hR hk' ha.1 hp0 hsp' hpa
  rwa [e] at H

theorem scalesByUnit_image_of_rescaleBy {i : K →ₐ[k] K'} {τ : PowerSeriesHom vk K σ} {τ' : PowerSeriesHom vk K' σ} {R : Subalgebra vk.integer K} {Z : Subalgebra vk.integer K'}
    {h : K} {g : K'} {a : K}
    (hcoef : ∀ f d, coeff d (τ' (i f)) = g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f)))
    (hRZ : ∀ f ∈ R, i f ∈ Z) (hg : g ∈ Z) (ha : ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) a) :
    ScalesByUnit (Z : Set K') τ' (i a) := by
  obtain ⟨w, hw, hw1, e⟩ := ha
  refine ⟨rescale (fun _ => g) (MvPowerSeries.map (i : K →+* K') w), fun d => ?_, ?_, ?_⟩
  · rw [coeff_rescale_const, coeff_map]; exact Z.mul_mem (Z.pow_mem hg _) (hRZ _ (hw d))
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_map, coeff_zero_eq_constantCoeff_apply, hw1]
    simp
  · ext d
    have e2 := congrArg (coeff d) e
    simp only [rescaleBy, coeff_rescale_const, coeff_C_mul] at e2
    rw [hcoef, coeff_C_mul, coeff_rescale_const, coeff_map, e2]
    simp only [RingHom.coe_coe, map_mul]; ring

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledDeformationMapsCoeffsIntoNormalization
