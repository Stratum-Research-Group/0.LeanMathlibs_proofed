import Desingularization.SemistableReduction.PolydiscInvariance.ChartExtensionProperties
import Desingularization.SemistableReduction.PolydiscInvariance.ValuedFractions
import Desingularization.SemistableReduction.PolydiscInvariance.MonomialLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDeformationPreservesCoeffs
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem prod_const_eq_pow_degree (d : σ →₀ ℕ) (v : K) : d.prod (fun _ n => v ^ n) = v ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const (v : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => v) F) = v ^ d.degree * coeff d F := by
  rw [coeff_rescale, prod_const_eq_pow_degree]

noncomputable def rescale (v : K) (β : SeriesAlgHom k K σ) : SeriesAlgHom k K σ :=
  ((rescaleAlgHom (fun _ => v)).restrictScalars k).comp β

theorem rescale_apply (v : K) (β : SeriesAlgHom k K σ) (f : K) : rescale v β f = rescaleSeries (fun _ => v) β f :=
  rescaleAlgHom_apply _ _

theorem hasCoeffsIn_one (Z : Subalgebra k K) : HasCoeffsIn (Z : Set K) (1 : MvPowerSeries σ K) := by
  have := DirectionConclusionOfNotInvariantBall.MonomialLocalization.hasCoeffsIn_C (σ := σ) Z.one_mem
  rwa [map_one] at this

theorem mapsToUnitMultiple_one (Z : Subalgebra k K) (τ : SeriesAlgHom k K σ) : MapsToUnitMultiple (Z : Set K) τ 1 :=
  ⟨1, hasCoeffsIn_one Z, map_one _, by rw [map_one, map_one, one_mul]⟩

theorem mapsToUnitMultiple_mul {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {x y : K} (hx : MapsToUnitMultiple (Z : Set K) τ x)
    (hy : MapsToUnitMultiple (Z : Set K) τ y) : MapsToUnitMultiple (Z : Set K) τ (x * y) := by
  obtain ⟨u, hu, hu1, hxu⟩ := hx
  obtain ⟨w, hw, hw1, hyw⟩ := hy
  refine ⟨u * w, DirectionConclusionOfNotInvariantBall.MonomialLocalization.hasCoeffsIn_mul hu hw, by rw [map_mul, hu1, hw1, one_mul], ?_⟩
  rw [map_mul, hxu, hyw, map_mul]; ring

theorem mapsToUnitMultiple_inv (hS : CoeffSpanProperties k) {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {x : K} (hx0 : x ≠ 0)
    (hx : MapsToUnitMultiple (Z : Set K) τ x) : MapsToUnitMultiple (Z : Set K) τ x⁻¹ := by
  obtain ⟨u, hu, hu1, hxu⟩ := hx
  have hU : Desingularization.LogRegularModels.IsUnitIn Z (constantCoeff u) := by rw [hu1]; exact DirectionConclusionOfNotInvariantBall.MonomialLocalization.isUnitIn_one Z
  obtain ⟨hcf, hinv⟩ := hS.coefIn_inv (R := Z) hu hU
  refine ⟨u⁻¹, hcf, ?_, ?_⟩
  · have := congrArg constantCoeff hinv
    rw [map_mul, map_one, hu1, one_mul] at this; exact this
  · have h1 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have hC : (C x⁻¹ : MvPowerSeries σ K) * C x = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    calc τ x⁻¹ = (C x⁻¹ * C x) * (u * u⁻¹) * τ x⁻¹ := by rw [hC, hinv, one_mul, one_mul]
      _ = (C x⁻¹ * u⁻¹) * (τ x * τ x⁻¹) := by rw [hxu]; ring
      _ = C x⁻¹ * u⁻¹ := by rw [h1, mul_one]

theorem mapsToUnitMultiple_pow {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {x : K} (hx : MapsToUnitMultiple (Z : Set K) τ x) (n : ℕ) :
    MapsToUnitMultiple (Z : Set K) τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mapsToUnitMultiple_one Z τ
  | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul ih hx

theorem mapsToUnitMultiple_zpow (hS : CoeffSpanProperties k) {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {x : K} (hx0 : x ≠ 0)
    (hx : MapsToUnitMultiple (Z : Set K) τ x) (n : ℤ) : MapsToUnitMultiple (Z : Set K) τ (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact mapsToUnitMultiple_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact mapsToUnitMultiple_inv hS (pow_ne_zero _ hx0) (mapsToUnitMultiple_pow hx _)

theorem mapsToUnitMultiple_prod {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {ι : Type} (s : Finset ι) (y : ι → K)
    (h : ∀ l ∈ s, MapsToUnitMultiple (Z : Set K) τ (y l)) : MapsToUnitMultiple (Z : Set K) τ (∏ l ∈ s, y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact mapsToUnitMultiple_one Z τ
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact mapsToUnitMultiple_mul (h b (Finset.mem_insert_self b s))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem mapsToUnitMultiple_mono {Z Z' : Subalgebra k K} (hle : Z ≤ Z') {τ : SeriesAlgHom k K σ} {x : K}
    (hx : MapsToUnitMultiple (Z : Set K) τ x) : MapsToUnitMultiple (Z' : Set K) τ x := by
  obtain ⟨u, hu, hu1, e⟩ := hx; exact ⟨u, fun d => hle (hu d), hu1, e⟩

theorem hasCoeffsIn_of_mapsToUnitMultiple {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {x : K} (hxZ : x ∈ Z)
    (hx : MapsToUnitMultiple (Z : Set K) τ x) : HasCoeffsIn (Z : Set K) (τ x) := by
  obtain ⟨u, hu, -, e⟩ := hx
  rw [e]; exact DirectionConclusionOfNotInvariantBall.MonomialLocalization.hasCoeffsIn_mul (DirectionConclusionOfNotInvariantBall.MonomialLocalization.hasCoeffsIn_C hxZ) hu

theorem isDeformation_rescale {τ : SeriesAlgHom k K σ} (hτ : IsDeformation τ) (h : K) : IsDeformation (rescale h τ) := by
  intro f
  rw [rescale_apply]
  show constantCoeff (MvPowerSeries.rescale (fun _ => h) (τ f)) = f
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply,
    hτ f]
  simp

theorem mapsToUnitMultiple_of_mem_monomials (hK : CoeffPreservationProperties k) {τ : SeriesAlgHom k K σ} (hτ : IsDeformation τ) {R : Subalgebra k K} (hR : IsPoint R)
    {p h a : K}
    (hp : p ∈ R) (hp0 : p ≠ 0) (hk : PreservesCoeffs (rescaleSeries (fun _ => h) τ) (R : Set K))
    (hsp : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) p) (ha : a ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) R) :
    MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) a := by
  have e : (⇑(rescale h τ) : K → MvPowerSeries σ K) = rescaleSeries (fun _ => h) τ := funext (rescale_apply h τ)
  have hk' : PreservesCoeffs (rescale h τ) (R : Set K) := by rw [e]; exact hk
  have hrad : ∀ f ∈ ({p} : Set K), HasCoeffsIn (Desingularization.LogRegularModels.radical R {p}) (rescale h τ f) := by
    rintro f hf d
    rw [Set.mem_singleton_iff.1 hf]
    obtain ⟨u, hu, -, hpu⟩ := hsp
    rw [e, hpu, coeff_C_mul]
    refine ⟨R.mul_mem hp (hu d), 1, ?_⟩
    rw [pow_one]
    exact Submodule.mem_span_singleton.2
      ⟨⟨coeff d u, hu d⟩, by rw [Subalgebra.smul_def]; exact mul_comm _ _⟩
  have hsub : ({p} : Set K) ⊆ Desingularization.LogRegularModels.radical R {a} := by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact ha.2.2 (Submodule.subset_span (Set.mem_singleton p))
  have := hK.kmono (rescale h τ) (isDeformation_rescale hτ h) hR hk' (Set.singleton_subset_iff.2 hp)
    ⟨p, Set.mem_singleton p, hp0⟩ hrad ha.1 ha.2.1 hsub
  rwa [e] at this

theorem mapsToUnitMultiple_map_of_coeff_eq {i : K →ₐ[k] K'} {τ : SeriesAlgHom k K σ} {τ' : SeriesAlgHom k K' σ} {R : Subalgebra k K}
    {Z : Subalgebra k K'}
    {h : K} {g : K'} {a : K}
    (hcoef : ∀ f d, coeff d (τ' (i f)) =
      g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f)))
    (hRZ : ∀ f ∈ R, i f ∈ Z) (hg : g ∈ Z) (ha : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) a) :
    MapsToUnitMultiple (Z : Set K') τ' (i a) := by
  obtain ⟨w, hw, hw1, e⟩ := ha
  refine ⟨MvPowerSeries.rescale (fun _ => g) (MvPowerSeries.map (i : K →+* K') w), fun d => ?_, ?_, ?_⟩
  · rw [coeff_rescale_const, coeff_map]; exact Z.mul_mem (Z.pow_mem hg _) (hRZ _ (hw d))
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hw1]
    simp
  · ext d
    have e2 := congrArg (coeff d) e
    simp only [rescaleSeries, coeff_rescale_const, coeff_C_mul] at e2
    rw [hcoef, coeff_C_mul, coeff_rescale_const, coeff_map, e2]
    simp only [RingHom.coe_coe, map_mul]; ring

end Desingularization.SemistableReduction.CubeTranslations.ScaledDeformationPreservesCoeffs
