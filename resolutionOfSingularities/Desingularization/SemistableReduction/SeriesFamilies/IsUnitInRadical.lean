import Desingularization.SemistableReduction.SeriesFamilies.GenericTranslateExistence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LiftSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_of_mem_radical_of_isUnitIn {R ξ : Subalgebra k K} (hl : R ≤ ξ) {m g : K} (hm : m ∈ R) (hm0 : m ≠ 0)
    (hg : g ∈ Desingularization.LogRegularModels.radical R {m}) (hgu : Desingularization.LogRegularModels.IsUnitIn ξ g) : Desingularization.LogRegularModels.IsUnitIn ξ m := by
  obtain ⟨-, n, hn⟩ := hg
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  change (r : K) * m = g ^ n at hr
  have hr0 : (r : K) ≠ 0 := fun h => by
    rw [h, zero_mul] at hr; exact pow_ne_zero n hgu.2.1 hr.symm
  refine ⟨hl hm, hm0, ?_⟩
  have e : m⁻¹ = (r : K) * (g⁻¹) ^ n := by
    rw [inv_pow, ← hr]
    field_simp [hgu.2.1, hr0]
  rw [e]
  exact ξ.mul_mem (hl r.2) (ξ.pow_mem hgu.2.2 n)

theorem isUnitIn_pow {ξ : Subalgebra k K} {y : K} (hy : Desingularization.LogRegularModels.IsUnitIn ξ y) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn ξ (y ^ n) :=
  ⟨ξ.pow_mem hy.1 n, pow_ne_zero n hy.2.1, by rw [← inv_pow]; exact ξ.pow_mem hy.2.2 n⟩

theorem hasCoeffsIn_C_inv_mul_of_dvr (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (τ : SeriesAlgHom k K σ) {R ξ : Subalgebra k K} {πR : Set K} {m : K}
    (hτ : IsDeformation τ) (hk : PreservesCoeffs τ R) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) [IsDiscreteValuationRing ξ] (hπ : πR ⊆ R)
    (hne : ∃ f ∈ πR, f ≠ 0) (hrad : ∀ f ∈ πR, HasCoeffsIn (Desingularization.LogRegularModels.radical R πR) (τ f)) (hm : m ∈ R) (hm0 : m ≠ 0)
    (hπm : πR ⊆ Desingularization.LogRegularModels.radical R {m}) : HasCoeffsIn (ξ : Set K) (C m⁻¹ * τ m) := by
  have hl : IsLocalizationOf R ξ := (hB.spec_iff.mp hξ).2
  have hloc : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξ).1
  have hkξ : PreservesCoeffs τ ξ := preservesCoeffs_of_isLocalizationOf hA τ hτ hk hl
  by_cases hu : Desingularization.LogRegularModels.IsUnitIn ξ m
  · exact hasCoeffsIn_mul (hasCoeffsIn_C hu.2.2) (hkξ m (hl.1 hm))
  have hπn : πR ⊆ Desingularization.LogRegularModels.nonUnits ξ := fun g hg => ⟨hl.1 (hπ hg), fun hgu => hu (isUnitIn_of_mem_radical_of_isUnitIn hl.1 hm hm0 (hπm hg) hgu)⟩
  obtain ⟨f, hf, hf0⟩ := hne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hfξ : (⟨f, hl.1 (hπ hf)⟩ : ξ) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  obtain ⟨a, u, hfu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hfξ hϖ
  have hϖrad : (ϖ : K) ∈ Desingularization.LogRegularModels.radical ξ πR := by
    refine ⟨ϖ.2, a, ?_⟩
    have e : ((u⁻¹ : ξˣ) : ξ) * ⟨f, hl.1 (hπ hf)⟩ = ϖ ^ a := by
      rw [hfu, ← mul_assoc, Units.inv_mul, one_mul]
    have e' : (ϖ : K) ^ a = ((u⁻¹ : ξˣ) : ξ) • f := by
      rw [← SubmonoidClass.coe_pow, ← e]; rfl
    rw [e']
    exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
  have hkrad : PreservesCoeffs τ (Desingularization.LogRegularModels.radical ξ πR) := preservesCoeffs_rad τ hkξ (fun x hx => hl.1 (hπ hx))
    (fun g hg d => ⟨hl.1 (hrad g hg d).1, (hrad g hg d).2.imp fun n hn => mem_spanIn_of_le hl.1 hn⟩)
  have : IsLocalRing ξ := hB.loc_iff.mp hloc
  have hdvd : ∀ y ∈ Desingularization.LogRegularModels.radical ξ πR, ∃ g ∈ ξ, y = ϖ * g := by
    rintro y ⟨hyξ, n, hn⟩
    have hyn : ¬ Desingularization.LogRegularModels.IsUnitIn ξ y := by
      intro hyu
      have h1 : y ^ n ∈ Desingularization.LogRegularModels.nonUnits ξ := by
        rw [← hB.nonU_add hloc]
        exact Submodule.span_mono hπn hn
      exact h1.2 (isUnitIn_pow hyu n)
    have hmax : (⟨y, hyξ⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
      exact hyn
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmax
    obtain ⟨g, hg⟩ := hmax
    exact ⟨g, g.2, by rw [mul_comm]; exact (congrArg Subtype.val hg).symm⟩
  set G : MvPowerSeries σ K := C (ϖ : K)⁻¹ * τ ϖ with hGdef
  have hG : HasCoeffsIn (ξ : Set K) G := by
    intro d
    rw [hGdef, coeff_C_mul]
    obtain ⟨g, hg, e⟩ := hdvd _ (hkrad _ hϖrad d)
    rw [e, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
    exact hg
  have hτϖ : τ ϖ = C (ϖ : K) * G := by
    rw [hGdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hϖ0, map_one, one_mul]
  have hmξ : (⟨m, hl.1 hm⟩ : ξ) ≠ 0 := fun h => hm0 (congrArg Subtype.val h)
  obtain ⟨n, w, hmw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hmξ hϖ
  have hmK : m = ((w : ξ) : K) * (ϖ : K) ^ n := congrArg Subtype.val hmw
  have hwinv : (((w⁻¹ : ξˣ) : ξ) : K) = ((w : ξ) : K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← MulMemClass.coe_mul, Units.inv_mul]; rfl
  have hpow : C ((ϖ : K) ^ n)⁻¹ * C ((ϖ : K) ^ n) = (1 : MvPowerSeries σ K) := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), map_one]
  have e : C m⁻¹ * τ m = C ((w : ξ) : K)⁻¹ * (τ ((w : ξ) : K) * G ^ n) := by
    rw [hmK, map_mul, map_pow, hτϖ, mul_pow, ← map_pow, mul_inv, map_mul]
    linear_combination (C ((w : ξ) : K)⁻¹ * τ ((w : ξ) : K) * G ^ n) * hpow
  rw [e]
  refine hasCoeffsIn_mul (hasCoeffsIn_C ?_) (hasCoeffsIn_mul (hkξ _ (w : ξ).2) (hasCoeffsIn_pow hG n))
  rw [← hwinv]; exact ((w⁻¹ : ξˣ) : ξ).2

end Desingularization.SemistableReduction.BallFamilies.LiftSeries
