import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RestrictedCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_of_mem_radicalIn {R ξ : Subalgebra k K} (hl : R ≤ ξ) {m g : K} (hm : m ∈ R) (hm0 : m ≠ 0)
    (hg : g ∈ radicalIn R {m}) (hgu : IsUnitIn ξ g) : IsUnitIn ξ m := by
  obtain ⟨-, n, hn⟩ := hg
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  change (r : K) * m = g ^ n at hr
  have hr0 : (r : K) ≠ 0 := fun h => by
    rw [h, zero_mul] at hr; exact pow_ne_zero n hgu.2.1 hr.symm
  refine ⟨hl hm, hm0, ?_⟩
  have e : m⁻¹ = (r : K) * (g⁻¹) ^ n := by
    rw [inv_pow, ← hr]
    field_simp [hgu.2.1]
  rw [e]
  exact ξ.mul_mem (hl r.2) (ξ.pow_mem hgu.2.2 n)

theorem isUnitIn_pow {ξ : Subalgebra k K} {y : K} (hy : IsUnitIn ξ y) (n : ℕ) : IsUnitIn ξ (y ^ n) :=
  ⟨ξ.pow_mem hy.1 n, pow_ne_zero n hy.2.1, by rw [← inv_pow]; exact ξ.pow_mem hy.2.2 n⟩

theorem coeffsMem_C_inv_mul_of_isDiscreteValuationRing (hB : ChartAxioms k) [FaithfulSMul k K] (τ : K →ₐ[k] MvPowerSeries σ K) {R ξ : Subalgebra k K}
    {πR : Set K} {m : K}
    (hτ : ConstantCoeffEqSelf τ) (hk : PreservesCoeffs τ R) (hξ : ξ ∈ spec R) [IsDiscreteValuationRing ξ] (hπ : πR ⊆ R)
    (hne : ∃ f ∈ πR, f ≠ 0) (hrad : ∀ f ∈ πR, CoeffsMem (radicalIn R πR) (τ f)) (hm : m ∈ R) (hm0 : m ≠ 0)
    (hπm : πR ⊆ radicalIn R {m}) : CoeffsMem (ξ : Set K) (C m⁻¹ * τ m) := by
  have hl : IsLocalizationOf R ξ := (hB.spec_iff.mp hξ).2
  have hloc : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξ).1
  have hkξ : PreservesCoeffs τ ξ := preservesCoeffs_of_isLocalizationOf τ hτ hk hl
  by_cases hu : IsUnitIn ξ m
  · exact coeffsMem_mul (coeffsMem_C hu.2.2) (hkξ m (hl.1 hm))
  have hπn : πR ⊆ nonUnitsIn ξ := fun g hg => ⟨hl.1 (hπ hg), fun hgu => hu (isUnitIn_of_mem_radicalIn hl.1 hm hm0 (hπm hg) hgu)⟩
  obtain ⟨f, hf, hf0⟩ := hne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hfξ : (⟨f, hl.1 (hπ hf)⟩ : ξ) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  obtain ⟨a, u, hfu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hfξ hϖ
  have hϖrad : (ϖ : K) ∈ radicalIn ξ πR := by
    refine ⟨ϖ.2, a, ?_⟩
    have e : ((u⁻¹ : ξˣ) : ξ) * ⟨f, hl.1 (hπ hf)⟩ = ϖ ^ a := by
      rw [hfu, ← mul_assoc, Units.inv_mul, one_mul]
    have e' : (ϖ : K) ^ a = ((u⁻¹ : ξˣ) : ξ) • f := by
      rw [← SubmonoidClass.coe_pow, ← e]; rfl
    rw [e']
    exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
  have hkrad : PreservesCoeffs τ (radicalIn ξ πR) := preservesCoeffs_radicalIn τ hkξ (fun x hx => hl.1 (hπ hx))
    (fun g hg d => ⟨hl.1 (hrad g hg d).1, (hrad g hg d).2.imp fun n hn => mem_spanIn_of_le hl.1 hn⟩)
  have : IsLocalRing ξ := hB.loc_iff.mp hloc
  have hdvd : ∀ y ∈ radicalIn ξ πR, ∃ g ∈ ξ, y = ϖ * g := by
    rintro y ⟨hyξ, n, hn⟩
    have hyn : ¬ IsUnitIn ξ y := by
      intro hyu
      have h1 : y ^ n ∈ nonUnitsIn ξ := by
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
  have hG : CoeffsMem (ξ : Set K) G := by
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
  refine coeffsMem_mul (coeffsMem_C ?_) (coeffsMem_mul (hkξ _ (w : ξ).2) (coeffsMem_pow hG n))
  rw [← hwinv]; exact ((w⁻¹ : ξˣ) : ξ).2

theorem eqConstMulUnitSeries_of_subset_radicalIn (hB : ChartAxioms k) (hK : KrullDomainProperty k) [FaithfulSMul k K] (τ : K →ₐ[k] MvPowerSeries σ K)
    {R : Subalgebra k K} {πR : Set K} {m : K} : ConstantCoeffEqSelf τ → IsChartPoint R →
    PreservesCoeffs τ R → πR ⊆ R → (∃ f ∈ πR, f ≠ 0) → (∀ f ∈ πR, CoeffsMem (radicalIn R πR) (τ f)) → m ∈ R → m ≠ 0 →
    πR ⊆ radicalIn R {m} → EqConstMulUnitSeries R τ m := by
  intro hτ hR hk hπ hne hrad hm hm0 hπm
  refine ⟨C m⁻¹ * τ m, fun d => ?_, by rw [map_mul, constantCoeff_C, hτ m, inv_mul_cancel₀ hm0],
    by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm0, map_one, one_mul]⟩
  change _ ∈ R
  rw [hK.mem hR]
  intro ξ hξ hdvr
  exact coeffsMem_C_inv_mul_of_isDiscreteValuationRing hB τ hτ hk hξ hπ hne hrad hm hm0 hπm d

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
