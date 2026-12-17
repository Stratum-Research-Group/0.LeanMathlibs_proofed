import Desingularization.SemistableReduction.PolydiscInvariance.ResidueMaps
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem hasCoeffsIn_mul {S : Subalgebra k K} {u w : MvPowerSeries σ K} (hu : HasCoeffsIn (S : Set K) u)
    (hw : HasCoeffsIn (S : Set K) w) : HasCoeffsIn (S : Set K) (u * w) := by
  classical
  intro d
  rw [coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hu _) (hw _)

theorem hasCoeffsIn_of_mul_eq_one {S : Subalgebra k K} {u w : MvPowerSeries σ K} (hu : HasCoeffsIn (S : Set K) u)
    (h1 : constantCoeff u = 1) (hw : w * u = 1) : HasCoeffsIn (S : Set K) w := by
  let u' : MvPowerSeries σ S := fun d => ⟨coeff d u, hu d⟩
  have hmap : MvPowerSeries.map S.val.toRingHom u' = u := by
    ext d; rw [coeff_map]; rfl
  have hc : constantCoeff u' = 1 := by
    apply Subtype.ext
    show coeff 0 u = 1
    rw [← h1]; rfl
  have hunit : IsUnit u' := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hc]; exact isUnit_one
  obtain ⟨v', hv'⟩ := hunit.exists_left_inv
  have h2 : MvPowerSeries.map S.val.toRingHom v' * u = 1 := by
    rw [← hmap, ← map_mul, hv', map_one]
  have h3 : w = MvPowerSeries.map S.val.toRingHom v' := by
    calc w = w * (MvPowerSeries.map S.val.toRingHom v' * u) := by rw [h2, mul_one]
      _ = (w * u) * MvPowerSeries.map S.val.toRingHom v' := by ring
      _ = _ := by rw [hw, one_mul]
  intro d
  rw [h3, coeff_map]
  exact (coeff d v').2

theorem mapsToUnitMultiple_one (S : Subalgebra k K) (τ : SeriesAlgHom k K σ) : MapsToUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact S.one_mem
    · exact S.zero_mem, by simp, by simp⟩

theorem mapsToUnitMultiple_mul {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f g : K} (hf : MapsToUnitMultiple (S : Set K) τ f)
    (hg : MapsToUnitMultiple (S : Set K) τ g) : MapsToUnitMultiple (S : Set K) τ (f * g) := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  obtain ⟨w, hw, hw1, hgw⟩ := hg
  refine ⟨u * w, hasCoeffsIn_mul hu hw, by rw [map_mul, hu1, hw1, mul_one], ?_⟩
  rw [map_mul, hfu, hgw, map_mul]; ring

theorem mapsToUnitMultiple_inv {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f : K} (hf0 : f ≠ 0) (hf : MapsToUnitMultiple (S : Set K) τ f) :
    MapsToUnitMultiple (S : Set K) τ f⁻¹ := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  have h1 : τ f⁻¹ * τ f = 1 := by rw [← map_mul, inv_mul_cancel₀ hf0, map_one]
  have hwu : (C f * τ f⁻¹) * u = 1 := by
    rw [← h1, hfu]; ring
  refine ⟨C f * τ f⁻¹, hasCoeffsIn_of_mul_eq_one hu hu1 hwu, ?_, ?_⟩
  · have := congrArg constantCoeff hwu
    rw [map_mul, hu1, mul_one, map_one] at this
    exact this
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hf0, map_one, one_mul]

theorem mapsToUnitMultiple_zpow {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f : K} (hf0 : f ≠ 0) (hf : MapsToUnitMultiple (S : Set K) τ f)
    (n : ℤ) : MapsToUnitMultiple (S : Set K) τ (f ^ n) := by
  have hpow : ∀ m : ℕ, MapsToUnitMultiple (S : Set K) τ (f ^ m) := by
    intro m; induction m with
    | zero => rw [pow_zero]; exact mapsToUnitMultiple_one S τ
    | succ m ih => rw [pow_succ]; exact mapsToUnitMultiple_mul ih hf
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m => rw [zpow_negSucc]; exact mapsToUnitMultiple_inv (pow_ne_zero _ hf0) (hpow _)

theorem mapsToUnitMultiple_prod {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {ι : Type} (s : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ s, MapsToUnitMultiple (S : Set K) τ (g i)) : MapsToUnitMultiple (S : Set K) τ (∏ i ∈ s, g i) :=
  Finset.prod_induction g (MapsToUnitMultiple (S : Set K) τ) (fun _ _ => mapsToUnitMultiple_mul) (mapsToUnitMultiple_one S τ) hg

theorem mapsToUnitMultiple_of_isUnitIn {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} (hτ : IsDeformation τ) (hK : PreservesCoeffs τ (S : Set K)) {v : K}
    (hv : Desingularization.LogRegularModels.IsUnitIn S v) : MapsToUnitMultiple (S : Set K) τ v := by
  refine ⟨C v⁻¹ * τ v, fun d => ?_, ?_, ?_⟩
  · rw [coeff_C_mul]; exact S.mul_mem hv.2.2 (hK v hv.1 d)
  · rw [map_mul, constantCoeff_C, hτ v, inv_mul_cancel₀ hv.2.1]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv.2.1, map_one, one_mul]

theorem radical_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

end

variable (k : Type u) [Field k]

theorem logCoordinateSystem_isMonomial_properties (hB : SubalgebraSpectrumProperties k) (hP : LogCharts.DimensionFormulaAtPoint k) (hMonomialDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η), (∀ i, C.x i ∈ Desingularization.LogRegularModels.nonUnits C.R) ∧
    (∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal (∏ i, C.x i)) C.R) ∧
    (∀ i, ∀ f ∈ C.R, ∀ g ∈ C.R, f * g / C.x i ∈ C.R → f / C.x i ∈ C.R ∨ g / C.x i ∈ C.R) ∧
    (∀ f g, C.IsMonomial f → C.IsMonomial g → C.IsMonomial (f * g) ∧ C.IsMonomial f⁻¹ ∧ f ≠ 0) ∧
    ∀ {σ : Type} (τ : SeriesAlgHom k K σ), IsDeformation τ → C.PreservesChart τ → ∀ f, C.IsMonomial f → MapsToUnitMultiple C.R τ f := by
  intro K _ _ η C
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (monomialCoord_mem_nonUnits C i).1
  have hP0 : ∀ a : Fin C.r → ℤ, (∏ i, C.x i ^ a i) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)
  refine ⟨monomialCoord_mem_nonUnits C, fun m hm => ⟨?_, ?_⟩, fun i => prime_monomialCoord hB hP C i, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hm0 : m ≠ 0 := by rintro rfl; exact ha.2.1 (by simp)
    refine ⟨hm, hm0, fun f hf => ?_⟩
    obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton_iff _ _ _).1 hf
    have hfR : r * ∏ i, C.x i ∈ C.R := C.R.mul_mem hr (C.R.prod_mem fun i _ => hxR i)
    obtain ⟨N, hN⟩ := exists_nsmul_one_sub_mem_nonnegOrthant a
    refine ⟨hfR, N, (mem_spanIn_singleton_iff _ _ _).2 ⟨r ^ N * laurentMonomial (coordUnits C) (N • (fun _ => (1 : ℤ)) - a) *
      (m / ∏ i, C.x i ^ a i)⁻¹, C.R.mul_mem (C.R.mul_mem (C.R.pow_mem hr N)
        (laurentMonomial_mem_of_nonneg C.R (coordUnits C) (fun i => by simp [coordUnits]; exact hxR i) _ hN)) ha.2.2, ?_⟩⟩
    have h1 : (∏ i, C.x i) ^ N = laurentMonomial (coordUnits C) (N • (fun _ => (1 : ℤ)) - a) * ∏ i, C.x i ^ a i := by
      rw [← laurentMonomial_coordUnits, ← laurentMonomial_add, sub_add_cancel, laurentMonomial_coordUnits]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [mul_pow, h1]
    field_simp
  · intro hmo
    have hrad : Desingularization.LogRegularModels.radical C.R (principalIdeal (∏ i, C.x i) C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} := radical_spanIn _ _
    obtain ⟨a, -, ha⟩ := hMonomialDivisorUnitTimesMonomial K (principalIdeal (∏ i, C.x i)) C.R C.pt (logCoord C _ hrad) m hmo
    refine ⟨a, ?_⟩
    have : LogCharts.laurentMonomial (logCoord C _ hrad).e a = ∏ i, C.x i ^ a i := laurentMonomial_coordUnits C a
    rwa [this] at ha
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    have hf0 : f ≠ 0 := by rintro rfl; exact ha.2.1 (by simp)
    refine ⟨⟨a + b, ?_⟩, ⟨-a, ?_⟩, hf0⟩
    · have : f * g / ∏ i, C.x i ^ (a + b) i = (f / ∏ i, C.x i ^ a i) * (g / ∏ i, C.x i ^ b i) := by
        rw [← laurentMonomial_coordUnits, laurentMonomial_add, laurentMonomial_coordUnits, laurentMonomial_coordUnits]; field_simp
      rw [this]; exact isUnitIn_mul ha hb
    · have : f⁻¹ / ∏ i, C.x i ^ (-a) i = (f / ∏ i, C.x i ^ a i)⁻¹ := by
        rw [← laurentMonomial_coordUnits, show -a = 0 - a by simp]
        have h := laurentMonomial_add (coordUnits C) (0 - a) a
        rw [sub_add_cancel] at h
        have h0 : laurentMonomial (coordUnits C) 0 = 1 := by simp [laurentMonomial]
        have hM : laurentMonomial (coordUnits C) (0 - a) = (laurentMonomial (coordUnits C) a)⁻¹ := by
          rw [h0] at h; exact eq_inv_of_mul_eq_one_left h.symm
        rw [hM, laurentMonomial_coordUnits]; field_simp
      rw [this]; exact isUnitIn_inv ha
  · intro σ τ hτ hK f ⟨a, ha⟩
    have hf : f = (f / ∏ i, C.x i ^ a i) * ∏ i, C.x i ^ a i := (div_mul_cancel₀ f (hP0 a)).symm
    rw [hf]
    exact mapsToUnitMultiple_mul (mapsToUnitMultiple_of_isUnitIn hτ hK.1 ha)
      (mapsToUnitMultiple_prod _ _ fun i _ => mapsToUnitMultiple_zpow (C.x_ne i) (hK.2 i) (a i))

end Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
