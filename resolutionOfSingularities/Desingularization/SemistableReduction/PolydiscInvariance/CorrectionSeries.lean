import Desingularization.SemistableReduction.PolydiscInvariance.NonUnitCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem coeff_rescaleAlgHom_const (τ : SeriesAlgHom k K σ) (c : K) (f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleAlgHom τ (fun _ => c) f) = c ^ Finsupp.degree d * coeff d (τ f) := by
  show coeff d (rescale _ (τ f)) = _
  rw [coeff_rescale, prod_const_pow_eq_pow_degree]

theorem coeff_rescaleSeries_const (τ : K → MvPowerSeries σ K) (c : K) (f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleSeries (fun _ => c) τ f) = c ^ Finsupp.degree d * coeff d (τ f) := by
  show coeff d (rescale _ (τ f)) = _
  rw [coeff_rescale, prod_const_pow_eq_pow_degree]

theorem exists_mem_coeff_apply_div_pow_eq (hA : CoeffSpanProperties k) {q : SeriesAlgHom k K σ} {Rs : Subalgebra k K} {h : K} (hh : h ≠ 0)
    (hq : PreservesCoeffs (rescaleSeries (fun _ => h) q) (Rs : Set K)) (hqh : MapsToUnitMultiple (Rs : Set K) (rescaleSeries (fun _ => h) q) h)
    {r : K} (hr : r ∈ Rs) (N : ℕ) (e : σ →₀ ℕ) :
    ∃ s ∈ Rs, coeff e (q (r / h ^ N)) = s / h ^ (Finsupp.degree e + N) := by
  obtain ⟨U, hU, hU0, hUh⟩ := hqh
  have hUh' : rescaleAlgHom q (fun _ => h) h = C h * U := hUh
  obtain ⟨hi, hii⟩ := hA.coefIn_inv (mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn Rs σ).pow_mem (mem_seriesWithCoeffsIn.mpr hU) N))
    (by rw [map_pow, hU0, one_pow]; exact isUnitIn_one Rs)
  have hC : C ((h ^ N)⁻¹) * C (h ^ N) = (1 : MvPowerSeries σ K) := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hh), map_one]
  have key : rescaleAlgHom q (fun _ => h) (r / h ^ N) =
      C ((h ^ N)⁻¹) * (rescaleAlgHom q (fun _ => h) r * (U ^ N)⁻¹) := by
    have hr' : r = r / h ^ N * h ^ N := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hh)]
    conv_rhs => rw [hr', map_mul, map_pow, hUh', mul_pow, ← map_pow]
    calc rescaleAlgHom q (fun _ => h) (r / h ^ N)
        = C ((h ^ N)⁻¹) * C (h ^ N) * (U ^ N * (U ^ N)⁻¹) * rescaleAlgHom q (fun _ => h) (r / h ^ N) := by
          rw [hC, hii]; ring
      _ = _ := by ring
  have hW : HasCoeffsIn (Rs : Set K) (rescaleAlgHom q (fun _ => h) r * (U ^ N)⁻¹) :=
    mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn Rs σ).mul_mem (mem_seriesWithCoeffsIn.mpr (hq r hr)) (mem_seriesWithCoeffsIn.mpr hi))
  refine ⟨coeff e (rescaleAlgHom q (fun _ => h) r * (U ^ N)⁻¹), hW e, ?_⟩
  have h1 := coeff_rescaleAlgHom_const q h (r / h ^ N) e
  rw [key, coeff_C_mul] at h1
  have hne : h ^ Finsupp.degree e ≠ 0 := pow_ne_zero _ hh
  have h2 : coeff e (rescaleAlgHom q (fun _ => h) r * (U ^ N)⁻¹) = h ^ N * (h ^ Finsupp.degree e * coeff e (q (r / h ^ N))) := by
    rw [← h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh), one_mul]
  rw [pow_add, eq_div_iff (mul_ne_zero hne (pow_ne_zero _ hh)), h2]; ring

theorem pow_degree_mul_coeff_mem_nonUnits (hA : CoeffSpanProperties k) {q : SeriesAlgHom k K σ} {Rs z : Subalgebra k K} {h u u' : K} (hh : h ≠ 0)
    (hq : PreservesCoeffs (rescaleSeries (fun _ => h) q) (Rs : Set K)) (hqh : MapsToUnitMultiple (Rs : Set K) (rescaleSeries (fun _ => h) q) h)
    (hu' : q u' = C u') (hhR : h ∈ Rs) (hRz : Rs ≤ z) (huh : u / h ∈ Desingularization.LogRegularModels.nonUnits z) (hu'h : u' / h ^ 4 ∈ Desingularization.LogRegularModels.nonUnits z)
    {r : K} (hr : r ∈ Rs) (n : ℕ) (hn : n ≠ 0) (e : σ →₀ ℕ) (he : e ≠ 0) :
    u ^ (Finsupp.degree e - 1) * coeff e (q (u' ^ n * r / h ^ (n + 1))) ∈ Desingularization.LogRegularModels.nonUnits z := by
  obtain ⟨s, hs, hse⟩ := exists_mem_coeff_apply_div_pow_eq hA hh hq hqh hr (n + 1) e
  have hq' : q (u' ^ n * r / h ^ (n + 1)) = C (u' ^ n) * q (r / h ^ (n + 1)) := by
    rw [mul_div_assoc, map_mul, map_pow, hu', map_pow]
  rw [hq', coeff_C_mul, hse]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, Finsupp.degree e = f + 1 :=
    ⟨Finsupp.degree e - 1, by have := (Finsupp.degree_eq_zero_iff e).not.mpr he; omega⟩
  rw [hf, Nat.add_sub_cancel]
  have eq : u ^ f * (u' ^ (m + 1) * (s / h ^ (f + 1 + (m + 1 + 1)))) =
      ((u / h) ^ f * (h ^ (3 * m + 1) * s)) * ((u' / h ^ 4) * (u' / h ^ 4) ^ m) := by
    rw [div_pow, div_pow, ← pow_mul]; field_simp; ring
  rw [eq]
  exact mul_mem_nonUnits_of_right (z.mul_mem (z.pow_mem huh.1 f) (z.mul_mem (z.pow_mem (hRz hhR) _) (hRz hs)))
    (mul_mem_nonUnits_of_left hu'h (z.pow_mem hu'h.1 m))

theorem zero_mem_nonUnits (R : Subalgebra k K) : (0 : K) ∈ Desingularization.LogRegularModels.nonUnits R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

open Classical in
noncomputable def correctionSeries (q : K → MvPowerSeries σ K) (u : K) (E : MvPowerSeries σ' K) : MvPowerSeries (σ' ⊕ σ) K :=
  fun d => if (splitMonomial d).2 = 0 then 0 else u ^ (Finsupp.degree (splitMonomial d).2 - 1) * coeff (splitMonomial d).2 (q (coeff (splitMonomial d).1 E))

open Classical in
theorem coeff_correctionSeries (q : K → MvPowerSeries σ K) (u : K) (E : MvPowerSeries σ' K) (d : (σ' ⊕ σ) →₀ ℕ) :
    coeff d (correctionSeries q u E) =
      if (splitMonomial d).2 = 0 then 0 else u ^ (Finsupp.degree (splitMonomial d).2 - 1) * coeff (splitMonomial d).2 (q (coeff (splitMonomial d).1 E)) := rfl

theorem C_mul_correctionSeries_eq {q φ : SeriesAlgHom k K σ} {u : K} (hq : IsDeformation q) (hφ : ∀ f, φ f = rescaleSeries (fun _ => u) q f)
    (E : MvPowerSeries σ' K) :
    C u * correctionSeries q u E = mapCoeffsSwapRingHom (φ : K →+* MvPowerSeries σ K) E - rename (inlEmbedding σ' σ) E := by
  classical
  ext d
  rw [coeff_C_mul, map_sub, coeff_mapCoeffsSwapRingHom, coeff_rename_inlEmbedding, coeff_correctionSeries]
  have hφ' : ∀ y, (φ : K →+* MvPowerSeries σ K) y = φ y := fun _ => rfl
  rw [hφ', hφ, coeff_rescaleSeries_const]
  split_ifs with h
  · rw [h, map_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hq]; ring
  · have h1 : Finsupp.degree (splitMonomial d).2 ≠ 0 := (Finsupp.degree_eq_zero_iff _).not.mpr h
    rw [sub_zero, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h1)]

theorem pow_mul_div_pow_succ_mem_nonUnits {Rs z : Subalgebra k K} {h u' : K} (hh : h ≠ 0) (hhR : h ∈ Rs) (hRz : Rs ≤ z)
    (hu'h : u' / h ^ 4 ∈ Desingularization.LogRegularModels.nonUnits z) {r : K} (hr : r ∈ Rs) (n : ℕ) (hn : n ≠ 0) :
    u' ^ n * r / h ^ (n + 1) ∈ Desingularization.LogRegularModels.nonUnits z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have eq : u' ^ (m + 1) * r / h ^ (m + 1 + 1) = ((u' / h ^ 4) * (u' / h ^ 4) ^ m) * (h ^ (3 * m + 2) * r) := by
    rw [div_pow, ← pow_mul]; field_simp; ring
  rw [eq]
  exact mul_mem_nonUnits_of_left (mul_mem_nonUnits_of_left hu'h (z.pow_mem hu'h.1 m)) (z.mul_mem (z.pow_mem (hRz hhR) _) (hRz hr))

theorem hasCoeffsIn_nonUnits_correctionSeries (hA : CoeffSpanProperties k) {q : SeriesAlgHom k K σ} {Rs z : Subalgebra k K} {h u u' : K} (hh : h ≠ 0)
    (hqk : PreservesCoeffs (rescaleSeries (fun _ => h) q) (Rs : Set K)) (hqh : MapsToUnitMultiple (Rs : Set K) (rescaleSeries (fun _ => h) q) h)
    (hu' : q u' = C u') (hhR : h ∈ Rs) (hRz : Rs ≤ z) (huh : u / h ∈ Desingularization.LogRegularModels.nonUnits z) (hu'h : u' / h ^ 4 ∈ Desingularization.LogRegularModels.nonUnits z)
    {E : MvPowerSeries σ' K} (hE0 : constantCoeff E = 0)
    (hE : ∀ a, a ≠ 0 → ∃ r ∈ Rs, coeff a E = u' ^ Finsupp.degree a * r / h ^ (Finsupp.degree a + 1)) :
    HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (correctionSeries q u E) := by
  intro d
  rw [coeff_correctionSeries]
  split_ifs with h2
  · exact zero_mem_nonUnits z
  · by_cases h1 : (splitMonomial d).1 = 0
    · rw [h1, coeff_zero_eq_constantCoeff_apply, hE0, map_zero, map_zero, mul_zero]; exact zero_mem_nonUnits z
    · obtain ⟨r, hr, hra⟩ := hE _ h1
      rw [hra]
      exact pow_degree_mul_coeff_mem_nonUnits hA hh hqk hqh hu' hhR hRz huh hu'h hr _ ((Finsupp.degree_eq_zero_iff _).not.mpr h1) _ h2

end Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
