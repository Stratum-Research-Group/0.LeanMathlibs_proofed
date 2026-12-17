import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.CompExpand
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [LogCharts.laurentMonomial]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  simp only [laurentMonomial_eq_prod, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => zpow_add₀ (Units.ne_zero _) _ _)

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    LogCharts.laurentMonomial e (a - b) = LogCharts.laurentMonomial e a / LogCharts.laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) :
    LogCharts.laurentMonomial e (n • a) = LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [laurentMonomial_eq_prod]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  rw [laurentMonomial_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem exists_eq_sub_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (v : Fin r → ℤ) :
    ∃ a ∈ Q, ∃ b ∈ Q, v = a - b := by
  have hv : v ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [h]; trivial
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', Q.add_mem ha ha', b + b', Q.add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

theorem laurentMonomial_mem_monomials_of_rad_eq (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (a₀ : Fin r → ℤ) (hQR : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ R) (hπ : π R ⊆ R)
    (hb : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) (hrad : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {LogCharts.laurentMonomial e a₀}) :
    ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ Desingularization.LogRegularModels.monomials π R := by
  intro a ha
  refine ⟨hQR a ha, laurentMonomial_ne_zero e a, ?_⟩
  intro f hf
  have h1 : f ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at h1
  obtain ⟨hfR, m, hm⟩ := h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  obtain ⟨n, hn⟩ := hb a ha
  refine ⟨hfR, m * n, Submodule.mem_span_singleton.2
    ⟨⟨(c : K) ^ n * LogCharts.laurentMonomial e (n • a₀ - a), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ c.2 _) (hQR _ hn)⟩, ?_⟩⟩
  rw [pow_mul, ← hc, Subalgebra.smul_def, Subalgebra.smul_def]
  show (c : K) ^ n * LogCharts.laurentMonomial e (n • a₀ - a) * LogCharts.laurentMonomial e a = ((c : K) * LogCharts.laurentMonomial e a₀) ^ n
  rw [laurentMonomial_sub, mul_assoc, div_mul_cancel₀ _ (laurentMonomial_ne_zero e a), laurentMonomial_nsmul, mul_pow]

section
variable {σ : Type}

theorem mapsToUnitMultiple_one {S : Subalgebra k K} (τ : SeriesAlgHom k K σ) : MapsToUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs <;> simp [one_mem S, zero_mem S], by simp, by simp⟩

theorem mapsToUnitMultiple_mul {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m m' : K} (h : MapsToUnitMultiple (S : Set K) τ m)
    (h' : MapsToUnitMultiple (S : Set K) τ m') : MapsToUnitMultiple (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', ?_, by rw [map_mul, hu1, hu1', mul_one], ?_⟩
  · rw [FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring]
    exact Subring.mul_mem _ ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring S _).1 hu) ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring S _).1 hu')
  · rw [map_mul, hτ, hτ', map_mul]
    ring

theorem mapsToUnitMultiple_inv {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (hm : m ≠ 0) (h : MapsToUnitMultiple (S : Set K) τ m) :
    MapsToUnitMultiple (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : Desingularization.LogRegularModels.IsUnitIn S (constantCoeff u) := by
    rw [hu1]; exact ⟨one_mem S, one_ne_zero, by rw [inv_one]; exact one_mem S⟩
  obtain ⟨hinv, hmul⟩ := FlattenSeries.hasCoeffsIn_inv_of_isUnit hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    have h2 : τ m * (C m⁻¹ * u⁻¹) = 1 := by
      rw [hτ, show C m * u * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * (τ m * (C m⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = C m⁻¹ * u⁻¹ := by rw [← mul_assoc, h1, one_mul]

theorem mapsToUnitMultiple_zpow {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (hm : m ≠ 0) (h : MapsToUnitMultiple (S : Set K) τ m) :
    ∀ n : ℤ, MapsToUnitMultiple (S : Set K) τ (m ^ n) := by
  have hnat : ∀ n : ℕ, MapsToUnitMultiple (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact mapsToUnitMultiple_one τ
    | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul ih h
  intro n
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n => rw [zpow_negSucc]; exact mapsToUnitMultiple_inv (pow_ne_zero _ hm) (hnat _)

theorem mapsToUnitMultiple_laurentMonomial {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {r : ℕ} (e : Fin r → Kˣ)
    (he : ∀ i, MapsToUnitMultiple (S : Set K) τ (e i)) (a : Fin r → ℤ) : MapsToUnitMultiple (S : Set K) τ (LogCharts.laurentMonomial e a) := by
  rw [laurentMonomial_eq_prod]
  exact Finset.prod_induction _ (fun m => MapsToUnitMultiple (S : Set K) τ m) (fun _ _ h h' => mapsToUnitMultiple_mul h h')
    (mapsToUnitMultiple_one τ) (fun i _ => mapsToUnitMultiple_zpow (Units.ne_zero _) (he i) _)

theorem mapsToUnitMultiple_of_isUnit {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} (hτ : IsDeformation τ) (hk : PreservesCoeffs τ (S : Set K)) {u : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn S u) : MapsToUnitMultiple (S : Set K) τ u := by
  refine ⟨C u⁻¹ * τ u, fun d => ?_, ?_, ?_⟩
  · rw [coeff_C_mul]
    exact Subalgebra.mul_mem _ hu.2.2 (hk u hu.1 d)
  · rw [map_mul, constantCoeff_C, hτ u, inv_mul_cancel₀ hu.2.1]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu.2.1, map_one, one_mul]

theorem mapsToUnitMultiple_of_eq_mul_one_add_X {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f : K} (j : σ) (h : τ f = C f * (1 + C 1 * X j)) :
    MapsToUnitMultiple (S : Set K) τ f := by
  refine ⟨1 + C 1 * X j, fun d => ?_, ?_, h⟩
  · classical
    rw [map_one, one_mul, map_add, coeff_one, coeff_X]
    split_ifs <;> simp [one_mem S, zero_mem S, add_mem (one_mem S) (one_mem S)]
  · simp

end

end Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
