import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralReparametrization
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.UnitMultipleMaps
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem mapsToUnitMultiple_one (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) : MapsToUnitMultiple (R : Set K) τ 1 :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem, by simp, by simp⟩

theorem mapsToUnitMultiple_mul (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) {m m' : K} (h : MapsToUnitMultiple (R : Set K) τ m)
    (h' : MapsToUnitMultiple (R : Set K) τ m') : MapsToUnitMultiple (R : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, he⟩ := h
  obtain ⟨u', hu', hu1', he'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul R hu hu', by rw [map_mul, hu1, hu1', one_mul], ?_⟩
  rw [map_mul, he, he', map_mul]; ring

theorem mapsToUnitMultiple_inv (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) {m : K} (hm : m ≠ 0)
    (h : MapsToUnitMultiple (R : Set K) τ m) : MapsToUnitMultiple (R : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, he⟩ := h
  have hG : u * (τ m⁻¹ * C m) = 1 := by
    calc u * (τ m⁻¹ * C m) = (C m * u) * τ m⁻¹ := by ring
      _ = 1 := by rw [← he, ← map_mul, mul_inv_cancel₀ hm, map_one]
  refine ⟨τ m⁻¹ * C m, hasCoeffsIn_of_mul_eq_one R hu (by rw [hu1, inv_one]; exact R.one_mem) hG, ?_, ?_⟩
  · have := congrArg constantCoeff hG
    rw [map_mul, hu1, one_mul, map_one] at this
    exact this
  · rw [← mul_assoc, mul_comm (C m⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, mul_one]

theorem mapsToUnitMultiple_pow (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) {m : K} (h : MapsToUnitMultiple (R : Set K) τ m) (n : ℕ) :
    MapsToUnitMultiple (R : Set K) τ (m ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact mapsToUnitMultiple_one R τ
  | succ n ih => rw [pow_succ]; exact mapsToUnitMultiple_mul R τ ih h

theorem mapsToUnitMultiple_zpow (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) {m : K} (hm : m ≠ 0) (h : MapsToUnitMultiple (R : Set K) τ m)
    (n : ℤ) : MapsToUnitMultiple (R : Set K) τ (m ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact mapsToUnitMultiple_pow R τ h n
  | negSucc n => rw [zpow_negSucc]; exact mapsToUnitMultiple_inv R τ (pow_ne_zero _ hm) (mapsToUnitMultiple_pow R τ h _)

theorem mapsToUnitMultiple_prod (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, MapsToUnitMultiple (R : Set K) τ (f i)) : MapsToUnitMultiple (R : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact mapsToUnitMultiple_one R τ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mapsToUnitMultiple_mul R τ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mapsToUnitMultiple_mono {R R' : Subalgebra k K} (hR : R ≤ R') {τ : SeriesAlgHom k K σ} {m : K}
    (h : MapsToUnitMultiple (R : Set K) τ m) : MapsToUnitMultiple (R' : Set K) τ m := by
  obtain ⟨u, hu, hu1, he⟩ := h
  exact ⟨u, hasCoeffsIn_mono hR hu, hu1, he⟩

theorem hasCoeffsIn_apply_inv_of_inv_mem (R : Subalgebra k K) (τ : SeriesAlgHom k K σ) (hM : IsDeformation τ) {h : K} (h0 : h ≠ 0)
    (hi : h⁻¹ ∈ R) (hc : HasCoeffsIn (R : Set K) (τ h)) : HasCoeffsIn (R : Set K) (τ h⁻¹) := by
  refine hasCoeffsIn_of_mul_eq_one R hc (by rw [hM h]; exact hi) ?_
  rw [← map_mul, mul_inv_cancel₀ h0, map_one]

def imageCoeffSubalgebra (B : Subalgebra k K) (τ : SeriesAlgHom k K σ) : Subalgebra k K where
  carrier := {f | HasCoeffsIn (B : Set K) (τ f)}
  mul_mem' {a b} ha hb := by
    change HasCoeffsIn (B : Set K) (τ (a * b)); rw [map_mul]; exact hasCoeffsIn_mul B ha hb
  add_mem' {a b} ha hb := by
    change HasCoeffsIn (B : Set K) (τ (a + b)); rw [map_add]; intro d; rw [map_add]; exact B.add_mem (ha d) (hb d)
  algebraMap_mem' c := by
    change HasCoeffsIn (B : Set K) (τ (algebraMap k K c))
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    exact hasCoeffsIn_C B (B.algebraMap_mem c)

end Desingularization.SemistableReduction.CubeTranslations.UnitMultipleMaps
