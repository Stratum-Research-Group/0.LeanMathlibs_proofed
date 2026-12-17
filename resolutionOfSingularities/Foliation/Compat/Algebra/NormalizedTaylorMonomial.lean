import Foliation.Compat.Algebra.LogOrderGlobalBound
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem hasCoeffsIn_mul {R : Subalgebra k K} {σ : Type} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF p.1) (hG p.2)
theorem hasCoeffsIn_add {R : Subalgebra k K} {σ : Type} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact Subalgebra.add_mem _ (hF d) (hG d)
theorem hasCoeffsIn_one {R : Subalgebra k K} {σ : Type} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _
theorem hasCoeffsIn_X {R : Subalgebra k K} {σ : Type} (s : σ) : HasCoeffsIn (R : Set K) (X s : MvPowerSeries σ K) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _
theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  show ((∏ i, e i ^ (a + b) i : Kˣ) : K) = ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, e i ^ b i : Kˣ) : K)
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  simp only [Pi.add_apply, zpow_add]
theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by
  show ((∏ i, e i ^ (0 : Fin r → ℤ) i : Kˣ) : K) = 1
  simp
theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  show ((∏ i, e i ^ a i : Kˣ) : K) ≠ 0
  exact Units.ne_zero _
theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  have hp : (∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j) = e i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  show ((∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j : Kˣ) : K) = e i
  rw [hp]
noncomputable def normalizedTaylorMonomial {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    MvPowerSeries σ K := C ((LogCharts.laurentMonomial e a)⁻¹) * τ (LogCharts.laurentMonomial e a)
theorem normalizedTaylorMonomial_add {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    normalizedTaylorMonomial τ e (a + b) = normalizedTaylorMonomial τ e a * normalizedTaylorMonomial τ e b := by
  unfold normalizedTaylorMonomial
  rw [laurentMonomial_add, mul_inv, map_mul, map_mul]
  ring
theorem normalizedTaylorMonomial_zero {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) : normalizedTaylorMonomial τ e 0 = 1 := by
  unfold normalizedTaylorMonomial
  rw [laurentMonomial_zero, inv_one, map_one, map_one, _root_.one_mul]
theorem constantCoeff_normalizedTaylorMonomial {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : constantCoeff (normalizedTaylorMonomial τ e a) = 1 := by
  unfold normalizedTaylorMonomial
  rw [map_mul, MvPowerSeries.constantCoeff_C, h0]
  exact inv_mul_cancel₀ (laurentMonomial_ne_zero e a)
def integralTaylorExponents (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) : AddSubgroup (Fin r → ℤ) where
  carrier := {a | HasCoeffsIn (R : Set K) (normalizedTaylorMonomial τ e a)}
  zero_mem' := by
    show HasCoeffsIn (R : Set K) (normalizedTaylorMonomial τ e 0)
    rw [normalizedTaylorMonomial_zero]; exact hasCoeffsIn_one
  add_mem' := by
    intro a b ha hb
    show HasCoeffsIn (R : Set K) (normalizedTaylorMonomial τ e (a + b))
    rw [normalizedTaylorMonomial_add]; exact hasCoeffsIn_mul ha hb
  neg_mem' := by
    intro a ha
    show HasCoeffsIn (R : Set K) (normalizedTaylorMonomial τ e (-a))
    have hu : IsUnitIn R (constantCoeff (normalizedTaylorMonomial τ e a)) := by
      rw [constantCoeff_normalizedTaylorMonomial τ h0]; exact isUnitIn_one
    obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv ha hu
    have h1 : normalizedTaylorMonomial τ e (-a) * normalizedTaylorMonomial τ e a = 1 := by rw [← normalizedTaylorMonomial_add, neg_add_cancel, normalizedTaylorMonomial_zero]
    have : normalizedTaylorMonomial τ e (-a) = (normalizedTaylorMonomial τ e a)⁻¹ := by
      calc normalizedTaylorMonomial τ e (-a) = normalizedTaylorMonomial τ e (-a) * (normalizedTaylorMonomial τ e a * (normalizedTaylorMonomial τ e a)⁻¹) := by rw [hmul, _root_.mul_one]
        _ = (normalizedTaylorMonomial τ e (-a) * normalizedTaylorMonomial τ e a) * (normalizedTaylorMonomial τ e a)⁻¹ := by ring
        _ = (normalizedTaylorMonomial τ e a)⁻¹ := by rw [h1, _root_.one_mul]
    rw [this]; exact hinv
theorem integralTaylorExponents_eq_top (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ)
    (h : ∀ i, Pi.single i 1 ∈ integralTaylorExponents hSA τ h0 R e) : integralTaylorExponents hSA τ h0 R e = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rw [← Finset.univ_sum_single a]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have hs : (Pi.single i (a i) : Fin r → ℤ) = a i • (Pi.single i 1 : Fin r → ℤ) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hs]
  exact AddSubgroup.zsmul_mem _ (h i) _
end Foliation.Compat.Algebra.LogOrder
