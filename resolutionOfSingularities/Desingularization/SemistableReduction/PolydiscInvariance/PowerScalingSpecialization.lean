import Desingularization.SemistableReduction.PolydiscInvariance.WeightedBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

def seriesWithCoeffsIn (R : Subalgebra k K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (R : Set K) F}
  mul_mem' := by
    classical
    intro F G hF hG d
    show coeff d (F * G) ∈ R
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun e _ => Subalgebra.mul_mem _ (hF _) (hG _)
  add_mem' := by
    intro F G hF hG d
    show coeff d (F + G) ∈ R
    rw [map_add]; exact R.add_mem (hF d) (hG d)
  algebraMap_mem' := by
    classical
    intro c d
    show coeff d (algebraMap k (MvPowerSeries σ K) c) ∈ R
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact R.algebraMap_mem c
    · exact R.zero_mem

theorem mem_seriesWithCoeffsIn {R : Subalgebra k K} {F : MvPowerSeries σ K} : F ∈ seriesWithCoeffsIn R σ ↔ HasCoeffsIn (R : Set K) F := Iff.rfl

theorem hasCoeffsIn_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_C]; split_ifs
  · exact ha
  · exact R.zero_mem

def localizationAway (z : Subalgebra k K) (p : K) (hp : p ∈ z) : Subalgebra k K where
  carrier := {g | ∃ n : ℕ, p ^ n * g ∈ z}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by have := z.mul_mem hm hn; convert this using 1; ring⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have h1 := z.mul_mem (z.pow_mem hp n) hm
    have h2 := z.mul_mem (z.pow_mem hp m) hn
    convert z.add_mem h1 h2 using 1; ring
  algebraMap_mem' := fun c => ⟨0, by simpa using z.algebraMap_mem c⟩

theorem le_localizationAway (z : Subalgebra k K) (p : K) (hp : p ∈ z) : z ≤ localizationAway z p hp :=
  fun g hg => ⟨0, by simpa using hg⟩

theorem inv_mem_localizationAway {z : Subalgebra k K} {p b : K} (hp : p ∈ z) (hb : b ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) z) :
    b⁻¹ ∈ localizationAway z p hp := by
  obtain ⟨_, hb0, hsub⟩ := hb
  have hpp : p ∈ Cubes.principalIdeal p z := Submodule.subset_span (Set.mem_singleton p)
  obtain ⟨_, n, hn⟩ := hsub hpp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn
  refine ⟨n, ?_⟩
  have : (c : K) * b = p ^ n := hc
  rw [← this, mul_assoc, mul_inv_cancel₀ hb0, mul_one]; exact c.2

theorem coeff_eq_inv_mul_coeff_of_eq_C_mul {τ : K → MvPowerSeries σ K} {b : K} {U : MvPowerSeries σ K} (hb : b ≠ 0)
    (h : τ b = C b * U) (d : σ →₀ ℕ) : coeff d U = b⁻¹ * coeff d (τ b) := by
  rw [h, coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem preservesCoeffsDescendsToSpecialization (hA : CoeffSpanProperties k) : PreservesCoeffsDescendsToSpecialization k := by
  intro K _ _ σ τ S z ξ p _ _ _ hzξ hpz _ hsat hden hmono hkeep hscal
  have hS : ∀ f ∈ S, HasCoeffsIn ((localizationAway z p hpz : Subalgebra k K) : Set K) (τ f) := fun f hf d => hden f hf d
  have keepz : PreservesCoeffs τ (z : Set K) := by
    intro f hf d
    obtain ⟨b, hbS, hbM, hfb⟩ := hmono f hf
    obtain ⟨U, _, hU0, hτb⟩ := hscal b hbM
    have hb0 : b ≠ 0 := hbM.2.1
    have hUZ : HasCoeffsIn ((localizationAway z p hpz : Subalgebra k K) : Set K) U := fun e => by
      rw [coeff_eq_inv_mul_coeff_of_eq_C_mul hb0 hτb e]; exact (localizationAway z p hpz).mul_mem (inv_mem_localizationAway hpz hbM) (hS b hbS e)
    have hUi := hA.coefIn_inv hUZ (by rw [hU0]; exact isUnitIn_one _)
    have hCb : C b * C b⁻¹ = (1 : MvPowerSeries σ K) := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
    have key : τ f = τ (f * b) * U⁻¹ * C b⁻¹ := by
      rw [map_mul, hτb]
      calc τ f = τ f * (C b * C b⁻¹) * (U * U⁻¹) := by rw [hCb, hUi.2]; ring
        _ = _ := by ring
    have hmem : coeff d (τ f) ∈ localizationAway z p hpz := by
      rw [key]
      exact mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn _ σ).mul_mem ((seriesWithCoeffsIn _ σ).mul_mem (mem_seriesWithCoeffsIn.mpr (hS _ hfb))
        (mem_seriesWithCoeffsIn.mpr hUi.1)) (mem_seriesWithCoeffsIn.mpr (hasCoeffsIn_C (inv_mem_localizationAway hpz hbM)))) d
    obtain ⟨n, hn⟩ := hmem
    exact hsat _ (hkeep f (hzξ hf) d) n hn
  refine ⟨keepz, fun b hbM => ?_⟩
  obtain ⟨U, hU, hU0, hτb⟩ := hscal b hbM
  refine ⟨U, fun e => ?_, hU0, hτb⟩
  have hmem : coeff e U ∈ localizationAway z p hpz := by
    rw [coeff_eq_inv_mul_coeff_of_eq_C_mul hbM.2.1 hτb e]
    exact (localizationAway z p hpz).mul_mem (inv_mem_localizationAway hpz hbM) (le_localizationAway _ _ _ (keepz b hbM.1 e))
  obtain ⟨n, hn⟩ := hmem
  exact hsat _ (hU e) n hn

theorem prod_const_pow_eq_pow_degree (c : K) (d : σ →₀ ℕ) : (d.prod fun _ m => c ^ m) = c ^ Finsupp.degree d := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

noncomputable def rescaleAlgHom (τ : SeriesAlgHom k K σ) (v : σ → K) : SeriesAlgHom k K σ :=
  { (rescale v).comp (τ : K →+* MvPowerSeries σ K) with
    commutes' := fun c => by
      classical
      show rescale v (τ (algebraMap k K c)) = algebraMap k (MvPowerSeries σ K) c
      rw [τ.commutes, MvPowerSeries.algebraMap_apply]
      ext d
      rw [coeff_rescale, coeff_C]
      split_ifs with h
      · subst h; simp
      · simp }

theorem rescaleAlgHom_apply (τ : SeriesAlgHom k K σ) (v : σ → K) (f : K) : rescaleAlgHom τ v f = rescaleSeries v τ f := rfl

theorem coeff_rescaleAlgHom_pow (τ : SeriesAlgHom k K σ) (p : K) (M : ℕ) (f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleAlgHom τ (fun _ => p ^ M) f) = p ^ (M * Finsupp.degree d) * coeff d (τ f) := by
  show coeff d (rescale _ (τ f)) = _
  rw [coeff_rescale, prod_const_pow_eq_pow_degree, ← pow_mul]

end Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization
