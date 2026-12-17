import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {S T : Set K}

theorem mem_spanIn_of_mem {x : K} (h : x ∈ S) : x ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span h

theorem zero_mem_spanIn : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S := (Submodule.span R S).zero_mem

theorem add_mem_spanIn {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) : x + y ∈ Desingularization.LogRegularModels.spanIn R S :=
  (Submodule.span R S).add_mem hx hy

theorem sub_mem_spanIn {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) : x - y ∈ Desingularization.LogRegularModels.spanIn R S :=
  (Submodule.span R S).sub_mem hx hy

theorem mul_mem_spanIn_left {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) : r * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have h := (Submodule.span R S).smul_mem (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using h

theorem mul_mem_spanIn_right {r x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hr : r ∈ R) : x * r ∈ Desingularization.LogRegularModels.spanIn R S := by
  rw [mul_comm]
  exact mul_mem_spanIn_left hr hx

theorem sum_mem_spanIn {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ Desingularization.LogRegularModels.spanIn R S) :
    ∑ i ∈ s, f i ∈ Desingularization.LogRegularModels.spanIn R S := (Submodule.span R S).sum_mem h

theorem spanIn_subset_of_subset_spanIn (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := fun _ hx =>
  (Submodule.span_le (p := Submodule.span R T)).mpr h hx

theorem spanIn_mono (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := fun _ hx => Submodule.span_mono h hx

end

def lowDegreeCoeffs {σ : Type} (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {g | ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

theorem coeff_mul_mem_spanIn {σ : Type} {R : Subalgebra k K} {S : Set K} (F G : MvPowerSeries σ K) (d : σ →₀ ℕ)
    (hF : HasCoeffsIn (R : Set K) F) (hG : ∀ d' ≤ d, coeff d' G ∈ Desingularization.LogRegularModels.spanIn R S) : coeff d (F * G) ∈ Desingularization.LogRegularModels.spanIn R S := by
  classical
  rw [coeff_mul]
  refine sum_mem_spanIn _ _ (fun p hp => mul_mem_spanIn_left (hF _) (hG _ ?_))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  exact le_add_self

theorem coeff_mem_spanIn_coeffs_of_mem_spanIn {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {f : K} (hf : f ∈ Desingularization.LogRegularModels.spanIn R T) :
    ∀ d, coeff d (τ f) ∈ Desingularization.LogRegularModels.spanIn R {g | ∃ t ∈ T, ∃ d' ≤ d, g = coeff d' (τ t)} := by
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d; exact mem_spanIn_of_mem ⟨x, hx, d, le_rfl, rfl⟩
  | zero => intro d; simp only [map_zero]; exact zero_mem_spanIn
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact add_mem_spanIn (hx d) (hy d)
  | smul a x _ hx =>
    intro d
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    refine coeff_mul_mem_spanIn _ _ d (hR _ a.2) (fun d' hd' => ?_)
    exact spanIn_mono (by rintro g ⟨t, ht, d'', h1, h2⟩; exact ⟨t, ht, d'', h1.trans hd', h2⟩) (hx d')

theorem coeff_mem_spanIn_lowDegreeCoeffs {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {f : K} (hf : f ∈ Desingularization.LogRegularModels.spanIn R T) {n : ℕ}
    {d : σ →₀ ℕ} (hd : Finsupp.degree d ≤ n) : coeff d (τ f) ∈ Desingularization.LogRegularModels.spanIn R (lowDegreeCoeffs τ T n) :=
  spanIn_mono (by
    rintro g ⟨t, ht, d', h1, h2⟩
    exact ⟨t, ht, d', (Finsupp.degree_mono h1).trans hd, h2⟩) (coeff_mem_spanIn_coeffs_of_mem_spanIn τ hR hf d)

theorem lowDegreeCoeffs_spanIn_subset {σ : Type} {R : Subalgebra k K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {n : ℕ} :
    lowDegreeCoeffs τ (Desingularization.LogRegularModels.spanIn R T) n ⊆ Desingularization.LogRegularModels.spanIn R (lowDegreeCoeffs τ T n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩
  exact coeff_mem_spanIn_lowDegreeCoeffs τ hR hf hd

theorem degree_lt_of_le_of_ne {σ : Type} {a b : σ →₀ ℕ} (h : a ≤ b) (hne : a ≠ b) :
    Finsupp.degree a < Finsupp.degree b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [map_add]
  have hc : c ≠ 0 := by rintro rfl; simp at hne
  have : Finsupp.degree c ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  omega

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem (fun p _ => R.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_one {σ : Type} {R : Subalgebra k K} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  exacts [R.one_mem, R.zero_mem]

theorem hasCoeffsIn_pow {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (m : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ m ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

end Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
