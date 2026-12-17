import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {R : Subalgebra vk.integer K} {S T : Set K}
theorem mem_span_of_mem {x : K} (h : x ∈ S) : x ∈ span R S := Submodule.subset_span h
theorem zero_mem_span : (0 : K) ∈ span R S := (Submodule.span R S).zero_mem
theorem add_mem_span {x y : K} (hx : x ∈ span R S) (hy : y ∈ span R S) : x + y ∈ span R S :=
  (Submodule.span R S).add_mem hx hy
theorem sub_mem_span {x y : K} (hx : x ∈ span R S) (hy : y ∈ span R S) : x - y ∈ span R S :=
  (Submodule.span R S).sub_mem hx hy
theorem mul_mem_span_left {r x : K} (hr : r ∈ R) (hx : x ∈ span R S) : r * x ∈ span R S := by
  have h := (Submodule.span R S).smul_mem (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using h
theorem mul_mem_span_right {r x : K} (hx : x ∈ span R S) (hr : r ∈ R) : x * r ∈ span R S := by
  rw [mul_comm]; exact mul_mem_span_left hr hx
theorem sum_mem_span {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ span R S) :
    ∑ i ∈ s, f i ∈ span R S := (Submodule.span R S).sum_mem h
theorem span_subset_of_subset_span (h : S ⊆ span R T) : span R S ⊆ span R T := fun _ hx =>
  (Submodule.span_le (p := Submodule.span R T)).mpr h hx
theorem span_mono (h : S ⊆ T) : span R S ⊆ span R T := fun _ hx => Submodule.span_mono h hx
end

def lowDegreeCoeffs {σ : Type} (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {g | ∃ f ∈ I, ∃ d, Finsupp.degree d ≤ n ∧ g = coeff d (τ f)}

theorem coeff_mul_mem_span {σ : Type} {R : Subalgebra vk.integer K} {S : Set K} (F G : MvPowerSeries σ K) (d : σ →₀ ℕ)
    (hF : HasCoeffsIn (R : Set K) F) (hG : ∀ d' ≤ d, coeff d' G ∈ span R S) : coeff d (F * G) ∈ span R S := by
  classical
  rw [coeff_mul]
  refine sum_mem_span _ _ (fun p hp => mul_mem_span_left (hF _) (hG _ ?_))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]; exact le_add_self

theorem coeff_mem_span_coeff_of_mem_span {σ : Type} {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {f : K} (hf : f ∈ span R T) :
    ∀ d, coeff d (τ f) ∈ span R {g | ∃ t ∈ T, ∃ d' ≤ d, g = coeff d' (τ t)} := by
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d; exact mem_span_of_mem ⟨x, hx, d, le_rfl, rfl⟩
  | zero => intro d; simp only [map_zero]; exact zero_mem_span
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact add_mem_span (hx d) (hy d)
  | smul a x _ hx =>
    intro d
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    refine coeff_mul_mem_span _ _ d (hR _ a.2) (fun d' hd' => ?_)
    exact span_mono (by rintro g ⟨t, ht, d'', h1, h2⟩; exact ⟨t, ht, d'', h1.trans hd', h2⟩) (hx d')

theorem coeff_mem_span_lowDegreeCoeffs {σ : Type} {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {f : K} (hf : f ∈ span R T) {n : ℕ}
    {d : σ →₀ ℕ} (hd : Finsupp.degree d ≤ n) : coeff d (τ f) ∈ span R (lowDegreeCoeffs τ T n) :=
  span_mono (by rintro g ⟨t, ht, d', h1, h2⟩; exact ⟨t, ht, d', (Finsupp.degree_mono h1).trans hd, h2⟩) (coeff_mem_span_coeff_of_mem_span τ hR hf d)

theorem lowDegreeCoeffs_span_subset {σ : Type} {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} {n : ℕ} :
    lowDegreeCoeffs τ (span R T) n ⊆ span R (lowDegreeCoeffs τ T n) := by
  rintro _ ⟨f, hf, d, hd, rfl⟩; exact coeff_mem_span_lowDegreeCoeffs τ hR hf hd

theorem degree_lt_of_le_of_ne {σ : Type} {a b : σ →₀ ℕ} (h : a ≤ b) (hne : a ≠ b) :
    Finsupp.degree a < Finsupp.degree b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [map_add]
  have hc : c ≠ 0 := by rintro rfl; simp at hne
  have : Finsupp.degree c ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
  omega

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d; rw [coeff_mul]
  exact R.sum_mem (fun p _ => R.mul_mem (hF _) (hG _))
theorem hasCoeffsIn_one {σ : Type} {R : Subalgebra vk.integer K} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_one]; split_ifs; exacts [R.one_mem, R.zero_mem]
theorem hasCoeffsIn_pow {σ : Type} {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (m : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one
  | succ m ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
