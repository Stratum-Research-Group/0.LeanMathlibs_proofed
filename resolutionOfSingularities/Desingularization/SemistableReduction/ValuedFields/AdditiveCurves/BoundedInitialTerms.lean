import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NullStrictCriteria
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

variable (v) in
def bound (ρ : ℝ≥0) (f : PowerSeries K) (B : ℝ≥0) : Prop := ∀ m, weight v ρ f m ≤ B

theorem isBounded_mono {ρ : ℝ≥0} {f : PowerSeries K} {A B : ℝ≥0} (h : bound v ρ f A) (hAB : A ≤ B) :
    bound v ρ f B := fun m => (h m).trans hAB

theorem isBounded_zero (ρ B : ℝ≥0) : bound v ρ (0 : PowerSeries K) B := fun m => by simp [weight]

theorem isBounded_add {ρ : ℝ≥0} {f g : PowerSeries K} {B : ℝ≥0} (hf : bound v ρ f B) (hg : bound v ρ g B) :
    bound v ρ (f + g) B := fun m => (weight_add_le ρ f g m).trans (max_le (hf m) (hg m))

theorem isBounded_neg {ρ : ℝ≥0} {f : PowerSeries K} {B : ℝ≥0} (hf : bound v ρ f B) : bound v ρ (-f) B :=
  fun m => by simpa [weight, v.map_neg] using hf m

theorem isBounded_mul {ρ : ℝ≥0} {f g : PowerSeries K} {A B : ℝ≥0} (hf : bound v ρ f A) (hg : bound v ρ g B) :
    bound v ρ (f * g) (A * B) := fun m =>
  weight_mul_le ρ f g m _ (fun p _ => mul_le_mul (hf _) (hg _) zero_le zero_le)

theorem isBounded_sum {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K) {B : ℝ≥0}
    (h : ∀ i ∈ s, bound v ρ (f i) B) : bound v ρ (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBounded_zero ρ B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBounded_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem isBounded_prod {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K) (B : ι → ℝ≥0)
    (h : ∀ i ∈ s, bound v ρ (f i) (B i)) : bound v ρ (∏ i ∈ s, f i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m; simp only [Finset.prod_empty, weight, coeff_one]
    split_ifs <;> simp_all
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isBounded_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem isBounded_C {ρ : ℝ≥0} (a : K) : bound v ρ (C a) (v a) := by
  intro m; simp only [weight, coeff_C]; split_ifs with h <;> simp [h]

theorem isBounded_det {n : ℕ} {ρ : ℝ≥0} (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (B : Fin n → ℝ≥0)
    (h : ∀ i j, bound v ρ (M i j) (B i)) : bound v ρ M.det (∏ i, B i) := by
  rw [Matrix.det_apply]
  refine isBounded_sum _ _ (fun σ _ => ?_)
  have hp : bound v ρ (∏ i, M (σ i) i) (∏ i, B i) := by
    have := isBounded_prod Finset.univ (fun i => M (σ i) i) (fun i => B (σ i)) (fun i _ => h _ _)
    rwa [Equiv.prod_comp σ B] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact isBounded_neg hp

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

def initialIdeal (v : Valuation K ℝ≥0) (ρ s : ℝ≥0) (f : PowerSeries K) : Prop := coeff 0 f = 0 ∧ bound v ρ f s

theorem initialTerm_add {ρ s : ℝ≥0} {f g : PowerSeries K} (hf : initialIdeal v ρ s f) (hg : initialIdeal v ρ s g) :
    initialIdeal v ρ s (f + g) := ⟨by rw [map_add, hf.1, hg.1, add_zero], isBounded_add hf.2 hg.2⟩

theorem initialTerm_mul {ρ s : ℝ≥0} {x e : PowerSeries K} (hx : bound v ρ x 1) (he : initialIdeal v ρ s e) :
    initialIdeal v ρ s (x * e) := ⟨by simp [coeff_mul, he.1], by simpa using isBounded_mul hx he.2⟩

theorem initialTerm_prod {ι : Type*} (t : Finset ι) {ρ s : ℝ≥0} (δ e : ι → PowerSeries K)
    (hδ : ∀ i ∈ t, bound v ρ (δ i) 1) (hx : ∀ i ∈ t, bound v ρ (δ i + e i) 1)
    (he : ∀ i ∈ t, initialIdeal v ρ s (e i)) :
    initialIdeal v ρ s (∏ i ∈ t, (δ i + e i) - ∏ i ∈ t, δ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self]; exact ⟨by simp, isBounded_zero ρ s⟩
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => hδ i (by simp [hi])) (fun i hi => hx i (by simp [hi]))
      (fun i hi => he i (by simp [hi]))
    have h2 : bound v ρ (∏ i ∈ t, δ i) 1 := by
      simpa using isBounded_prod t δ (fun _ => 1) (fun i hi => hδ i (by simp [hi]))
    have := initialTerm_add (initialTerm_mul (hx a (by simp)) h1) (initialTerm_mul h2 (he a (by simp)))
    convert this using 1; ring

theorem det_near_one {n : ℕ} {ρ s : ℝ≥0} (hs : s ≤ 1) (E : Matrix (Fin n) (Fin n) (PowerSeries K))
    (hE : ∀ i j, initialIdeal v ρ s (E i j)) : initialIdeal v ρ s ((1 + E).det - 1) := by
  classical
  have hδ : ∀ i j : Fin n, bound v ρ ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) i j) 1 := by
    intro i j m
    simp only [Matrix.one_apply]
    split_ifs
    · simp only [weight, coeff_one]; split_ifs <;> simp_all
    · simp [weight]
  have hx : ∀ i j : Fin n, bound v ρ ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) i j + E i j) 1 := by
    intro i j m
    refine (weight_add_le ρ _ _ m).trans (max_le (hδ i j m) ((hE i j).2 m |>.trans hs))
  have hsum : (1 + E).det - 1 = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
      (∏ i, ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) (σ i) i + E (σ i) i) -
        ∏ i, (1 : Matrix (Fin n) (Fin n) (PowerSeries K)) (σ i) i) := by
    rw [Matrix.det_apply]
    simp only [smul_sub, Finset.sum_sub_distrib, Matrix.add_apply]
    congr 1
    rw [← Matrix.det_apply, Matrix.det_one]
  rw [hsum]
  have hz : ∀ f : PowerSeries K, initialIdeal v ρ s f → ∀ σ : Equiv.Perm (Fin n),
      initialIdeal v ρ s (Equiv.Perm.sign σ • f) := by
    intro f hf σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact hf
    · rw [h, Units.neg_smul, one_smul]; exact ⟨by rw [map_neg, hf.1, neg_zero], isBounded_neg hf.2⟩
  have hsumI : ∀ (t : Finset (Equiv.Perm (Fin n))) (F : Equiv.Perm (Fin n) → PowerSeries K),
      (∀ σ ∈ t, initialIdeal v ρ s (F σ)) → initialIdeal v ρ s (∑ σ ∈ t, F σ) := by
    intro t F hF
    induction t using Finset.induction_on with
    | empty => exact ⟨by simp, isBounded_zero ρ s⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact initialTerm_add (hF a (by simp)) (ih (fun σ hσ => hF σ (by simp [hσ])))
  exact hsumI _ _ (fun σ _ => hz _ (initialTerm_prod Finset.univ _ _ (fun i _ => hδ _ _)
    (fun i _ => hx _ _) (fun i _ => hE _ _)) σ)

theorem isStrict_of_initialTerm {ρ s : ℝ≥0} (hs : s < 1) {f : PowerSeries K} (hf : initialIdeal v ρ s (f - 1)) :
    IsStrict v ρ f := by
  have h0 : coeff 0 f = 1 := by
    have := hf.1; rw [map_sub, coeff_one, if_pos rfl, sub_eq_zero] at this; exact this
  refine ⟨by rw [h0]; exact one_ne_zero, fun m hm => ?_⟩
  rw [weight_zero, h0, map_one]
  have := hf.2 m
  have hc : coeff m (f - 1) = coeff m f := by simp [coeff_one, hm.ne']
  rw [weight, hc] at this
  exact this.trans_lt hs

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
