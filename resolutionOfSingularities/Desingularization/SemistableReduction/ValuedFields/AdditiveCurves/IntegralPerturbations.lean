import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PrimeOrderDerivation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_mul {f g : GlobalFrames.series j P} (hf : GlobalFrames.IsIntegral f) (hg : GlobalFrames.IsIntegral g) : GlobalFrames.IsIntegral (f * g) :=
  fun I => by have := norm_coeff_mul_le zero_le_one zero_le_one hf hg I; rwa [one_mul] at this

lemma isIntegral_add {f g : GlobalFrames.series j P} (hf : GlobalFrames.IsIntegral f) (hg : GlobalFrames.IsIntegral g) : GlobalFrames.IsIntegral (f + g) :=
  fun I => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : GlobalFrames.IsIntegral (C c : GlobalFrames.series j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma isIntegral_one : GlobalFrames.IsIntegral (1 : GlobalFrames.series j P) := by simpa using isIntegral_C (j := j) (c := (1 : P)) (by simp)

lemma isIntegral_X (m : Fin j) : GlobalFrames.IsIntegral (X m : GlobalFrames.series j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

def perturbation (c : P) (x y : GlobalFrames.series j P) : Prop :=
  GlobalFrames.IsIntegral x ∧ GlobalFrames.IsIntegral y ∧ ∃ R, GlobalFrames.IsIntegral R ∧ x = y + C c * R

lemma perturbation.mul {c : P} (hc : ‖c‖ ≤ 1) {x y x' y' : GlobalFrames.series j P} (h : perturbation c x y) (h' : perturbation c x' y') :
    perturbation c (x * x') (y * y') := by
  obtain ⟨hx, hy, R, hR, rfl⟩ := h
  obtain ⟨hx', hy', R', hR', rfl⟩ := h'
  refine ⟨isIntegral_mul hx hx', isIntegral_mul hy hy', R * y' + y * R' + C c * R * R', ?_, by ring⟩
  exact isIntegral_add (isIntegral_add (isIntegral_mul hR hy') (isIntegral_mul hy hR'))
    (isIntegral_mul (isIntegral_mul (isIntegral_C hc) hR) hR')

lemma perturbation.one (c : P) : perturbation c (1 : GlobalFrames.series j P) 1 := ⟨isIntegral_one, isIntegral_one, 0, fun I => by simp, by simp⟩

lemma perturbation.pow {c : P} (hc : ‖c‖ ≤ 1) {x y : GlobalFrames.series j P} (h : perturbation c x y) (n : ℕ) :
    perturbation c (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using perturbation.one c
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hc h

lemma perturbation.prod {c : P} (hc : ‖c‖ ≤ 1) {ι : Type*} (s : Finset ι) (x y : ι → GlobalFrames.series j P)
    (h : ∀ i ∈ s, perturbation c (x i) (y i)) : perturbation c (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using perturbation.one c
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hc (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma perturbation.monomial {c : P} (hc : ‖c‖ ≤ 1) {τ σ : Fin j → GlobalFrames.series j P} (h : ∀ m, perturbation c (τ m) (σ m))
    (d : Fin j →₀ ℕ) : perturbation c (SeriesComposition.monomialSet τ d) (SeriesComposition.monomialSet σ d) := by
  unfold SeriesComposition.monomialSet Finsupp.prod
  exact perturbation.prod hc _ _ _ fun m _ => (h m).pow hc _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) (a : Fin j)

noncomputable def separablePart : Fin j → GlobalFrames.series j P := fun m => if m = a then X m ^ p else X m

noncomputable def formalDerivative (I : Fin j →₀ ℕ) : Fin j →₀ ℕ := I + Finsupp.single a ((p - 1) * I a)

lemma add_neg_one_or_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : n + (p - 1) * n = p * n := by
  cases p with
  | zero => omega
  | succ q => simp only [Nat.add_sub_cancel]; ring

lemma prod_monomial {ι : Type*} (s : Finset ι) (f : ι → Fin j →₀ ℕ) :
    ∏ i ∈ s, (MvPowerSeries.monomial (f i) (1 : P) : GlobalFrames.series j P) = MvPowerSeries.monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, ih, monomial_mul_monomial, one_mul, Finset.sum_insert hb]

lemma monomial_shift (hp : 1 ≤ p) (I : Fin j →₀ ℕ) :
    SeriesComposition.monomialSet (separablePart (P := P) p a) I = MvPowerSeries.monomial (formalDerivative p a I) 1 := by
  classical
  unfold SeriesComposition.monomialSet Finsupp.prod
  have h1 : ∀ m ∈ I.support, (separablePart (P := P) p a m) ^ I m =
      MvPowerSeries.monomial (Finsupp.single m (if m = a then p * I m else I m)) 1 := by
    intro m _
    unfold separablePart
    split_ifs with h
    · rw [← pow_mul, X_pow_eq]
    · rw [X_pow_eq]
  rw [Finset.prod_congr rfl h1, prod_monomial]
  have key : (∑ i ∈ I.support, Finsupp.single i (if i = a then p * I i else I i)) = formalDerivative p a I := by
    refine Finsupp.ext fun (b : Fin j) => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, formalDerivative, Finsupp.add_apply]
    rw [Finset.sum_ite_eq' I.support b (fun m => if m = a then p * I m else I m)]
    by_cases hb : b ∈ I.support
    · rw [if_pos hb]
      by_cases h1 : b = a
      · subst h1; simp; exact (add_neg_one_or_one hp _).symm
      · rw [if_neg h1, if_neg (Ne.symm h1), add_zero]
    · rw [if_neg hb]
      have : I b = 0 := Finsupp.notMem_support_iff.1 hb
      by_cases h2 : a = b
      · subst h2; simp [this]
      · simp [this, h2]
  rw [key]

lemma difference_injective (hp : 1 ≤ p) : Function.Injective (formalDerivative p a) := by
  intro I J h
  ext m
  have := congrArg (fun K => K m) h
  simp only [formalDerivative, Finsupp.add_apply, Finsupp.single_apply] at this
  by_cases hm : a = m
  · subst hm; simp at this
    have h2 : p * I a = p * J a := by rw [← add_neg_one_or_one hp, ← add_neg_one_or_one hp]; exact this
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  · simpa [hm] using this

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
