import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.CompleteValuedFields.DividedDifference
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.NonarchimedeanAnalysis.IntegralPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_mul {f g : Polydisc.PolydiscSeries j P} (hf : Polydisc.HasIntegralCoeffs f) (hg : Polydisc.HasIntegralCoeffs g) : Polydisc.HasIntegralCoeffs (f * g) :=
  fun I => by have := norm_coeff_mul_le zero_le_one zero_le_one hf hg I; rwa [one_mul] at this

lemma hasIntegralCoeffs_add {f g : Polydisc.PolydiscSeries j P} (hf : Polydisc.HasIntegralCoeffs f) (hg : Polydisc.HasIntegralCoeffs g) : Polydisc.HasIntegralCoeffs (f + g) :=
  fun I => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Polydisc.HasIntegralCoeffs (C c : Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma hasIntegralCoeffs_one : Polydisc.HasIntegralCoeffs (1 : Polydisc.PolydiscSeries j P) := by simpa using hasIntegralCoeffs_C (j := j) (c := (1 : P)) (by simp)

lemma hasIntegralCoeffs_X (m : Fin j) : Polydisc.HasIntegralCoeffs (X m : Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

def IsIntegralPerturbation (c : P) (x y : Polydisc.PolydiscSeries j P) : Prop :=
  Polydisc.HasIntegralCoeffs x ∧ Polydisc.HasIntegralCoeffs y ∧ ∃ R, Polydisc.HasIntegralCoeffs R ∧ x = y + C c * R

lemma IsIntegralPerturbation.mul {c : P} (hc : ‖c‖ ≤ 1) {x y x' y' : Polydisc.PolydiscSeries j P} (h : IsIntegralPerturbation c x y) (h' : IsIntegralPerturbation c x' y') :
    IsIntegralPerturbation c (x * x') (y * y') := by
  obtain ⟨hx, hy, R, hR, rfl⟩ := h
  obtain ⟨hx', hy', R', hR', rfl⟩ := h'
  refine ⟨hasIntegralCoeffs_mul hx hx', hasIntegralCoeffs_mul hy hy', R * y' + y * R' + C c * R * R', ?_, by ring⟩
  exact hasIntegralCoeffs_add (hasIntegralCoeffs_add (hasIntegralCoeffs_mul hR hy') (hasIntegralCoeffs_mul hy hR'))
    (hasIntegralCoeffs_mul (hasIntegralCoeffs_mul (hasIntegralCoeffs_C hc) hR) hR')

lemma IsIntegralPerturbation.one (c : P) : IsIntegralPerturbation c (1 : Polydisc.PolydiscSeries j P) 1 := ⟨hasIntegralCoeffs_one, hasIntegralCoeffs_one, 0, fun I => by simp, by simp⟩

lemma IsIntegralPerturbation.pow {c : P} (hc : ‖c‖ ≤ 1) {x y : Polydisc.PolydiscSeries j P} (h : IsIntegralPerturbation c x y) (n : ℕ) :
    IsIntegralPerturbation c (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using IsIntegralPerturbation.one c
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hc h

lemma IsIntegralPerturbation.prod {c : P} (hc : ‖c‖ ≤ 1) {ι : Type*} (s : Finset ι) (x y : ι → Polydisc.PolydiscSeries j P)
    (h : ∀ i ∈ s, IsIntegralPerturbation c (x i) (y i)) : IsIntegralPerturbation c (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIntegralPerturbation.one c
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hc (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IsIntegralPerturbation.monomialSubst {c : P} (hc : ‖c‖ ≤ 1) {τ σ : Fin j → Polydisc.PolydiscSeries j P} (h : ∀ m, IsIntegralPerturbation c (τ m) (σ m))
    (d : Fin j →₀ ℕ) : IsIntegralPerturbation c (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ d) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst σ d) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  exact IsIntegralPerturbation.prod hc _ _ _ fun m _ => (h m).pow hc _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) (a : Fin j)

noncomputable def expandVar : Fin j → Polydisc.PolydiscSeries j P := fun m => if m = a then X m ^ p else X m

noncomputable def expandExponent (I : Fin j →₀ ℕ) : Fin j →₀ ℕ := I + Finsupp.single a ((p - 1) * I a)

lemma add_sub_one_mul_self_eq_mul {p : ℕ} (hp : 1 ≤ p) (n : ℕ) : n + (p - 1) * n = p * n := by
  cases p with
  | zero => omega
  | succ q => simp only [Nat.add_sub_cancel]; ring

lemma prod_monomial_one {ι : Type*} (s : Finset ι) (f : ι → Fin j →₀ ℕ) :
    ∏ i ∈ s, (monomial (f i) (1 : P) : Polydisc.PolydiscSeries j P) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, ih, monomial_mul_monomial, one_mul, Finset.sum_insert hb]

lemma monomialSubst_expandVar (hp : 1 ≤ p) (I : Fin j →₀ ℕ) :
    PolydiscSeriesComposition.monomialSubst (expandVar (P := P) p a) I = monomial (expandExponent p a I) 1 := by
  classical
  unfold PolydiscSeriesComposition.monomialSubst Finsupp.prod
  have h1 : ∀ m ∈ I.support, (expandVar (P := P) p a m) ^ I m =
      monomial (Finsupp.single m (if m = a then p * I m else I m)) 1 := by
    intro m _
    unfold expandVar
    split_ifs with h
    · rw [← pow_mul, X_pow_eq]
    · rw [X_pow_eq]
  rw [Finset.prod_congr rfl h1, prod_monomial_one]
  have key : (∑ i ∈ I.support, Finsupp.single i (if i = a then p * I i else I i)) = expandExponent p a I := by
    refine Finsupp.ext fun (b : Fin j) => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, expandExponent, Finsupp.add_apply]
    rw [Finset.sum_ite_eq' I.support b (fun m => if m = a then p * I m else I m)]
    by_cases hb : b ∈ I.support
    · rw [if_pos hb]
      by_cases h1 : b = a
      · subst h1; simp; exact (add_sub_one_mul_self_eq_mul hp _).symm
      · rw [if_neg h1, if_neg (Ne.symm h1), add_zero]
    · rw [if_neg hb]
      have : I b = 0 := Finsupp.notMem_support_iff.1 hb
      by_cases h2 : a = b
      · subst h2; simp [this]
      · simp [this, h2]
  rw [key]

lemma expandExponent_injective (hp : 1 ≤ p) : Function.Injective (expandExponent p a) := by
  intro I J h
  ext m
  have := congrArg (fun K => K m) h
  simp only [expandExponent, Finsupp.add_apply, Finsupp.single_apply] at this
  by_cases hm : a = m
  · subst hm; simp at this
    have h2 : p * I a = p * J a := by rw [← add_sub_one_mul_self_eq_mul hp, ← add_sub_one_mul_self_eq_mul hp]; exact this
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  · simpa [hm] using this

end

end Desingularization.NonarchimedeanAnalysis.IntegralPerturbation
