import Desingularization.OrthogonalPBasis.TaylorMap
open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p]

def IsPthPowerCombination (u : Fin n → E) (x : E) : Prop := ∃ a : (Fin n → Fin p) → E, x = ∑ I, basisMonomial u I * a I ^ p

lemma isPthPowerCombination_add {u : Fin n → E} {x y : E} (hx : IsPthPowerCombination (p := p) u x) (hy : IsPthPowerCombination (p := p) u y) :
    IsPthPowerCombination (p := p) u (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]⟩

lemma isPthPowerCombination_neg {u : Fin n → E} {x : E} (hx : IsPthPowerCombination (p := p) u x) : IsPthPowerCombination (p := p) u (-x) := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨-a, ?_⟩
  have : ∀ c : E, (-c) ^ p = -c ^ p := fun c => by
    rw [show -c = 0 - c by ring, sub_pow_char, zero_pow hp.out.ne_zero]; ring
  simp only [Pi.neg_apply, this, mul_neg, Finset.sum_neg_distrib]

lemma isPthPowerCombination_basisMonomial_mul_pow (u : Fin n → E) (K : Fin n → Fin p) (c : E) : IsPthPowerCombination (p := p) u (basisMonomial u K * c ^ p) :=
  ⟨Pi.single K c, (sum_single_basisMonomial K c).symm⟩

lemma isPthPowerCombination_zero (u : Fin n → E) : IsPthPowerCombination (p := p) u 0 := ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

lemma isPthPowerCombination_sum (u : Fin n → E) {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, IsPthPowerCombination (p := p) u (x i)) : IsPthPowerCombination (p := p) u (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPthPowerCombination_zero u
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPthPowerCombination_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isPthPowerCombination_mul {u : Fin n → E} {x y : E} (hx : IsPthPowerCombination (p := p) u x) (hy : IsPthPowerCombination (p := p) u y) :
    IsPthPowerCombination (p := p) u (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine isPthPowerCombination_sum u _ _ fun I _ => isPthPowerCombination_sum u _ _ fun J _ => ?_
  have h := prod_pow_mul_prod_pow u I J
  rw [show basisMonomial u I * a I ^ p * (basisMonomial u J * b J ^ p) = (basisMonomial u I * basisMonomial u J) * (a I * b J) ^ p by ring]
  unfold basisMonomial
  rw [h, mul_assoc, ← mul_pow]
  exact isPthPowerCombination_basisMonomial_mul_pow u (addMod I J) _

def pthPowerCombinationSubring (u : Fin n → E) : Subring E where
  carrier := {x | IsPthPowerCombination (p := p) u x}
  mul_mem' := isPthPowerCombination_mul
  one_mem' := ⟨Pi.single zeroIndex 1, by rw [sum_single_basisMonomial, basisMonomial_zeroIndex]; simp⟩
  add_mem' := isPthPowerCombination_add
  zero_mem' := isPthPowerCombination_zero u
  neg_mem' := isPthPowerCombination_neg

lemma pow_mem_pthPowerCombinationSubring (u : Fin n → E) (c : E) : c ^ p ∈ pthPowerCombinationSubring (p := p) u := by
  have := isPthPowerCombination_basisMonomial_mul_pow (p := p) u zeroIndex c
  rwa [basisMonomial_zeroIndex, one_mul] at this

lemma apply_mem_pthPowerCombinationSubring (u : Fin n → E) (m : Fin n) : u m ∈ pthPowerCombinationSubring (p := p) u := by
  have := isPthPowerCombination_basisMonomial_mul_pow (p := p) u (singleIndex m) 1
  rwa [basisMonomial_singleIndex, one_pow, mul_one] at this

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]

lemma norm_add_pow_le {r : ℝ} {w w' : E} (h : ‖w‖ ^ p ≤ r) (h' : ‖w'‖ ^ p ≤ r) : ‖w + w'‖ ^ p ≤ r := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max w w') p).trans ?_
  rcases le_total ‖w‖ ‖w'‖ with h1 | h1
  · rw [max_eq_right h1]; exact h'
  · rw [max_eq_left h1]; exact h

lemma norm_sum_pow_le {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) (w : ι → E)
    (h : ∀ i ∈ s, ‖w i‖ ^ p ≤ r) : ‖∑ i ∈ s, w i‖ ^ p ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zero_pow hp.out.ne_zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_pow_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_mul_pow_le {r : ℝ} {c w : E} (hc : ‖c‖ ≤ 1) (h : ‖w‖ ^ p ≤ r) : ‖c * w‖ ^ p ≤ r := by
  rw [norm_mul, mul_pow]
  exact le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hc)) h

lemma natCast_pow_char_eq_self (k : ℕ) : (k : E) ^ p = k := by
  have := map_natCast (frobenius E p) k
  rwa [frobenius_def] at this

noncomputable def binomialChangeOfBasisCoeff (y : Fin n → E) (I T : Fin n → Fin p) : E :=
  ∏ m, ((Nat.choose (I m) (T m) : E) * y m ^ ((I m : ℕ) - T m))

lemma add_pow_char_pow_eq_sum (a b : E) (k : ℕ) (hk : k < p) :
    (a + b ^ p) ^ k = ∑ t : Fin p, a ^ (t : ℕ) * ((Nat.choose k t : E) * b ^ (k - t)) ^ p := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun t => a ^ t * ((Nat.choose k t : E) * b ^ (k - t)) ^ p) p]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : k + 1 ≤ p))]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow, natCast_pow_char_eq_self, ← pow_mul, ← pow_mul, mul_comm (k - t) p]; ring
  · intro t _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp [zero_pow hp.out.ne_zero]

lemma basisMonomial_add_pow_eq_sum (e y : Fin n → E) (I : Fin n → Fin p) :
    basisMonomial (fun m => e m + y m ^ p) I = ∑ T, basisMonomial e T * (binomialChangeOfBasisCoeff y I T) ^ p := by
  unfold basisMonomial binomialChangeOfBasisCoeff
  simp only [fun m => add_pow_char_pow_eq_sum (e m) (y m) (I m) (I m).2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow]

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]

lemma binomialChangeOfBasisCoeff_self (y : Fin n → E) (J : Fin n → Fin p) : binomialChangeOfBasisCoeff y J J = 1 := by simp [binomialChangeOfBasisCoeff]

lemma norm_binomialChangeOfBasisCoeff_le_one (y : Fin n → E) (hy : ∀ m, ‖y m‖ ≤ 1) (I J : Fin n → Fin p) : ‖binomialChangeOfBasisCoeff y I J‖ ≤ 1 := by
  unfold binomialChangeOfBasisCoeff
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one E _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hy m))

lemma le_of_binomialChangeOfBasisCoeff_ne_zero {y : Fin n → E} {I J : Fin n → Fin p} (h : binomialChangeOfBasisCoeff y I J ≠ 0) (m : Fin n) :
    (J m : ℕ) ≤ I m := by
  by_contra hlt
  apply h
  unfold binomialChangeOfBasisCoeff
  refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem isOrthonormalPBasis_add_pow (e y : Fin n → E) (he : IsOrthonormalPBasis p e) (hy : ∀ m, ‖y m‖ ≤ 1) :
    IsOrthonormalPBasis p (fun m => e m + y m ^ p) := by
  set u : Fin n → E := fun m => e m + y m ^ p with hu
  have he1 : ∀ m, ‖e m‖ ≤ 1 := norm_basis_le_one he
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · have hmem : ∀ m, e m ∈ pthPowerCombinationSubring (p := p) u := fun m => by
      have : e m = u m - y m ^ p := by simp [hu]
      rw [this]; exact sub_mem (apply_mem_pthPowerCombinationSubring u m) (pow_mem_pthPowerCombinationSubring u _)
    obtain ⟨a, ha⟩ := he.1 x
    have : x ∈ pthPowerCombinationSubring (p := p) u := by
      rw [ha]
      refine Subring.sum_mem _ fun I _ => Subring.mul_mem _ ?_ (pow_mem_pthPowerCombinationSubring u _)
      exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hmem m) _
    exact this
  · set x := ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p with hx
    set b : (Fin n → Fin p) → E := fun T => ∑ I, binomialChangeOfBasisCoeff y I T * a I with hb
    have hxb : x = ∑ T, (∏ m, e m ^ (T m : ℕ)) * b T ^ p := by
      rw [hx]
      have := fun I => basisMonomial_add_pow_eq_sum (p := p) e y I
      simp only [basisMonomial] at this
      simp only [hu, this, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hb, sum_pow_char, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [mul_pow]; ring
    have hbT : ∀ T, ‖b T‖ ^ p ≤ ‖x‖ := fun T => by
      have := (he.2 b T).1; rwa [← hxb] at this
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
    have key : ∀ k, ∀ J : Fin n → Fin p, n * p - ∑ m, (J m : ℕ) = k → ‖a J‖ ^ p ≤ ‖x‖ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro J hJ
        have hsplit : a J = b J - ∑ I ∈ Finset.univ.erase J, binomialChangeOfBasisCoeff y I J * a I := by
          rw [hb]; simp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J), binomialChangeOfBasisCoeff_self, one_mul]; ring
        rw [hsplit, sub_eq_add_neg]
        refine norm_add_pow_le (hbT J) ?_
        rw [norm_neg]
        refine norm_sum_pow_le hx0 _ _ fun I hI => ?_
        by_cases hc : binomialChangeOfBasisCoeff y I J = 0
        · rw [hc, zero_mul, norm_zero, zero_pow hp.out.ne_zero]; exact hx0
        refine norm_mul_pow_le (norm_binomialChangeOfBasisCoeff_le_one y hy I J) ?_
        have hle := le_of_binomialChangeOfBasisCoeff_ne_zero hc
        have hne : I ≠ J := Finset.ne_of_mem_erase hI
        have hlt : ∑ m, (J m : ℕ) < ∑ m, (I m : ℕ) := by
          obtain ⟨m0, hm0⟩ : ∃ m, I m ≠ J m := by
            by_contra h; push Not at h; exact hne (funext h)
          refine Finset.sum_lt_sum (fun m _ => hle m) ⟨m0, Finset.mem_univ _, ?_⟩
          exact lt_of_le_of_ne (hle m0) (fun h => hm0 (Fin.ext h.symm))
        have hbound : ∑ m, (I m : ℕ) ≤ n * p := by
          calc ∑ m, (I m : ℕ) ≤ ∑ _m : Fin n, p := Finset.sum_le_sum fun m _ => (I m).2.le
            _ = n * p := by simp
        exact ih _ (by omega) I rfl
    exact key _ J rfl
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (he1 m) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy m)))

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
