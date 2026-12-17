import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TaylorExpansion
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p]

def generators (u : Fin n → E) (x : E) : Prop := ∃ a : (Fin n → Fin p) → E, x = ∑ I, monomialOf u I * a I ^ p

lemma generatorMap_add {u : Fin n → E} {x y : E} (hx : generators (p := p) u x) (hy : generators (p := p) u y) :
    generators (p := p) u (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]⟩

lemma generatorMap_neg {u : Fin n → E} {x : E} (hx : generators (p := p) u x) : generators (p := p) u (-x) := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨-a, ?_⟩
  have key : ∀ c : E, (-c) ^ p = -c ^ p := fun c => by
    rw [show -c = 0 - c by ring, sub_pow_char, zero_pow hp.out.ne_zero]
    ring
  simp only [Pi.neg_apply, key, mul_neg, Finset.sum_neg_distrib]

lemma generatorMap_single (u : Fin n → E) (K : Fin n → Fin p) (c : E) : generators (p := p) u (monomialOf u K * c ^ p) :=
  ⟨Pi.single K c, (sum_single_mono K c).symm⟩

lemma generatorMap_zero (u : Fin n → E) : generators (p := p) u 0 := ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

lemma generatorMap_sum (u : Fin n → E) {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, generators (p := p) u (x i)) : generators (p := p) u (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using generatorMap_zero u
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact generatorMap_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma generatorMap_mul {u : Fin n → E} {x y : E} (hx : generators (p := p) u x) (hy : generators (p := p) u y) :
    generators (p := p) u (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine generatorMap_sum u _ _ fun I _ => generatorMap_sum u _ _ fun J _ => ?_
  have h := prod_split u I J
  rw [show monomialOf u I * a I ^ p * (monomialOf u J * b J ^ p)
      = (monomialOf u I * monomialOf u J) * (a I * b J) ^ p by ring]
  unfold monomialOf
  rw [h, mul_assoc, ← mul_pow]
  exact generatorMap_single u (addMod I J) _

def generatedSubring (u : Fin n → E) : Subring E where
  carrier := {x | generators (p := p) u x}
  mul_mem' := generatorMap_mul
  one_mem' := ⟨Pi.single initialIndex 1, by rw [sum_single_mono, monotone_zero]; simp⟩
  add_mem' := generatorMap_add
  zero_mem' := generatorMap_zero u
  neg_mem' := generatorMap_neg

lemma pow_mem_generatedSubring (u : Fin n → E) (c : E) : c ^ p ∈ generatedSubring (p := p) u := by
  have h := generatorMap_single (p := p) u initialIndex c
  rwa [monotone_zero, one_mul] at h

lemma z_mem_generatedSubring (u : Fin n → E) (m : Fin n) : u m ∈ generatedSubring (p := p) u := by
  have h := generatorMap_single (p := p) u (indexMap m) 1
  rwa [monotone_succ, one_pow, mul_one] at h

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]

lemma boundedByPow_add {r : ℝ} {w w' : E} (h : ‖w‖ ^ p ≤ r) (h' : ‖w'‖ ^ p ≤ r) : ‖w + w'‖ ^ p ≤ r := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max w w') p).trans ?_
  rcases le_total ‖w‖ ‖w'‖ with h1 | h1
  · rw [max_eq_right h1]; exact h'
  · rw [max_eq_left h1]; exact h

lemma boundedByPow_sum {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) (w : ι → E)
    (h : ∀ i ∈ s, ‖w i‖ ^ p ≤ r) : ‖∑ i ∈ s, w i‖ ^ p ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zero_pow hp.out.ne_zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact boundedByPow_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma boundedByPow_mul {r : ℝ} {c w : E} (hc : ‖c‖ ≤ 1) (h : ‖w‖ ^ p ≤ r) : ‖c * w‖ ^ p ≤ r := by
  rw [norm_mul, mul_pow]
  exact le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hc)) h

lemma natCast_pow_ringChar (k : ℕ) : (k : E) ^ p = k := by
  have h := map_natCast (frobenius E p) k
  rwa [frobenius_def] at h

noncomputable def coefficient (y : Fin n → E) (I T : Fin n → Fin p) : E :=
  ∏ m, ((Nat.choose (I m) (T m) : E) * y m ^ ((I m : ℕ) - T m))

lemma add_pow_eq_sum_fin (a b : E) (k : ℕ) (hk : k < p) :
    (a + b ^ p) ^ k = ∑ t : Fin p, a ^ (t : ℕ) * ((Nat.choose k t : E) * b ^ (k - t)) ^ p := by
  rw [add_pow,
    Fin.sum_univ_eq_sum_range (fun t => a ^ t * ((Nat.choose k t : E) * b ^ (k - t)) ^ p) p]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : k + 1 ≤ p))]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow, natCast_pow_ringChar, ← pow_mul, ← pow_mul, mul_comm (k - t) p]
    ring
  · intro t _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp [zero_pow hp.out.ne_zero]

lemma monotone_changeOfVariables (e y : Fin n → E) (I : Fin n → Fin p) :
    monomialOf (fun m => e m + y m ^ p) I = ∑ T, monomialOf e T * (coefficient y I T) ^ p := by
  unfold monomialOf coefficient
  simp only [fun m => add_pow_eq_sum_fin (e m) (y m) (I m) (I m).2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow]

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]

lemma centralCoeff_self (y : Fin n → E) (J : Fin n → Fin p) : coefficient y J J = 1 := by simp [coefficient]

lemma centralCoeff_le (y : Fin n → E) (hy : ∀ m, ‖y m‖ ≤ 1) (I J : Fin n → Fin p) : ‖coefficient y I J‖ ≤ 1 := by
  unfold coefficient
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one E _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hy m))

lemma centralCoeff_ne_zero {y : Fin n → E} {I J : Fin n → Fin p} (h : coefficient y I J ≠ 0) (m : Fin n) :
    (J m : ℕ) ≤ I m := by
  by_contra hlt
  apply h
  unfold coefficient
  refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem order_changeOfVariables (e y : Fin n → E) (he : IsOrthogonalBasis p e) (hy : ∀ m, ‖y m‖ ≤ 1) :
    IsOrthogonalBasis p (fun m => e m + y m ^ p) := by
  set u : Fin n → E := fun m => e m + y m ^ p with hu
  have he1 : ∀ m, ‖e m‖ ≤ 1 := norm_le he
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · have hmem : ∀ m, e m ∈ generatedSubring (p := p) u := fun m => by
      have h : e m = u m - y m ^ p := by simp [hu]
      rw [h]
      exact sub_mem (z_mem_generatedSubring u m) (pow_mem_generatedSubring u _)
    obtain ⟨a, ha⟩ := he.1 x
    have hx : x ∈ generatedSubring (p := p) u := by
      rw [ha]
      refine Subring.sum_mem _ fun I _ => Subring.mul_mem _ ?_ (pow_mem_generatedSubring u _)
      exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hmem m) _
    exact hx
  · set x := ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p with hx
    set b : (Fin n → Fin p) → E := fun T => ∑ I, coefficient y I T * a I with hb
    have hxb : x = ∑ T, (∏ m, e m ^ (T m : ℕ)) * b T ^ p := by
      rw [hx]
      have hmc := fun I => monotone_changeOfVariables (p := p) e y I
      simp only [monomialOf] at hmc
      simp only [hu, hmc, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hb, sum_pow_char, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [mul_pow]
      ring
    have hbT : ∀ T, ‖b T‖ ^ p ≤ ‖x‖ := fun T => by
      have h := (he.2 b T).1
      rwa [← hxb] at h
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
    have key : ∀ k, ∀ J : Fin n → Fin p, n * p - ∑ m, (J m : ℕ) = k → ‖a J‖ ^ p ≤ ‖x‖ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro J hJ
        have hsplit : a J = b J - ∑ I ∈ Finset.univ.erase J, coefficient y I J * a I := by
          rw [hb]
          simp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J), centralCoeff_self, one_mul]
          ring
        rw [hsplit, sub_eq_add_neg]
        refine boundedByPow_add (hbT J) ?_
        rw [norm_neg]
        refine boundedByPow_sum hx0 _ _ fun I hI => ?_
        by_cases hc : coefficient y I J = 0
        · rw [hc, zero_mul, norm_zero, zero_pow hp.out.ne_zero]
          exact hx0
        refine boundedByPow_mul (centralCoeff_le y hy I J) ?_
        have hle := centralCoeff_ne_zero hc
        have hne : I ≠ J := Finset.ne_of_mem_erase hI
        have hlt : ∑ m, (J m : ℕ) < ∑ m, (I m : ℕ) := by
          obtain ⟨m0, hm0⟩ : ∃ m, I m ≠ J m := Function.ne_iff.mp hne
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

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
