import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TriangularSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion

section
variable {j q : ℕ}

noncomputable def toField (I : Fin j → Fin q) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma toFun_apply (I : Fin j → Fin q) (m : Fin j) : toField I m = I m := by simp [toField]

lemma sum_single_eq (I : Fin j → Fin q) : ∑ m, (I m : ℕ) • Finsupp.single m 1 = toField I := by
  ext i; simp [toFun_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]

def multiplicity (I : Fin j → Fin q) : ℕ := ∑ m, (q - (I m : ℕ))

lemma exponent_lt {I I' : Fin j → Fin q} (hle : ∀ m, (I m : ℕ) ≤ I' m) (hne : I' ≠ I) : multiplicity I' < multiplicity I := by
  obtain ⟨m, hm⟩ : ∃ m, I' m ≠ I m := by
    by_contra h; push Not at h; exact hne (funext h)
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
  · have := hle i; omega
  · have h1 := hle m
    have h2 : (I' m : ℕ) ≠ I m := fun h => hm (Fin.ext h)
    have h3 := (I' m).isLt
    omega

end

section
variable {j q : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_le_triangle (c : (Fin j → Fin q) → (Fin j → Fin q) → H)
    (hc0 : ∀ I J, c I J ≠ 0 → ∀ m, (J m : ℕ) ≤ I m) (hc1 : ∀ I, c I I = 1)
    (hcn : ∀ I J, ‖c I J‖ ≤ 1) (w : (Fin j → Fin q) → H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ J, ‖∑ I, c I J * w I‖ ≤ B) : ∀ I, ‖w I‖ ≤ B := by
  classical
  suffices ∀ n, ∀ I, multiplicity I = n → ‖w I‖ ≤ B from fun I => this _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hI
    have hsplit : ∑ I', c I' I * w I' = w I + ∑ I' ∈ Finset.univ.erase I, c I' I * w I' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I), hc1, one_mul]
    have hw : w I = ∑ I', c I' I * w I' - ∑ I' ∈ Finset.univ.erase I, c I' I * w I' := by
      rw [hsplit]; ring
    rw [hw, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h I) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun I' hI' => ?_
    by_cases h0 : c I' I = 0
    · rw [h0, zero_mul, norm_zero]; exact hB
    · rw [norm_mul]
      have hlt : multiplicity I' < n := hI ▸ exponent_lt (hc0 I' I h0) (Finset.ne_of_mem_erase hI')
      calc ‖c I' I‖ * ‖w I'‖ ≤ 1 * B := mul_le_mul (hcn I' I) (ih _ hlt I' rfl) (norm_nonneg _)
            zero_le_one
        _ = B := one_mul B

end

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]
  (f : Fin j → H) (φ : H →+* MvPowerSeries (Fin j) H)

lemma weight_C_one {c : H} (hc : ‖c‖ ≤ 1) : Weight 1 1 (C c : MvPowerSeries (Fin j) H) := fun K => by
  classical
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma weight_prod_one {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries (Fin j) H)
    (hg : ∀ i ∈ s, Weight 1 1 (g i)) : Weight 1 1 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weight_one : Weight (1 : ℝ) 1 (1 : MvPowerSeries (Fin j) H))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).mul zero_le_one
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)) zero_le_one zero_le_one

variable (hφf : ∀ m, φ (f m) = C (f m) + X m)
include hφf

lemma newtonMap_monomial {q : ℕ} (I : Fin j → Fin q) :
    φ (∏ m, f m ^ (I m : ℕ)) = ∏ m, (C (f m) + X m : MvPowerSeries (Fin j) H) ^ (I m : ℕ) := by
  rw [map_prod]; simp only [map_pow, hφf]

lemma newtonMap_monomial_triangular {q : ℕ} (I : Fin j → Fin q) : Triangle (φ (∏ m, f m ^ (I m : ℕ))) (toField I) := by
  rw [newtonMap_monomial f φ hφf, ← sum_single_eq]
  exact triangular_prod (fun m => f m) (fun m => (I m : ℕ)) Finset.univ

lemma newtonMap_monomial_integral (hf : ∀ m, ‖f m‖ ≤ 1) {q : ℕ} (I : Fin j → Fin q) (J : Fin j →₀ ℕ) :
    ‖coeff J (φ (∏ m, f m ^ (I m : ℕ)))‖ ≤ 1 := by
  rw [newtonMap_monomial f φ hφf]
  have hl : ∀ m, Weight 1 1 (C (f m) + X m : MvPowerSeries (Fin j) H) := fun m =>
    (weight_C_one (hf m)).add zero_le_one ((weight_X zero_le_one m).mono (by norm_num))
  have hp : ∀ m (n : ℕ), Weight 1 1 ((C (f m) + X m : MvPowerSeries (Fin j) H) ^ n) := by
    intro m n
    simpa using weight_prod_one (Finset.range n) (fun _ => (C (f m) + X m : MvPowerSeries (Fin j) H))
      (fun _ _ => hl m)
  have := weight_prod_one Finset.univ _ (fun m _ => hp m (I m : ℕ)) J
  simpa using this

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion
