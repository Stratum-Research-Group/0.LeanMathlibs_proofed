import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames

open Finset Matrix

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames

section
variable {H : Type u} [Field H] {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ}

noncomputable def binomialShiftMatrix (p : ℕ) (e : σ → H) : Matrix (σ → Fin p) (σ → Fin p) H :=
  fun J I => ∏ m, ((((I m : ℕ).choose (J m) : ℕ) : H) * e m ^ ((I m : ℕ) - J m))

noncomputable def monomialOfDigits (y : σ → H) (I : σ → Fin p) : H := ∏ m, y m ^ (I m : ℕ)

noncomputable def pBasisExpansion (p : ℕ) (y : σ → H) (a : (σ → Fin p) → H) : H := ∑ I, monomialOfDigits y I * a I ^ p

variable [Fact p.Prime] [CharP H p]

lemma natCast_pow_char (n : ℕ) : ((n : H)) ^ p = n := by
  rw [← frobenius_def]; exact map_natCast _ n

lemma add_pow_pow_eq_sum_choose (w e : H) (n : ℕ) (hn : n < p) :
    (w + e ^ p) ^ n = ∑ s : Fin p, w ^ (s : ℕ) * (((n.choose s : ℕ) : H) * (e ^ p) ^ (n - s)) := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun s => w ^ s * (((n.choose s : ℕ) : H) * (e ^ p) ^ (n - s))) p]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show n + 1 ≤ p by omega))
    (fun s hs hns => by
      simp only [Finset.mem_range] at hs hns
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma binomialShiftMatrix_pow (e : σ → H) (J I : σ → Fin p) :
    binomialShiftMatrix p e J I ^ p = ∏ m, ((((I m : ℕ).choose (J m) : ℕ) : H) * (e m ^ p) ^ ((I m : ℕ) - J m)) := by
  unfold binomialShiftMatrix
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [mul_pow, natCast_pow_char, ← pow_mul, ← pow_mul, mul_comm p]

lemma pBasisExpansion_add_pow_eq_sum (w e : σ → H) (a : (σ → Fin p) → H) :
    pBasisExpansion p (fun m => w m + e m ^ p) a = pBasisExpansion p w (fun J => ∑ I, binomialShiftMatrix p e J I * a I) := by
  unfold pBasisExpansion monomialOfDigits
  simp_rw [sum_pow_char, mul_pow, binomialShiftMatrix_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h1 : ∀ m, (w m + e m ^ p) ^ (I m : ℕ) = ∑ s : Fin p,
      w m ^ (s : ℕ) * ((((I m : ℕ).choose s : ℕ) : H) * (e m ^ p) ^ ((I m : ℕ) - s)) :=
    fun m => add_pow_pow_eq_sum_choose _ _ _ (I m).2
  simp_rw [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]; ring

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {σ : Type} [Fintype σ] [DecidableEq σ]
  {p : ℕ} [Fact p.Prime] [CharP H p]

lemma pBasisExpansion_sub (y : σ → H) (a b : (σ → Fin p) → H) : pBasisExpansion p y (a - b) = pBasisExpansion p y a - pBasisExpansion p y b := by
  unfold pBasisExpansion; simp_rw [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib]

lemma pBasisExpansion_add_mul (y : σ → H) (a b : (σ → Fin p) → H) (c : H) :
    pBasisExpansion p y (fun I => a I + c * b I) = pBasisExpansion p y a + c ^ p * pBasisExpansion p y b := by
  unfold pBasisExpansion; simp_rw [add_pow_char, mul_pow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun I _ => by ring

lemma eq_of_pBasisExpansion_eq {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ∀ ε : ℝ, 0 < ε → ∃ c : H, c ≠ 0 ∧ ‖c‖ < ε) (y : σ → H)
    (hu : ∀ x : H, ∃! z : (σ → Fin p) → H, x = pBasisExpansion p y z ∧ ∀ I, ‖z I‖ ^ p ≤ ρ * ‖x‖)
    {a b : (σ → Fin p) → H} (h : pBasisExpansion p y a = pBasisExpansion p y b) : a = b := by
  have h0 : pBasisExpansion p y (a - b) = 0 := by rw [pBasisExpansion_sub, h, sub_self]
  obtain ⟨z₀, ⟨hz1, hz2⟩, huq⟩ := hu 1
  obtain ⟨Z, hZ0, hZ⟩ : ∃ Z : ℝ, 0 < Z ∧ ∀ I, ‖(a - b) I‖ ≤ Z :=
    ⟨∑ I, ‖(a - b) I‖ + 1, by positivity, fun I => by
      have := Finset.single_le_sum (f := fun I => ‖(a - b) I‖) (fun I _ => norm_nonneg _)
        (Finset.mem_univ I)
      linarith⟩
  obtain ⟨c, hc0, hc⟩ := hsmall (min 1 ρ / Z) (by positivity)
  have hcZ : ‖c‖ * Z < min 1 ρ := by rwa [lt_div_iff₀ hZ0] at hc
  have key := huq (fun I => z₀ I + c * (a - b) I) ⟨by rw [pBasisExpansion_add_mul, h0, mul_zero, add_zero, ← hz1],
    fun I => ?_⟩
  · funext I
    have h1 : c * (a - b) I = 0 := by have := congrFun key I; linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc0)
  · rw [norm_one, mul_one] at hz2 ⊢
    have h1 : ‖c * (a - b) I‖ ≤ min 1 ρ := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hZ I) (norm_nonneg _)).trans hcZ.le
    have h2 : ‖c * (a - b) I‖ ^ p ≤ ρ :=
      calc ‖c * (a - b) I‖ ^ p ≤ ‖c * (a - b) I‖ :=
            pow_le_of_le_one (norm_nonneg _) (h1.trans (min_le_left _ _)) (Fact.out : p.Prime).ne_zero
        _ ≤ ρ := h1.trans (min_le_right _ _)
    rcases le_max_iff.1 (IsUltrametricDist.norm_add_le_max (z₀ I) (c * (a - b) I)) with h3 | h3
    · exact (pow_le_pow_left₀ (norm_nonneg _) h3 _).trans (hz2 I)
    · exact (pow_le_pow_left₀ (norm_nonneg _) h3 _).trans h2

lemma norm_binomialShiftMatrix_le_one (e : σ → H) (he : ∀ m, ‖e m‖ ≤ 1) (J I : σ → Fin p) : ‖binomialShiftMatrix p e J I‖ ≤ 1 := by
  unfold binomialShiftMatrix
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one H _) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) (he m))

lemma pBasisExpansion_add_pow_eq_mulVec (w e : σ → H) (a : (σ → Fin p) → H) :
    pBasisExpansion p (fun m => w m + e m ^ p) a = pBasisExpansion p w (binomialShiftMatrix p e *ᵥ a) := pBasisExpansion_add_pow_eq_sum w e a

theorem isAlmostOrthonormalPBasis_add_pow {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ∀ ε : ℝ, 0 < ε → ∃ c : H, c ≠ 0 ∧ ‖c‖ < ε)
    (y d : σ → H) (hd : ∀ m, ‖d m‖ ≤ 1) (hv : ∀ m, ‖y m + d m ^ p‖ ≤ 1)
    (hu : ∀ x : H, ∃! z : (σ → Fin p) → H, x = pBasisExpansion p y z ∧ ∀ I, ‖z I‖ ^ p ≤ ρ * ‖x‖) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.IsAlmostOrthonormalPBasis p (fun m => y m + d m ^ p) ρ := by
  have U := fun {a b} h => eq_of_pBasisExpansion_eq (a := a) (b := b) hρ hsmall y hu h
  have good : ∀ z I, ‖z I‖ ^ p ≤ ρ * ‖pBasisExpansion p y z‖ := fun z I => by
    obtain ⟨z₀, ⟨h1, h2⟩, -⟩ := hu (pBasisExpansion p y z)
    obtain rfl := U h1; exact h2 I
  set v : σ → H := fun m => y m + d m ^ p with hv_def
  have hy : (fun m => v m + (-d m) ^ p) = y := by
    funext m
    have : (-d m) ^ p = -(d m ^ p) := by rw [← frobenius_def, map_neg, frobenius_def]
    rw [this, hv_def]; ring
  have back : ∀ b, pBasisExpansion p y b = pBasisExpansion p v (binomialShiftMatrix p (fun m => -d m) *ᵥ b) := fun b => by
    have := pBasisExpansion_add_pow_eq_mulVec (p := p) v (fun m => -d m) b; rwa [hy] at this
  have fwd : ∀ a, pBasisExpansion p v a = pBasisExpansion p y (binomialShiftMatrix p d *ᵥ a) := fun a => pBasisExpansion_add_pow_eq_mulVec y d a
  have hAB : binomialShiftMatrix p d * binomialShiftMatrix p (fun m => -d m) = 1 := by
    ext i j
    have := U (a := binomialShiftMatrix p d *ᵥ (binomialShiftMatrix p (fun m => -d m) *ᵥ Pi.single j 1)) (b := Pi.single j 1)
      (by rw [← fwd, ← back])
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
    have := congrFun this i
    simp only [Matrix.col_apply] at this
    rw [this, Matrix.one_apply, Pi.single_apply]
  have hBA : binomialShiftMatrix p (fun m => -d m) * binomialShiftMatrix p d = 1 := mul_eq_one_comm.1 hAB
  refine ⟨hv, fun x => ?_, fun a J => ?_⟩
  · obtain ⟨z₀, ⟨h1, -⟩, -⟩ := hu x
    exact ⟨_, h1.trans (back z₀)⟩
  · have ha : a = binomialShiftMatrix p (fun m => -d m) *ᵥ (binomialShiftMatrix p d *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    have hx : ∑ I, (∏ s, v s ^ (I s : ℕ)) * a I ^ p = pBasisExpansion p y (binomialShiftMatrix p d *ᵥ a) := fwd a
    rw [hx]
    obtain ⟨I, -, hI⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (σ → Fin p))
      (fun I => binomialShiftMatrix p (fun m => -d m) J I * (binomialShiftMatrix p d *ᵥ a) I)
    have hJ : a J = ∑ I, binomialShiftMatrix p (fun m => -d m) J I * (binomialShiftMatrix p d *ᵥ a) I := by
      conv_lhs => rw [ha]
      rfl
    have h1 : ‖a J‖ ≤ ‖(binomialShiftMatrix p d *ᵥ a) I‖ := by
      rw [hJ]; refine hI.trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_binomialShiftMatrix_le_one _ (fun m => by rw [norm_neg]; exact hd m) _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (good _ I)

end
end Desingularization.SemistableReduction.AffinoidFrames.TaylorEvaluationFrames
