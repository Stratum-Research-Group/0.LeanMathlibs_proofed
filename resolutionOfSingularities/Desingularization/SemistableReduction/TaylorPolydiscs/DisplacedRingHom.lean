import Desingularization.SemistableReduction.TaylorPolydiscs.RingHomUniqueness
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap

variable {E : Type u} [NormedField E] {σ : Type} [DecidableEq σ]
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

noncomputable def finsuppPow (z : σ → R) (I : σ →₀ ℕ) : R := I.prod fun m e => z m ^ e

lemma finsuppPow_add (z : σ → R) (J K : σ →₀ ℕ) : finsuppPow z (J + K) = finsuppPow z J * finsuppPow z K :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma finsuppPow_zero (z : σ → R) : finsuppPow z 0 = 1 := Finsupp.prod_zero_index

lemma finsuppPow_single (z : σ → R) (m : σ) : finsuppPow z (Finsupp.single m 1) = z m := by
  simp [finsuppPow, Finsupp.prod_single_index]

noncomputable def displacementTerm (φ : E →+* R) (T : E →+* MvPowerSeries σ E) (z : σ → R) (x : E)
    (I : σ →₀ ℕ) : R := φ (coeff I (T x)) * finsuppPow z I

variable [Fintype σ] (φ : E →+* R) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (u : σ → E)
  (T : E →+* MvPowerSeries σ E) (hT : IsTaylorMap u T) (z : σ → R) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1)
  (hz : ∀ m, ‖z m‖ ≤ c)

include hφ hT hc0 hz in
lemma norm_displacementTerm_le (x : E) (I : σ →₀ ℕ) : ‖displacementTerm φ T z x I‖ ≤ ‖x‖ * c ^ I.degree := by
  have h1 : ‖(1 : R)‖ ≤ 1 := by simpa using hφ 1
  exact (norm_mul_le _ _).trans (mul_le_mul ((hφ _).trans (hT.le x I))
    (norm_finsupp_prod_pow_le h1 hc0 hz I) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace R]

include hφ hT hc0 hc hz in
lemma summable_displacementTerm (x : E) : Summable (displacementTerm φ T z x) :=
  summable_of_norm_le_geometric Finsupp.degree (Finsupp.finite_of_degree_le) hc0 hc (norm_displacementTerm_le φ hφ u T hT z c hc0 hz x)

include hφ hT hc0 hc hz in
lemma summable_displacementTerm_mul (x y : E) :
    Summable fun kl : (σ →₀ ℕ) × (σ →₀ ℕ) => displacementTerm φ T z x kl.1 * displacementTerm φ T z y kl.2 := by
  refine summable_of_norm_le_geometric (fun kl : (σ →₀ ℕ) × (σ →₀ ℕ) => kl.1.degree + kl.2.degree)
    (fun n => ((Finsupp.finite_of_degree_le n).prod (Finsupp.finite_of_degree_le n)).subset ?_)
    hc0 hc (A := ‖x‖ * ‖y‖) fun kl => ?_
  · rintro ⟨J, K⟩ h
    simp only [Set.mem_ofPred_eq] at h
    exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  · rw [pow_add]
    calc ‖displacementTerm φ T z x kl.1 * displacementTerm φ T z y kl.2‖ ≤ ‖displacementTerm φ T z x kl.1‖ * ‖displacementTerm φ T z y kl.2‖ :=
          norm_mul_le _ _
      _ ≤ (‖x‖ * c ^ kl.1.degree) * (‖y‖ * c ^ kl.2.degree) :=
          mul_le_mul (norm_displacementTerm_le φ hφ u T hT z c hc0 hz x _) (norm_displacementTerm_le φ hφ u T hT z c hc0 hz y _)
            (norm_nonneg _) (by positivity)
      _ = ‖x‖ * ‖y‖ * (c ^ kl.1.degree * c ^ kl.2.degree) := by ring

omit [Fintype σ] in
lemma displacementTerm_mul (x y : E) (I : σ →₀ ℕ) : displacementTerm φ T z (x * y) I =
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal I, displacementTerm φ T z x kl.1 * displacementTerm φ T z y kl.2 := by
  simp only [displacementTerm, map_mul, coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl h => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, finsuppPow_add]; ring

include hφ hT hc0 hc hz in
noncomputable def displacedRingHom : E →+* R where
  toFun x := ∑' I, displacementTerm φ T z x I
  map_one' := by
    rw [tsum_eq_single 0]
    · simp [displacementTerm, finsuppPow_zero]
    · intro I hI; simp [displacementTerm, coeff_one, hI]
  map_mul' x y := by
    simp only [displacementTerm_mul φ T z x y]
    exact ((summable_displacementTerm φ hφ u T hT z c hc0 hc hz x).tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (summable_displacementTerm φ hφ u T hT z c hc0 hc hz y) (summable_displacementTerm_mul φ hφ u T hT z c hc0 hc hz x y)).symm
  map_zero' := by simp [displacementTerm]
  map_add' x y := by
    simp only [displacementTerm, map_add, add_mul]
    exact (summable_displacementTerm φ hφ u T hT z c hc0 hc hz x).tsum_add (summable_displacementTerm φ hφ u T hT z c hc0 hc hz y)

lemma displacedRingHom_apply (x : E) : displacedRingHom φ hφ u T hT z c hc0 hc hz x = ∑' I, displacementTerm φ T z x I := rfl

include hφ hT hc0 hc hz in
lemma exists_ringHom_map_basis_add : ∃ φ' : E →+* R, (∀ m, φ' (u m) = φ (u m) + z m) ∧
    (∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) ∧
    ∀ x, HasSum (fun I : σ →₀ ℕ => φ (coeff I (T x)) * I.prod fun m e => z m ^ e) (φ' x) := by
  refine ⟨displacedRingHom φ hφ u T hT z c hc0 hc hz, fun m => ?_, fun x => ?_,
    fun x => (summable_displacementTerm φ hφ u T hT z c hc0 hc hz x).hasSum⟩
  · have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single m 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [displacedRingHom_apply, tsum_eq_sum (s := ({0, Finsupp.single m 1} : Finset (σ →₀ ℕ)))]
    · rw [Finset.sum_pair hne]
      simp [displacementTerm, hT.gen, finsuppPow_zero, finsuppPow_single, coeff_C, coeff_X, hne.symm]
    · intro I hI
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hI
      simp [displacementTerm, hT.gen, coeff_C, coeff_X, hI.1, hI.2]
  · have hs := (summable_displacementTerm φ hφ u T hT z c hc0 hc hz x).hasSum.sub (hasSum_ite_eq (0 : σ →₀ ℕ) (φ x))
    rw [← displacedRingHom_apply φ hφ u T hT z c hc0 hc hz] at hs
    refine norm_le_of_hasSum hs (by positivity) fun I => ?_
    by_cases hI : I = 0
    · subst hI
      simp [displacementTerm, finsuppPow_zero, coeff_zero_eq_constantCoeff_apply, hT.const]
      positivity
    · simp only [if_neg hI, sub_zero]
      calc ‖displacementTerm φ T z x I‖ ≤ ‖x‖ * c ^ I.degree := norm_displacementTerm_le φ hφ u T hT z c hc0 hz x I
        _ ≤ ‖x‖ * c := mul_le_mul_of_nonneg_left
            (pow_le_of_le_one hc0 hc.le (by rwa [Ne, Finsupp.degree_eq_zero_iff])) (norm_nonneg _)
        _ = c * ‖x‖ := mul_comm _ _

end Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap
