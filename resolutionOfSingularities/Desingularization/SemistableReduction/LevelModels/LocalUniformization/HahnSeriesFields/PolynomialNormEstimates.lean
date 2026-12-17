import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AffineSubstitution
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

universe u
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → F) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, ‖f i‖ ≤ t) : ‖∑ i ∈ s, f i‖ ≤ t :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ht h

theorem norm_eq_of_norm_sub_lt {a b : F} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) h.ne
  rw [sub_add_cancel, max_eq_right h.le] at this
  exact this

theorem norm_eval₂_sub_eval₂_le {σ : Type*} (π π' : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (w w' : σ → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hw' : ∀ i, ‖w' i‖ ≤ 1) {θ : ℝ}
    (h1 : ∀ a, ‖π' a - π a‖ ≤ θ) (h2 : ∀ i, ‖w' i - w i‖ ≤ θ) (z : MvPolynomial σ A) :
    ‖eval₂ π' w' z - eval₂ π w z‖ ≤ θ := by
  induction z using MvPolynomial.induction_on with
  | C a => simpa using h1 a
  | add p q hp hq =>
    have e : eval₂ π' w' (p + q) - eval₂ π w (p + q) =
        (eval₂ π' w' p - eval₂ π w p) + (eval₂ π' w' q - eval₂ π w q) := by
      simp only [eval₂_add]; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    have e : eval₂ π' w' (p * X i) - eval₂ π w (p * X i) =
        (eval₂ π' w' p - eval₂ π w p) * w' i + eval₂ π w p * (w' i - w i) := by
      simp only [eval₂_mul, eval₂_X]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hw' i)).trans hp
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (HenselSolutions.norm_eval₂_le_one π hπ w hw p)).trans (h2 i)

theorem norm_eval₂_sub_eval₂_lt_one {σ : Type*} (π π' : A →+* F) (w : σ → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (h1 : ∀ a, ‖π' a - π a‖ < 1) (z : MvPolynomial σ A) :
    ‖eval₂ π' w z - eval₂ π w z‖ < 1 := by
  induction z using MvPolynomial.induction_on with
  | C a => simpa using h1 a
  | add p q hp hq =>
    have e : eval₂ π' w (p + q) - eval₂ π w (p + q) =
        (eval₂ π' w p - eval₂ π w p) + (eval₂ π' w q - eval₂ π w q) := by
      simp only [eval₂_add]; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp hq)
  | mul_X p i hp =>
    have e : eval₂ π' w (p * X i) - eval₂ π w (p * X i) = (eval₂ π' w p - eval₂ π w p) * w i := by
      simp only [eval₂_mul, eval₂_X]; ring
    rw [e, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw i)).trans_lt hp

theorem exists_eval₂_add_eq_add_sum_pderiv {m : ℕ} (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (y δ : Fin m → F)
    (hy : ∀ i, ‖y i‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hδ : ∀ i, ‖δ i‖ ≤ r)
    (G : MvPolynomial (Fin m) A) :
    ∃ n : Fin m → F, (∀ j, ‖n j‖ ≤ r) ∧
      eval₂ π (y + δ) G = eval₂ π y G + ∑ j, (eval₂ π y (pderiv j G) + n j) * δ j := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => by simpa using hr, by simp⟩
  | add p q hp hq =>
    obtain ⟨n, hn, e⟩ := hp
    obtain ⟨n', hn', e'⟩ := hq
    refine ⟨n + n', fun j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn j) (hn' j)), ?_⟩
    rw [eval₂_add, eval₂_add, e, e', add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, eval₂_add, Pi.add_apply]; ring
  | mul_X p k hp =>
    obtain ⟨n, hn, e⟩ := hp
    refine ⟨fun j => n j * y k + (eval₂ π y (pderiv j p) + n j) * δ k, fun j => ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hy k)).trans (hn j)
      · rw [norm_mul]
        have : ‖eval₂ π y (pderiv j p) + n j‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (HenselSolutions.norm_eval₂_le_one π hπ y hy _) ((hn j).trans hr1))
        exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (hδ k)
    · have h1 : ∀ j, (eval₂ π y (pderiv j (p * X k)) +
          (n j * y k + (eval₂ π y (pderiv j p) + n j) * δ k)) * δ j
          = (eval₂ π y (pderiv j p) + n j) * δ j * (y k + δ k) +
            (if k = j then eval₂ π y p * δ j else 0) := by
        intro j
        rw [pderiv_mul, pderiv_X]
        by_cases h : k = j
        · subst h; simp; ring
        · simp [h]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.sum_mul]
      rw [eval₂_mul, eval₂_mul, e, eval₂_X, eval₂_X, Pi.add_apply]; ring

theorem norm_le_of_norm_mulVec_le {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hdet : ‖M.det‖ = 1) (δ : Fin m → F) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, ‖(M.mulVec δ) i‖ ≤ t)
    (i : Fin m) : ‖δ i‖ ≤ t := by
  let M₀ : Matrix (Fin m) (Fin m) (unitBall F) := fun i j => ⟨M i j, hM i j⟩
  have hM₀ : (unitBall F).subtype.mapMatrix M₀ = M := by ext i j; rfl
  have hadj : ∀ i j, ‖M.adjugate i j‖ ≤ 1 := fun i j => by
    rw [← hM₀, ← RingHom.map_adjugate]; exact (M₀.adjugate i j).2
  have e : M.adjugate.mulVec (M.mulVec δ) = M.det • δ := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e2 := congrFun e i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at e2
  have h2 : ‖M.det * δ i‖ ≤ t := by
    rw [← e2]
    refine norm_sum_le_of_forall_le _ _ ht fun j _ => ?_
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hadj i j)).trans (h j)
  rwa [norm_mul, hdet, one_mul] at h2

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
