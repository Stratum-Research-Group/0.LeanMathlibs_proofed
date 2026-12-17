import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.FrobeniusRelation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FrobeniusNormEstimates
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions.GaussOfRadiusOne
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne hiding isGaussOfRadiusOne_of_frobenius_relation
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem isGaussOfRadiusOne_of_frobenius_relation {p : ℕ} [hp : Fact p.Prime] (hp1 : ‖(p : Ω)‖ < 1) (D : ℕ) {e : ℕ} (S : Subfield Ω)
    (N Ni : Matrix (Fin e) (Fin e) Ω) (hN : ∀ i j, N i j ∈ S ∧ ‖N i j‖ ≤ 1)
    (hNi : ∀ i j, Ni i j ∈ S ∧ ‖Ni i j‖ ≤ 1) (hNN : N * Ni = 1)
    (σ θ ε : Fin e → Ω) (hσ : ∀ i, ‖σ i‖ ≤ 1) (hε : ∀ l, ‖ε l‖ < 1)
    (hrel : ∀ l, θ l ^ p ^ D = ∑ j, N l j * σ j ^ p ^ D + ε l) (hG : IsGaussOfRadiusOne (S : Set Ω) σ) :
    IsGaussOfRadiusOne (S : Set Ω) θ := by
  classical
  have hq0 : 0 < p ^ D := pow_pos hp.out.pos D
  let A : Subring Ω := S.toSubring ⊓ unitBallSubring Ω
  have hA : ∀ x ∈ A, ‖x‖ ≤ 1 := fun x hx => hx.2
  intro Q hQ d₀
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  obtain ⟨dm, hdm, hmax⟩ := Q.support.exists_max_image (fun d => ‖Q.coeff d‖)
    (Finset.nonempty_iff_ne_empty.2 fun h => hQ0 (support_eq_empty.1 h))
  have hmax' : ∀ d, ‖Q.coeff d‖ ≤ ‖Q.coeff dm‖ := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, norm_zero]; exact norm_nonneg _
  set c := Q.coeff dm with hcdef
  have hc0 : c ≠ 0 := mem_support_iff.1 hdm
  set Q' := C c⁻¹ * Q with hQ'def
  have hQ'c : ∀ d, Q'.coeff d = c⁻¹ * Q.coeff d := fun d => coeff_C_mul _ _ _
  have hQ'A : ∀ d, Q'.coeff d ∈ A := fun d => by
    refine ⟨?_, ?_⟩
    · show Q'.coeff d ∈ S
      rw [hQ'c]; exact S.mul_mem (S.inv_mem (hQ dm)) (hQ d)
    · show ‖Q'.coeff d‖ ≤ 1
      rw [hQ'c, norm_mul, norm_inv]
      exact inv_mul_le_one_of_le₀ (hmax' d) (norm_nonneg _)
  have hQ'1 : Q'.coeff dm = 1 := by rw [hQ'c]; exact inv_mul_cancel₀ hc0
  set P := FrobeniusNorm.mapCoeffsPow (p ^ D) Q' with hPdef
  have hPA : ∀ d, P.coeff d ∈ A := fun d => by
    rw [hPdef, FrobeniusNorm.coeff_powCoeff hq0.ne']; exact pow_mem (hQ'A d) _
  have hP1 : P.coeff dm = 1 := by rw [hPdef, FrobeniusNorm.coeff_powCoeff hq0.ne', hQ'1, one_pow]
  obtain ⟨hRA, d₁, hd₁⟩ := bind₁_matrixLinearForm_coeff_mem_and_exists_one_le_norm A hA N Ni (fun i j => ⟨(hN i j).1, (hN i j).2⟩)
    (fun i j => ⟨(hNi i j).1, (hNi i j).2⟩) hNN P hPA dm (by rw [hP1, norm_one])
  set R := bind₁ (matrixLinearForm N) P with hRdef
  have e2 : eval (fun j => σ j ^ p ^ D) R = eval (fun l => ∑ j, N l j * σ j ^ p ^ D) P := by
    show eval₂Hom (RingHom.id Ω) _ (bind₁ (matrixLinearForm N) P) = eval₂Hom (RingHom.id Ω) _ P
    rw [eval₂Hom_bind₁]
    have hf : (fun i => eval₂Hom (RingHom.id Ω) (fun j => σ j ^ p ^ D) (matrixLinearForm N i)) =
        fun l => ∑ j, N l j * σ j ^ p ^ D := funext fun l => by simp [matrixLinearForm, map_sum]
    rw [hf]
  have e3 : eval σ (expand (p ^ D) R) = eval (fun j => σ j ^ p ^ D) R := by
    show eval₂Hom (RingHom.id Ω) σ (bind₁ (fun i => X i ^ p ^ D) R) = _
    rw [eval₂Hom_bind₁]
    have hf : (fun i => eval₂Hom (RingHom.id Ω) σ (X i ^ p ^ D)) = fun j => σ j ^ p ^ D :=
      funext fun i => by simp
    rw [hf]; rfl
  have hReS : ∀ d, (expand (p ^ D) R).coeff d ∈ (S : Set Ω) := fun d => by
    rw [coeff_expand]
    exact S.sum_mem fun d' _ => by
      split_ifs
      · exact (hRA d').1
      · exact S.zero_mem
  have hRe1 : (expand (p ^ D) R).coeff ((p ^ D) • d₁) = R.coeff d₁ := by
    rw [coeff_expand, Finset.sum_eq_single d₁]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (eq_of_nsmul_eq_nsmul hq0.ne' h)
    · intro h; rw [notMem_support_iff.1 h]; simp
  have hG1 := hG _ hReS ((p ^ D) • d₁)
  rw [hRe1, e3, e2] at hG1
  have hb : 1 ≤ ‖eval (fun l => ∑ j, N l j * σ j ^ p ^ D) P‖ := hd₁.trans hG1
  have hy : ∀ l, ‖∑ j, N l j * σ j ^ p ^ D‖ ≤ 1 := fun l => norm_sum_le_of_forall_le _ _ zero_le_one fun j _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hN l j).2 (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hσ j))
  have hy' : ∀ l, ‖θ l ^ p ^ D‖ ≤ 1 := fun l => by
    rw [hrel l]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy l) (hε l).le)
  have hL := norm_eval_sub_eval_lt_one P (fun d => (hPA d).2) (fun l => θ l ^ p ^ D) (fun l => ∑ j, N l j * σ j ^ p ^ D) hy' hy
    (fun l => by rw [hrel l, add_sub_cancel_left]; exact hε l)
  have h4 : 1 ≤ ‖eval (fun l => θ l ^ p ^ D) P‖ := le_norm_of_norm_sub_lt hb hL
  have hθ : ∀ l, ‖θ l‖ ≤ 1 := fun l => by
    have := hy' l
    rw [norm_pow] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hq0.ne').1 this
  have e1 : ‖eval θ Q' ^ p ^ D - eval (fun l => θ l ^ p ^ D) P‖ ≤ ‖(p : Ω)‖ * 1 ^ p ^ D :=
    FrobeniusNorm.norm_eval₂_pow_sub_eval₂_powCoeff_le hp.out D (RingHom.id Ω) θ Q' zero_le_one fun d _ => by
      rw [RingHom.id_apply, norm_mul, norm_prod]
      exact mul_le_one₀ (hA _ (hQ'A d)) (Finset.prod_nonneg fun i _ => norm_nonneg _)
        (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hθ i))
  rw [one_pow, mul_one] at e1
  replace h4 : 1 ≤ ‖eval θ Q' ^ p ^ D‖ := FrobeniusNorm.le_norm_of_norm_sub_lt h4 (lt_of_le_of_lt e1 hp1)
  rw [norm_pow] at h4
  have h5 : 1 ≤ ‖eval θ Q'‖ := by
    by_contra h
    push Not at h
    have := pow_lt_one₀ (norm_nonneg _) h hq0.ne'
    linarith
  have e5 : eval θ Q = c * eval θ Q' := by
    rw [hQ'def, map_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [e5, norm_mul]
  calc ‖Q.coeff d₀‖ ≤ ‖c‖ := hmax' d₀
    _ ≤ ‖c‖ * ‖eval θ Q'‖ := le_mul_of_one_le_right (norm_nonneg _) h5

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions.GaussOfRadiusOne
