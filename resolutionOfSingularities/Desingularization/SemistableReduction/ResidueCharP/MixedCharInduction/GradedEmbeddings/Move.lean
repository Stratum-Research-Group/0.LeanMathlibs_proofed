import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding integerSubring coeff_zero_eq_of_norm_sub_lt_one coeff_zero_eq_zero_iff coeff_zero_eval₂ coeff_zero_mul coeff_zero_one norm_sub_lt_one_of_coeff_zero_eq mem_pointsOverValuation_of_isMove isMove_comp exists_isMove isGaussPoint_of_isMove isNear_of_isMove isMove_symm residueMap
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)] {N : ℕ}

theorem coeff_zero_eval₂_of_norm_le_one {Q : K →ₐ[k] OfResidueField κ} {a : Fin N → OfResidueField κ} (ha : ∀ j, ‖a j‖ ≤ 1)
    {f : MvPolynomial (Fin N) K} (hf : ∀ m, ‖Q (f.coeff m)‖ ≤ 1) :
    (eval₂ (Q : K →+* OfResidueField κ) a f).coeff 0 =
      ∑ m ∈ f.support, (Q (f.coeff m)).coeff 0 * ∏ i, (a i).coeff 0 ^ m i := by
  have h := congrArg residue (show (⟨eval₂ (Q : K →+* OfResidueField κ) a f, norm_eval₂_le ha zero_le_one hf⟩ : integers κ) =
      ∑ m ∈ f.support, (⟨Q (f.coeff m), hf m⟩ : integers κ) * ∏ i, (⟨a i, ha i⟩ : integers κ) ^ m i from
    Subtype.ext (by simp [eval₂_eq_sum]))
  simp only [map_sum, map_mul, map_prod, map_pow] at h
  exact h

end

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)] {N : ℕ}
variable {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ}

variable {T : GaussPointFamily k E v N} {b : Bool} {a' : Fin N → OfResidueField κ} {Q Q' : K →ₐ[k] OfResidueField κ}

theorem mem_pointsOver_of_isMove (h : T.IsMove b a' Q Q') : Q' ∈ pointsOver k κ v := fun f => by
  obtain ⟨j, h1, -, -, h4⟩ := h
  rw [h4, h1]
  exact (norm_signedAutomorphism T b _).trans (T.norm_ι f)

theorem isMove_symm (h : T.IsMove b a' Q Q') : T.IsMove (!b) a' Q' Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j.comp (signedAutomorphism T b : E →ₐ[k] E), fun x => (h1 _).trans (norm_signedAutomorphism T b x),
    fun f => (h4 f).symm, fun i => (congrArg j (signedAutomorphism_gaussPoint T b i)).trans (h3 i), fun f => ?_⟩
  exact ((congrArg j (signedAutomorphism_not T b _)).trans (h2 f)).symm

theorem isGaussPoint_of_isMove (h : T.IsMove b a' Q Q') : IsGaussPoint Q a' := by
  obtain ⟨j, h1, h2, h3, -⟩ := h
  have := isGaussPoint_comp h1 T.gauss
  rwa [show j.comp T.ι = Q from AlgHom.ext h2, funext h3] at this

theorem isMove_comp (h : T.IsMove b a' Q Q') (g : isometries k (OfResidueField κ)) :
    T.IsMove b (fun i => (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (a' i))
      (((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q)
      (((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q') := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  exact ⟨((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp j,
    fun x => (isometries.norm_apply g (j x)).trans (h1 x), fun f => congrArg g.1 (h2 f),
    fun i => congrArg g.1 (h3 i), fun f => congrArg g.1 (h4 f)⟩

theorem exists_isMove [IsUltrametricDist E] (T : GaussPointFamily k E v N) (b : Bool) (hQ : Q ∈ pointsOver k κ v)
    (h : IsGaussPoint Q a') : ∃ Q', T.IsMove b a' Q Q' := by
  obtain ⟨j, h1, h2, h3⟩ := exists_isometric_algHom_of_isGaussPoint T hQ h
  exact ⟨j.comp ((signedAutomorphism T b : E →ₐ[k] E).comp T.ι), j, h1, h2, h3, fun _ => rfl⟩

theorem isNear_of_isMove {a'' : Fin N → OfResidueField κ} {P P' : K →ₐ[k] OfResidueField κ} (h : T.IsMove b a' Q Q')
    (h' : T.IsMove b a'' P P') (hn : IsNear Q P) (ha : ∀ i, (a'' i).coeff 0 = (a' i).coeff 0) :
    IsNear Q' P' := by
  have g1 := (isGaussPoint_of_isMove h).1
  have g2 := (isGaussPoint_of_isMove h').1
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  obtain ⟨j', h1', h2', h3', h4'⟩ := h'
  obtain ⟨θ, hθ, hn⟩ := hn
  have hlt : ‖a'' - a'‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => norm_sub_lt_one_of_coeff_zero_eq (g2 i) (g1 i) (ha i)
  refine ⟨max θ ‖a'' - a'‖, max_lt hθ hlt, fun f => ?_⟩
  rw [h4, h4', h1]
  refine norm_sub_le_of_norm_sub_le_on_generators T h1 h1' (le_max_of_le_right (norm_nonneg _)) (fun f => ?_) (fun i => ?_) _
  · rw [← h1 (T.ι f), h2, h2']
    exact (hn f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [h3, h3']
    exact le_max_of_le_right (norm_le_pi_norm (a'' - a') i)

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
