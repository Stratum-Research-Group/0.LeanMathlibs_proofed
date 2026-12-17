import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateFieldMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_of_norm_sub_lt_one coeff_zero_eq_zero_iff coeff_zero_eval₂ coeff_zero_mul coeff_zero_one isGaussPoint_of_isMove
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
section
variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ)]
  [Algebra k₀ κ] {N : ℕ}

theorem isGaussPoint_of_algebraicIndependent [hT : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround k₀ k κ] {Q : K →ₐ[k] Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ} {a : Fin N → Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ} (ha : ∀ j, ‖a j‖ ≤ 1)
    (h : AlgebraicIndependent (hT.residueFieldOfPoint Q) fun j => (a j).coeff 0) : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGaussPoint Q a := by
  classical
  refine ⟨ha, fun f m' => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨m, hm, hmax⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.exists_coeff_ne_zero_norm_le Q hf
  refine (hmax m').trans ?_
  have hp : 0 < ‖Q (f.coeff m)‖ := by simpa using hm
  set g := C (f.coeff m)⁻¹ * f with hg
  have h1 : ∀ n, ‖Q (g.coeff n)‖ ≤ 1 := fun n => by
    rw [hg, coeff_C_mul, map_mul, map_inv₀, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax n) hp.le
  have h2 : g.coeff m = 1 := by rw [hg, coeff_C_mul, inv_mul_cancel₀ hm]
  have h3 : 1 ≤ ‖eval₂ (Q : K →+* Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ) a g‖ := by
    by_contra hlt
    have h4 := (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff (not_le.1 hlt).le).2 (not_le.1 hlt)
    rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eval₂_of_norm_le_one ha h1] at h4
    have h5 := algebraicIndependent_iff.1 h
      (∑ n ∈ g.support, monomial n (⟨(Q (g.coeff n)).coeff 0, _, h1 n, rfl⟩ : hT.residueFieldOfPoint Q))
      ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.aeval_sum_monomial _ _ _).trans h4)
    have h6 := congrArg (coeff m) h5
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, MvPolynomial.coeff_zero_apply] at h6
    rw [if_pos (by rw [h2]; exact one_ne_zero)] at h6
    have h7 : (Q (g.coeff m)).coeff 0 = 0 := congrArg Subtype.val h6
    rw [h2, map_one, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_one] at h7
    exact one_ne_zero h7
  rw [hg, eval₂_mul, eval₂_C, norm_mul, map_inv₀, norm_inv] at h3
  exact (mul_one _).symm.trans_le ((le_inv_mul_iff₀ hp).1 h3)

theorem algebraicIndependent_of_isGaussPoint [hT : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround k₀ k κ] {Q : K →ₐ[k] Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ} {a : Fin N → Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ} (h : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGaussPoint Q a) :
    AlgebraicIndependent (hT.residueFieldOfPoint Q) fun j => (a j).coeff 0 := by
  classical
  refine algebraicIndependent_iff.2 fun p hp => ?_
  choose l hl1 hl2 using fun x : hT.residueFieldOfPoint Q => hT.mem_residueFieldOfPoint_iff.1 x.2
  set g : MvPolynomial (Fin N) K := ∑ m ∈ p.support, monomial m (l (p.coeff m)) with hg
  have h1 : ∀ m, g.coeff m = if m ∈ p.support then l (p.coeff m) else 0 := fun m => by
    simp only [hg, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  have h2 : ∀ m, ‖Q (g.coeff m)‖ ≤ 1 := fun m => by
    rw [h1]
    split_ifs
    exacts [hl1 _, by simp]
  have h3 : ∀ m, (Q (g.coeff m)).coeff 0 = p.coeff m := fun m => by
    rw [h1]
    split_ifs with hm
    · exact (hl2 _).symm
    · simp [notMem_support_iff.1 hm]
  have h4 : (eval₂ (Q : K →+* Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ) a g).coeff 0 = 0 := by
    rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eval₂_of_norm_le_one h.1 h2, ← hp]
    conv_rhs => rw [p.as_sum, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.aeval_sum_monomial]
    simp only [h3]
    refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
    · by_contra h0
      exact mem_support_iff.1 hm (by rw [h1, if_neg h0])
    · rw [← h3, notMem_support_iff.1 hm']
      simp
  have h5 := (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.norm_eval₂_le h.1 zero_le_one h2)).1 h4
  ext m
  rw [← h3, (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff (h2 m)).2 ((h.2 g m).trans_lt h5)]
  simp

variable {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ}
variable {T : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily k E v N} {b : Bool} {a' : Fin N → Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ} {Q Q' : K →ₐ[k] Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ}

theorem residueFieldOfPoint_le_sup_adjoin_of_isMove [hT : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround k₀ k κ] [IsUltrametricDist E] (h : T.IsMove b a' Q Q') :
    hT.residueFieldOfPoint Q' ≤ hT.residueFieldOfPoint Q ⊔ IntermediateField.adjoin k₀ (range fun i => (a' i).coeff 0) := by
  have g1 := (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isGaussPoint_of_isMove h).1
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  rintro _ ⟨f, hf, rfl⟩
  rw [h4] at hf ⊢
  generalize (if b then T.Φ else T.Φ.symm) (T.ι f) = x at hf
  rcases hf.lt_or_eq with hx | hx
  · rw [(Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff hf).2 hx]
    exact zero_mem _
  obtain ⟨p, q, hp, hq, hq1, hd⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.exists_norm_mul_eval₂_sub_eval₂_lt_one T ((h1 x).symm.trans hx)
  have e : ∀ p, j (eval₂ (T.ι : K →+* E) T.a p) = eval₂ (Q : K →+* Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ) a' p := fun p => by
    rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.map_eval₂, show j.comp T.ι = Q from AlgHom.ext h2, funext h3]
  rw [← h1, map_sub, map_mul, e, e] at hd
  rw [← h1, e] at hq1
  have hm : ∀ p : MvPolynomial (Fin N) K, (∀ m, ‖T.ι (p.coeff m)‖ ≤ 1) →
      (eval₂ (Q : K →+* Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.OfResidueField κ) a' p).coeff 0 ∈
        hT.residueFieldOfPoint Q ⊔ IntermediateField.adjoin k₀ (range fun i => (a' i).coeff 0) := fun p hp => by
    have hp' : ∀ m, ‖Q (p.coeff m)‖ ≤ 1 := fun m => by rw [← h2, h1]; exact hp m
    rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eval₂_of_norm_le_one g1 hp']
    refine sum_mem fun m _ => mul_mem ((le_sup_left : hT.residueFieldOfPoint Q ≤ _) ⟨_, hp' m, rfl⟩)
      (prod_mem fun i _ => pow_mem ?_ _)
    exact (le_sup_right : _ ≤ hT.residueFieldOfPoint Q ⊔ _) (IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩)
  have h5 := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one hd
  rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hf hq1.le] at h5
  rw [eq_div_of_mul_eq (fun h0 => ((Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_zero_iff hq1.le).1 h0).ne hq1) h5]
  exact div_mem (hm p hp) (hm q hq)

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
