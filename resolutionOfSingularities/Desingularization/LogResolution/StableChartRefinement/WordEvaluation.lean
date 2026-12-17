import Desingularization.LogResolution.StableChartRefinement.IsometricLetterActions
import Desingularization.LogResolution.StableChartRefinement.LetterWords
import Desingularization.LogResolution.HahnFieldEmbeddings.IntegerMapPresentedFunction
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem sum_coeff_mul_eq_comp {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, ((paramForm e M f i m : ℤ) : Ω) * z m) = fun i => z (f i) := by
  funext i
  simp [paramForm]

theorem sum_coeff_add_mul_eq_add {M : ℕ} (f g : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, (((paramForm e M f + paramForm e M g) i m : ℤ) : Ω) * z m) = fun i => z (f i) + z (g i) := by
  funext i
  simp [paramForm, add_mul, Finset.sum_add_distrib]

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem letters_thetaIndex (b : Bool) : letters Lt (thetaLetterIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaLetterIndex]

theorem letters_familyIndex (b : Bool) (t : Fin n) : letters Lt (phiLetterIndex n nA b t) = Lt.φ' b t := by
  cases b
  · simp only [letters, phiLetterIndex, Bool.false_eq_true, if_false]
    rw [Fin.append_left, Fin.append_right]
  · simp only [letters, phiLetterIndex, if_true]
    rw [Fin.append_left, Fin.append_left, Fin.append_right]

theorem letters_letterIndex (l : Fin nA) : letters Lt (letterIndex n nA l) = Lt.A' l := by
  simp [letters, letterIndex]

theorem thetaLetter_act_not_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    (Lt.Θ' (!b)).act ((Lt.Θ' b).act P s) s = P := by
  have h1 := isIsometric_thetaLetter_act Lt hG TH b hP hs
  refine adjoinTuple_algHom_ext (fun f => ?_) (fun i => by rw [thetaLetter_act_tuple Lt _ h1 hs, thetaLetter_act_tuple Lt _ hP hs])
  rw [thetaLetter_act_baseInclusion Lt _ h1 hs]
  have e1 : ((Lt.Θ' b).act P s).comp (baseInclusion K a) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s :=
    AlgHom.ext fun f => thetaLetter_act_baseInclusion Lt b hP hs f
  rw [e1]
  cases b
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.preservesValuation_comp_baseInclusion hs).2]; rfl
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.preservesValuation_comp_baseInclusion hs).1]; rfl

theorem familyLetter_act_not_act (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (b : Bool) (t : Fin n)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) (s s' : Fin e → Ω) :
    (Lt.φ' (!b) t).act ((Lt.φ' b t).act P s) s' = P := by
  obtain ⟨j, hj, hjP⟩ := exists_isometric_algEquiv_extending hB hK hP
  set gb : Ω ≃ₐ[k] Ω := if b then (FF t).g else (FF t).g.symm with hgb
  have hgn : ∀ z, ‖gb z‖ = ‖z‖ := norm_toAlgEquiv_ite_symm_apply (FF t) b
  have hj' : ∀ f : adjoinTuple K a, (gb.trans j) f = (Lt.φ' b t).act P s f := fun f => by
    rw [familyLetter_act_apply Lt b t s j hj hjP]; rfl
  ext f
  rw [familyLetter_act_apply Lt (!b) t s' (gb.trans j) (fun z => by simp [hj, hgn]) hj']
  rw [AlgEquiv.trans_apply, ← hjP]
  congr 1
  cases b
  · simp [hgb]
  · simp [hgb]

end

theorem evalWord_nil {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X) (z : Fin M → F) (Q : X) :
    evalWord act [] z Q = Q := rfl

theorem evalWord_cons {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X)
    (l : Fin n × (Fin e → Fin M → ℤ)) (w : LetterWord n e M) (z : Fin M → F) (Q : X) :
    evalWord act (l :: w) z Q = evalWord act w z (act l.1 (fun i => ∑ m, (l.2 i m : F) * z m) Q) := rfl

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
