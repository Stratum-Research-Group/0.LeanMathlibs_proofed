import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometricLetterActions
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem sum_coordForm_mul {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, ((coordForm e M f i m : ℤ) : Ω) * z m) = fun i => z (f i) := by
  funext i; simp [coordForm]

theorem sum_coordForm_add_mul {M : ℕ} (f g : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, (((coordForm e M f + coordForm e M g) i m : ℤ) : Ω) * z m) = fun i => z (f i) + z (g i) := by
  funext i; simp [coordForm, add_mul, Finset.sum_add_distrib]

section
variable (Lt : AdjoinedLetters K a FF ℓA Θ Θi)

theorem letters_thetaIndex (b : Bool) : letters Lt (thetaIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaIndex]

theorem letters_familyIndex (b : Bool) (t : Fin n) : letters Lt (familyIndex n nA b t) = Lt.φ' b t := by
  cases b
  · simp only [letters, familyIndex, Bool.false_eq_true, if_false]
    rw [Fin.append_left, Fin.append_right]
  · simp only [letters, familyIndex, if_true]
    rw [Fin.append_left, Fin.append_left, Fin.append_right]

theorem letters_letterIndex (l : Fin nA) : letters Lt (letterIndex n nA l) = Lt.A' l := by
  simp [letters, letterIndex]

theorem thetaAct_not_thetaAct (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    (Lt.Θ' (!b)).act ((Lt.Θ' b).act P s) s = P := by
  have h1 := isometric_thetaAct Lt hG TH b hP hs
  refine algHom_ext_of_baseInclusion (fun f => ?_) (fun i => by rw [thetaAct_param Lt _ h1 hs, thetaAct_param Lt _ hP hs])
  rw [thetaAct_baseInclusion Lt _ h1 hs]
  have e1 : ((Lt.Θ' b).act P s).comp (baseInclusion K a) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s :=
    AlgHom.ext fun f => thetaAct_baseInclusion Lt b hP hs f
  rw [e1]
  cases b
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.preservesValuation_comp hs).2]; rfl
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.preservesValuation_comp hs).1]; rfl

theorem familyAct_not_familyAct (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) (b : Bool) (t : Fin n)
    {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) (s s' : Fin e → Ω) :
    (Lt.φ' (!b) t).act ((Lt.φ' b t).act P s) s' = P := by
  obtain ⟨j, hj, hjP⟩ := exists_algEquiv_norm_eq_extending hB hK hP
  set gb : Ω ≃ₐ[k] Ω := if b then (FF t).g else (FF t).g.symm with hgb
  have hgn : ∀ z, ‖gb z‖ = ‖z‖ := norm_familyMap_apply (FF t) b
  have hj' : ∀ f : adjoinParams K a, (gb.trans j) f = (Lt.φ' b t).act P s f := fun f => by
    rw [familyAct_apply Lt b t s j hj hjP]; rfl
  ext f
  rw [familyAct_apply Lt (!b) t s' (gb.trans j) (fun z => by simp [hj, hgn]) hj']
  rw [AlgEquiv.trans_apply, ← hjP]
  congr 1
  cases b
  · simp [hgb]
  · simp [hgb]

end

theorem evalWord_nil {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X) (z : Fin M → F) (Q : X) :
    evalWord act [] z Q = Q := rfl

theorem evalWord_cons {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X)
    (l : Fin n × (Fin e → Fin M → ℤ)) (w : Word n e M) (z : Fin M → F) (Q : X) :
    evalWord act (l :: w) z Q = evalWord act w z (act l.1 (fun i => ∑ m, (l.2 i m : F) * z m) Q) := rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
