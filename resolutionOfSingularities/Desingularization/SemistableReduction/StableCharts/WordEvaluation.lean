import Desingularization.SemistableReduction.StableCharts.IsometricLetters
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem sum_coordinateForm_mul {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, ((coordinateForm e M f i m : ℤ) : Ω) * z m) = fun i => z (f i) := by
  funext i
  simp [coordinateForm]

theorem sum_coordinateForm_add_mul {M : ℕ} (f g : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, (((coordinateForm e M f + coordinateForm e M g) i m : ℤ) : Ω) * z m) = fun i => z (f i) + z (g i) := by
  funext i
  simp [coordinateForm, add_mul, Finset.sum_add_distrib]

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem letters_thetaLetterIndex (b : Bool) : letters Lt (thetaLetterIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaLetterIndex]

theorem letters_familyLetterIndex (b : Bool) (t : Fin n) : letters Lt (familyLetterIndex n nA b t) = Lt.φ' b t := by
  cases b
  · simp only [letters, familyLetterIndex, Bool.false_eq_true, if_false]
    rw [Fin.append_left, Fin.append_right]
  · simp only [letters, familyLetterIndex, if_true]
    rw [Fin.append_left, Fin.append_left, Fin.append_right]

theorem letters_extraLetterIndex (l : Fin nA) : letters Lt (extraLetterIndex n nA l) = Lt.A' l := by
  simp [letters, extraLetterIndex]

theorem thetaLetter_act_not_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    (Lt.Θ' (!b)).act ((Lt.Θ' b).act P s) s = P := by
  have h1 := isIsometric_thetaLetter_act Lt hG TH b hP hs
  refine adjoinTuple_algHom_ext (fun f => ?_) (fun i => by rw [thetaLetter_act_tuple Lt _ h1 hs, thetaLetter_act_tuple Lt _ hP hs])
  rw [thetaLetter_act_inclusionAdjoin Lt _ h1 hs]
  have e1 : ((Lt.Θ' b).act P s).comp (inclusionAdjoin K a) = (if b then Θ else Θi).act (P.comp (inclusionAdjoin K a)) s :=
    AlgHom.ext fun f => thetaLetter_act_inclusionAdjoin Lt b hP hs f
  rw [e1]
  cases b
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.isOverValuation_comp_inclusionAdjoin hs).2]; rfl
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.isOverValuation_comp_inclusionAdjoin hs).1]; rfl

theorem familyLetter_act_not_act (hB : LargeField k Ω) (hK : Algebra.EssFiniteType k K) (b : Bool) (t : Fin n)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) (s s' : Fin e → Ω) :
    (Lt.φ' (!b) t).act ((Lt.φ' b t).act P s) s' = P := by
  obtain ⟨j, hj, hjP⟩ := exists_isometric_algEquiv_extending hB hK hP
  set gb : Ω ≃ₐ[k] Ω := if b then (FF t).g else (FF t).g.symm with hgb
  have hgn : ∀ z, ‖gb z‖ = ‖z‖ := norm_toAlgEquiv_or_symm_apply (FF t) b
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
    (l : Fin n × (Fin e → Fin M → ℤ)) (w : ActionWord n e M) (z : Fin M → F) (Q : X) :
    evalWord act (l :: w) z Q = evalWord act w z (act l.1 (fun i => ∑ m, (l.2 i m : F) * z m) Q) := rfl

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
