import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ComposableMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hT : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}

theorem isIsometricPoint_of_mem_pointsOverValuation {P : K →ₐ[k] RealHahnSeriesField κ} (h : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) : IsIsometricPoint (restrictValuation (normValuation (RealHahnSeriesField κ)) K) P :=
  fun f => NNReal.eq (by rw [coe_nnnorm]; exact h f)

theorem mem_pointsOverValuation_of_isIsometricPoint {P : K →ₐ[k] RealHahnSeriesField κ} (h : IsIsometricPoint (restrictValuation (normValuation (RealHahnSeriesField κ)) K) P) : P ∈ pointsOverValuation k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    rw [coe_nnnorm] at this
    exact this

theorem preservesValuation_of_mem_pointsOverValuation {P : K →ₐ[k] RealHahnSeriesField κ} (h : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) : PreservesValuation (normValuation (RealHahnSeriesField κ)) P :=
  fun f => NNReal.eq (by change ‖P f‖ = ‖(f : RealHahnSeriesField κ)‖; exact h f)

theorem mem_pointsOverValuation_of_preservesValuation {P : K →ₐ[k] RealHahnSeriesField κ} (h : PreservesValuation (normValuation (RealHahnSeriesField κ)) P) : P ∈ pointsOverValuation k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    exact this

theorem val_mem_pointsOverValuation : (K.val : K →ₐ[k] RealHahnSeriesField κ) ∈ pointsOverValuation k κ (normAbsoluteValue K) := fun _ => rfl

theorem letter_act_mem_pointsOverValuation [CompleteSpace (RealHahnSeriesField κ)] [IsAlgClosed (RealHahnSeriesField κ)] {e : ℕ}
    (ℓ : EntireLetter k (restrictValuation (normValuation (RealHahnSeriesField κ)) K) (RealHahnSeriesField κ) e) {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K))
    {s : Fin e → RealHahnSeriesField κ} (hs : ∀ l, ‖s l‖ ≤ 1) : ℓ.act P s ∈ pointsOverValuation k κ (normAbsoluteValue K) :=
  mem_pointsOverValuation_of_isIsometricPoint (ExtensionTransfer.isIsometricPoint_act ℓ (isIsometricPoint_of_mem_pointsOverValuation hP) hs)

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem grade_pointClass_eq_of_hasSameLeadingTerms (hC : IsAttachedSystem T S) {P Q : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K))
    (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)) (h : HasSameLeadingTerms P Q) : S.xi (pointClass P hP) = S.xi (pointClass Q hQ) := by
  rw [hC.1, hC.1]
  exact Quotient.sound h

section
variable (hC : IsAttachedSystem T S) (t : I) (j₀ : Fin N) (ℓ ℓi : EntireLetter k (restrictValuation (normValuation (RealHahnSeriesField κ)) K) (RealHahnSeriesField κ) 1)
  (hact : ∀ {b a' Q Q'}, Q ∈ pointsOverValuation k κ (normAbsoluteValue K) → (T t).IsMove b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀])
include hC hact

theorem isGradedTrivialFamily_of_preservesGradedClass [CompleteSpace (RealHahnSeriesField κ)] [IsAlgClosed (RealHahnSeriesField κ)] (hgr : PreservesGradedClass ℓ) : S.IsGradedTrivialFamily t := by
  intro y b hb
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y
  have cB : (fun j => (RealHahnSeriesField.C (b j)).coeff 0) = b := funext fun j => RealHahnSeriesField.coeff_C_zero _
  obtain ⟨Q', hQ', hm, he⟩ := exists_isMove_of_isLegal hC t true (fun j => RealHahnSeriesField.norm_C_le_one (b j)) hQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  have e := hact hQ hm
  simp only [if_true] at e
  subst e
  exact (grade_pointClass_eq_of_hasSameLeadingTerms hC hQ hQ' (hgr Q _ (isIsometricPoint_of_mem_pointsOverValuation hQ) fun i => by
    fin_cases i; exact RealHahnSeriesField.norm_C_le_one _)).symm

theorem move_move_eq_of_add (hadd : ∀ P s t, PreservesValuation (normValuation (RealHahnSeriesField κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      IsClose (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t]))
    (y : PointClass k κ (normAbsoluteValue K)) (a a' a'' : Fin N → κ)
    (hind : AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a a')) (hl : S.IsLegal y a'')
    (h0 : a'' j₀ = a j₀ + a' j₀) :
    S.mv (t, true) a' (S.mv (t, true) a y) = S.mv (t, true) a'' y := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y
  have cC : ∀ b : Fin N → κ, (fun j => (RealHahnSeriesField.C (b j)).coeff 0) = b :=
    fun b => funext fun j => RealHahnSeriesField.coeff_C_zero _
  obtain ⟨Q₁, hQ₁, hm1, he1⟩ := exists_isMove_of_isLegal hC t true (fun j => RealHahnSeriesField.norm_C_le_one (a j)) hQ
    (by rw [cC]; exact hind.comp Sum.inl Sum.inl_injective)
  rw [cC] at he1
  obtain ⟨Q₂, hQ₂, hm2, he2⟩ := exists_isMove_of_isLegal hC t true (fun j => RealHahnSeriesField.norm_C_le_one (a' j)) hQ₁
    (by rw [cC, ← he1]; exact isLegal_move_of_algebraicIndependent t _ hind)
  rw [cC] at he2
  obtain ⟨Q₃, hQ₃, hm3, he3⟩ := exists_isMove_of_isLegal hC t true (fun j => RealHahnSeriesField.norm_C_le_one (a'' j)) hQ
    (by rw [cC]; exact hl)
  rw [cC] at he3
  rw [he1, he2, he3]
  refine pointClass_eq_of_isNear _ _ ?_
  have e1 := hact hQ hm1
  have e2 := hact hQ₁ hm2
  have e3 := hact hQ hm3
  simp only [if_true] at e1 e2 e3
  rw [e2, e1, e3, h0, map_add, add_comm (RealHahnSeriesField.C (a j₀))]
  exact hadd Q _ _ (preservesValuation_of_mem_pointsOverValuation hQ) (RealHahnSeriesField.norm_C_le_one _) (RealHahnSeriesField.norm_C_le_one _)

theorem exists_move_ne_of_not_isClose {a : Fin N → RealHahnSeriesField κ} (hG : IsGaussTuple (normValuation (RealHahnSeriesField κ)) K.val a 1)
    (hne : ¬ IsClose K.val (ℓ.act K.val ![a j₀])) :
    ∃ y a', S.IsLegal y a' ∧ S.mv (t, true) a' y ≠ y := by
  have hg := isGaussPoint_of_isGaussTuple hG
  have hl : S.IsLegal (pointClass K.val val_mem_pointsOverValuation) (fun j => (a j).coeff 0) := by
    unfold MoveSystem.IsLegal
    rw [residueField_grade_pointClass hC]
    exact CoeffsInBaseField.algebraicIndependent_of_isGaussPoint hg
  obtain ⟨Q', hQ', hm, he⟩ := exists_isMove_of_isLegal hC t true hg.1 val_mem_pointsOverValuation hl
  refine ⟨_, _, hl, fun h => hne ?_⟩
  rw [he] at h
  have e := hact val_mem_pointsOverValuation hm
  simp only [if_true] at e
  rw [← e]
  exact (isNear_of_pointClass_eq h).symm

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
