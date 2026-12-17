import Desingularization.SemistableReduction.EquivariantFamilies.MoveComposition
import Desingularization.SemistableReduction.EquivariantFamilies.GenericTranslate
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.SemistableReduction.EquivariantActions.GenericTranslate Desingularization.AbsorbingWords.GenericFamilyEvaluation
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem isPointOverValuation_of_mem_pointsOver {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P :=
  fun f => NNReal.eq (by rw [coe_nnnorm]; exact h f)

theorem mem_pointsOver_of_isPointOverValuation {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsPointOverValuation (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P) : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    rw [coe_nnnorm] at this
    exact this

theorem isOverValuation_of_mem_pointsOver {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P :=
  fun f => NNReal.eq (by change ‖P f‖ = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖; exact h f)

theorem mem_pointsOver_of_isOverValuation {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P) : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    exact this

theorem val_mem_pointsOver : (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := fun _ => rfl

theorem act_mem_pointsOver [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    {s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ l, ‖s l‖ ≤ 1) : ℓ.act P s ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  mem_pointsOver_of_isPointOverValuation (HenselianExtensionMap.isPointOverValuation_act ℓ (isPointOverValuation_of_mem_pointsOver hP) hs)

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K)) (Desingularization.AbsorbingWords.GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem index_eq_of_sameGraded (hC : IsAttachedSystem T S) {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (h : Desingularization.AbsorbingWords.SameGraded P Q) : S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) := by
  rw [hC.1, hC.1]
  exact Quotient.sound h

section
variable (hC : IsAttachedSystem T S) (t : I) (j₀ : Fin N) (ℓ ℓi : HenselianPointAction k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
  (hact : ∀ {b a' Q Q'}, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → (T t).IsTransformedEmbedding b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀])
include hC hact

theorem movePreservesIndex_of_preservesGradedFibers [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hgr : PreservesSameGraded ℓ) : S.MovePreservesIndex t := by
  intro y b hb
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
  have cB : (fun j => (Desingularization.AbsorbingWords.RealHahnSeries.C (b j)).coeff 0) = b := funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  obtain ⟨Q', hQ', hm, he⟩ := exists_isTransformedEmbedding_move_eq hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (b j)) hQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  have e := hact hQ hm
  simp only [if_true] at e
  subst e
  exact (index_eq_of_sameGraded hC hQ hQ' (hgr Q _ (isPointOverValuation_of_mem_pointsOver hQ) fun i => by
    fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)).symm

theorem move_move_eq_move_of_add (hadd : ∀ P s t, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      IsNear (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t]))
    (y : Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K)) (a a' a'' : Fin N → κ)
    (hind : AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a a')) (hl : S.IsLegal y a'')
    (h0 : a'' j₀ = a j₀ + a' j₀) :
    S.mv (t, true) a' (S.mv (t, true) a y) = S.mv (t, true) a'' y := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_mkPointClassOver y
  have cC : ∀ b : Fin N → κ, (fun j => (Desingularization.AbsorbingWords.RealHahnSeries.C (b j)).coeff 0) = b :=
    fun b => funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  obtain ⟨Q₁, hQ₁, hm1, he1⟩ := exists_isTransformedEmbedding_move_eq hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a j)) hQ
    (by rw [cC]; exact hind.comp Sum.inl Sum.inl_injective)
  rw [cC] at he1
  obtain ⟨Q₂, hQ₂, hm2, he2⟩ := exists_isTransformedEmbedding_move_eq hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a' j)) hQ₁
    (by rw [cC, ← he1]; exact isLegal_move_of_algebraicIndependent t _ hind)
  rw [cC] at he2
  obtain ⟨Q₃, hQ₃, hm3, he3⟩ := exists_isTransformedEmbedding_move_eq hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a'' j)) hQ
    (by rw [cC]; exact hl)
  rw [cC] at he3
  rw [he1, he2, he3]
  refine mkPointClassOver_eq_of_isNear _ _ ?_
  have e1 := hact hQ hm1
  have e2 := hact hQ₁ hm2
  have e3 := hact hQ hm3
  simp only [if_true] at e1 e2 e3
  rw [e2, e1, e3, h0, map_add, add_comm (Desingularization.AbsorbingWords.RealHahnSeries.C (a j₀))]
  exact hadd Q _ _ (isOverValuation_of_mem_pointsOver hQ) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)

theorem exists_move_ne_of_not_isNear {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    (hne : ¬ IsNear K.val (ℓ.act K.val ![a j₀])) :
    ∃ y a', S.IsLegal y a' ∧ S.mv (t, true) a' y ≠ y := by
  have hg := isGaussPoint_of_isGaussTuple hG
  have hl : S.IsLegal (Desingularization.AbsorbingWords.mkPointClassOver K.val val_mem_pointsOver) (fun j => (a j).coeff 0) := by
    unfold Desingularization.AbsorbingWords.MoveSystem.IsLegal
    rw [defField_index_mkPointClassOver_eq hC]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint hg
  obtain ⟨Q', hQ', hm, he⟩ := exists_isTransformedEmbedding_move_eq hC t true hg.1 val_mem_pointsOver hl
  refine ⟨_, _, hl, fun h => hne ?_⟩
  rw [he] at h
  have e := hact val_mem_pointsOver hm
  simp only [if_true] at e
  rw [← e]
  exact (isNear_of_mkPointClassOver_eq h).symm

end

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
