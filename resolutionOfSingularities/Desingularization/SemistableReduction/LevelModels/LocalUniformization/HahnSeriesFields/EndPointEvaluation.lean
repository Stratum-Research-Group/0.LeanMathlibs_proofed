import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TargetPoint
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

noncomputable def evalAtEndPoint (B : EvalOnClosure.BaseData k κ v U) : MvPolynomial (Fin N) K →+* B.admissibleSubring :=
  eval₂Hom ((B.W₀ : K →+* RealHahnSeriesField κ).codRestrict B.admissibleSubring (targetPoint_mem_admissibleSubring B)) fun i => ⟨B.c₀ i, param_mem_rangeClosure B.adm i⟩

theorem coe_evalAtEndPoint (B : EvalOnClosure.BaseData k κ v U) (q : MvPolynomial (Fin N) K) :
    (evalAtEndPoint B q : RealHahnSeriesField κ) = evalAt B.W₀ B.c₀ q := by
  have : B.admissibleSubring.subtype.comp (evalAtEndPoint B) = evalAt B.W₀ B.c₀ :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; rfl)
      (fun i => by simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; rfl)
  exact DFunLike.congr_fun this q

theorem evalOnClosure_evalAtEndPoint (B : EvalOnClosure.BaseData k κ v U) {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin N → RealHahnSeriesField κ}
    (h : IsAdmissible v U Q c) (q : MvPolynomial (Fin N) K) :
    evalOnClosure B.adm B.gauss h (evalAtEndPoint B q) = evalAt (B.transformedPoint h) c q := by
  have : (evalOnClosure B.adm B.gauss h).comp (evalAtEndPoint B) = evalAt (B.transformedPoint h) c :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]
        rw [B.transformedPoint_of_mem_comapClosure h a (targetPoint_mem_admissibleSubring B a)]; rfl)
      (fun i => by
        simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]
        exact evalOnClosure_param B.adm B.gauss h i)
  exact DFunLike.congr_fun this q

theorem evalOnClosure_transformedPoint (B : EvalOnClosure.BaseData k κ v U) {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin N → RealHahnSeriesField κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.transformedPoint h) c) (x : B.admissibleSubring) :
    evalOnClosure B.adm B.gauss h' x = evalOnClosure B.adm B.gauss h ⟨_, evalOnClosure_mem_admissibleSubring B x⟩ := by
  refine rangeClosure_induction (p := fun x => evalOnClosure B.adm B.gauss h' x = evalOnClosure B.adm B.gauss h ⟨_, evalOnClosure_mem_admissibleSubring B x⟩)
    (isClosed_eq (continuous_evalOnClosure _ _ h') ((continuous_evalOnClosure _ _ h).comp
      ((continuous_evalOnClosure _ _ (isAdmissible_targetPoint B)).subtype_mk _))) (fun r => ?_) x
  rw [evalOnClosure_awayLift]
  have hval : ∀ y : B.admissibleSubring, (y : RealHahnSeriesField κ) = awayLift U B.W₀ B.c₀ (isAdmissible_targetPoint B).evalAt_ne_zero r →
      evalOnClosure B.adm B.gauss h y = awayLift U (B.transformedPoint h) c h'.evalAt_ne_zero r := fun y hy => by
    have key : ∀ (r' : Localization.Away U),
        evalOnClosure B.adm B.gauss h ⟨_, awayLift_targetPoint_mem_admissibleSubring B r'⟩ = awayLift U (B.transformedPoint h) c h'.evalAt_ne_zero r' := fun r' =>
      awayLift_unique U (φ := fun r' => evalOnClosure B.adm B.gauss h ⟨_, awayLift_targetPoint_mem_admissibleSubring B r'⟩) (fun r' p n e => by
        have e1 : (⟨_, awayLift_targetPoint_mem_admissibleSubring B r'⟩ : B.admissibleSubring) * evalAtEndPoint B U ^ n = evalAtEndPoint B p := Subtype.ext (by
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, coe_evalAtEndPoint]
          exact awayLift_mul_pow U B.W₀ B.c₀ (isAdmissible_targetPoint B).evalAt_ne_zero e)
        have e2 := congrArg (evalOnClosure B.adm B.gauss h) e1
        rw [map_mul, map_pow, evalOnClosure_evalAtEndPoint, evalOnClosure_evalAtEndPoint] at e2
        exact e2) r'
    rw [← key r]; congr 1; exact Subtype.ext hy
  exact (hval _ (evalOnClosure_awayLift B.adm B.gauss (isAdmissible_targetPoint B) r)).symm

theorem transformedPoint_withEndPoint_transformedPoint (B : EvalOnClosure.BaseData k κ v U) (W : K →ₐ[k] RealHahnSeriesField κ) (sg : HasSameLeadingTerms B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (hback : (withEndPoint B W sg frac).transformedPoint (isAdmissible_targetPoint B) = B.P₀) {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin N → RealHahnSeriesField κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.transformedPoint h) c) : (withEndPoint B W sg frac).transformedPoint h' = Q := by
  refine AlgHom.ext fun z => ?_
  have e1 := (withEndPoint B W sg frac).transformedPoint_of_mem_comapClosure h' z (targetPoint_mem_admissibleSubring (withEndPoint B W sg frac) z)
  have e2 := (withEndPoint B W sg frac).transformedPoint_of_mem_comapClosure (isAdmissible_targetPoint B) z (targetPoint_mem_admissibleSubring (withEndPoint B W sg frac) z)
  rw [hback] at e2
  rw [e1]
  change evalOnClosure B.adm B.gauss h' ⟨W z, _⟩ = Q z
  rw [evalOnClosure_transformedPoint B h h']
  have e3 : (⟨_, evalOnClosure_mem_admissibleSubring B ⟨W z, targetPoint_mem_admissibleSubring (withEndPoint B W sg frac) z⟩⟩ : B.admissibleSubring) = ⟨B.P₀ z, point_apply_mem_rangeClosure B.adm z⟩ :=
    Subtype.ext e2.symm
  rw [e3, evalOnClosure_point]

theorem transformedPoint_withEndPoint_eq_basePoint_of_isometry (B : EvalOnClosure.BaseData k κ v U) (W : K →ₐ[k] RealHahnSeriesField κ) (sg : HasSameLeadingTerms B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (γ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (hc : ∀ i, γ (B.c₀ i) = B.c₀ i)
    (hP : (γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp B.P₀ = B.W₀) (hW : (γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp W = B.P₀) :
    (withEndPoint B W sg frac).transformedPoint (isAdmissible_targetPoint B) = B.P₀ ∧ B.transformedPoint (isAdmissible_targetPoint (withEndPoint B W sg frac)) = B.P₀ := by
  have hγi : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by
    rw [← hγ (γ.symm x), AlgEquiv.apply_symm_apply]
  have hci : ∀ i, γ.symm (B.c₀ i) = B.c₀ i := fun i => by
    conv_lhs => rw [← hc i]
    exact γ.symm_apply_apply _
  have hPi : (γ.symm : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp B.W₀ = B.P₀ := by
    rw [← hP]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  have hWi : (γ.symm : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp B.P₀ = W := by
    rw [← hW]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  constructor
  · have h1 := (withEndPoint B W sg frac).comp_transformedPoint (withEndPoint B W sg frac).adm γ hγ
    rw [EvalOnClosure.BaseData.transformedPoint_admissible] at h1
    change (γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp W = _ at h1
    rw [hW] at h1
    have h2 : (withEndPoint B W sg frac).transformedPoint (isAdmissible_targetPoint B) =
        (withEndPoint B W sg frac).transformedPoint (isAdmissible_comp γ hγ (withEndPoint B W sg frac).adm) :=
      transformedPoint_congr (withEndPoint B W sg frac) hP.symm (funext hc).symm _ _
    exact h2.trans h1.symm
  · have h1 := B.comp_transformedPoint B.adm γ.symm hγi
    rw [EvalOnClosure.BaseData.transformedPoint_admissible, hPi] at h1
    have h2 : B.transformedPoint (isAdmissible_targetPoint (withEndPoint B W sg frac)) = B.transformedPoint (isAdmissible_comp γ.symm hγi B.adm) :=
      transformedPoint_congr B hWi.symm (funext hci).symm _ _
    exact h2.trans h1.symm

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
