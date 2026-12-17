import Desingularization.SemistableReduction.EquivariantFamilies.TerminalPointClosureSubring
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MoveChain
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

noncomputable def evalAtEndPoint (B : SeriesEvaluationOnClosure.BaseData k κ v U) : MvPolynomial (Fin N) K →+* B.closureSubring :=
  eval₂Hom ((B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict B.closureSubring (terminalPoint_mem_closureSubring B)) fun i => ⟨B.c₀ i, parameter_mem_rangeClosure B.adm i⟩

theorem coe_evalAtEndPoint (B : SeriesEvaluationOnClosure.BaseData k κ v U) (q : MvPolynomial (Fin N) K) :
    (evalAtEndPoint B q : Desingularization.AbsorbingWords.RealHahnSeries κ) = evalAtPoint B.W₀ B.c₀ q := by
  have : B.closureSubring.subtype.comp (evalAtEndPoint B) = evalAtPoint B.W₀ B.c₀ :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAtPoint_C]; rfl)
      (fun i => by simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAtPoint_X]; rfl)
  exact DFunLike.congr_fun this q

theorem evalOnClosure_evalAtEndPoint (B : SeriesEvaluationOnClosure.BaseData k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (q : MvPolynomial (Fin N) K) :
    evalOnClosure B.adm B.gauss h (evalAtEndPoint B q) = evalAtPoint (B.transportedPoint h) c q := by
  have : (evalOnClosure B.adm B.gauss h).comp (evalAtEndPoint B) = evalAtPoint (B.transportedPoint h) c :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAtPoint_C]
        rw [B.transportedPoint_of_mem_preimageSubring h a (terminalPoint_mem_closureSubring B a)]; rfl)
      (fun i => by
        simp only [evalAtEndPoint, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAtPoint_X]
        exact evalOnClosure_coord B.adm B.gauss h i)
  exact DFunLike.congr_fun this q

theorem evalOnClosure_transportedPoint (B : SeriesEvaluationOnClosure.BaseData k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.transportedPoint h) c) (x : B.closureSubring) :
    evalOnClosure B.adm B.gauss h' x = evalOnClosure B.adm B.gauss h ⟨_, evalOnClosure_mem_closureSubring B x⟩ := by
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure_induction (p := fun x => evalOnClosure B.adm B.gauss h' x = evalOnClosure B.adm B.gauss h ⟨_, evalOnClosure_mem_closureSubring B x⟩)
    (isClosed_eq (continuous_evalOnClosure _ _ h') ((continuous_evalOnClosure _ _ h).comp
      ((continuous_evalOnClosure _ _ (isAdmissible_terminalPoint B)).subtype_mk _))) (fun r => ?_) x
  rw [evalOnClosure_awayLift]
  have hval : ∀ y : B.closureSubring, (y : Desingularization.AbsorbingWords.RealHahnSeries κ) = awayLift U B.W₀ B.c₀ (isAdmissible_terminalPoint B).evalAtPoint_ne_zero r →
      evalOnClosure B.adm B.gauss h y = awayLift U (B.transportedPoint h) c h'.evalAtPoint_ne_zero r := fun y hy => by
    have key : ∀ (r' : Localization.Away U),
        evalOnClosure B.adm B.gauss h ⟨_, awayLift_terminalPoint_mem B r'⟩ = awayLift U (B.transportedPoint h) c h'.evalAtPoint_ne_zero r' := fun r' =>
      eq_awayLift U (φ := fun r' => evalOnClosure B.adm B.gauss h ⟨_, awayLift_terminalPoint_mem B r'⟩) (fun r' p n e => by
        have e1 : (⟨_, awayLift_terminalPoint_mem B r'⟩ : B.closureSubring) * evalAtEndPoint B U ^ n = evalAtEndPoint B p := Subtype.ext (by
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, coe_evalAtEndPoint]
          exact awayLift_mul_pow U B.W₀ B.c₀ (isAdmissible_terminalPoint B).evalAtPoint_ne_zero e)
        have e2 := congrArg (evalOnClosure B.adm B.gauss h) e1
        rw [map_mul, map_pow, evalOnClosure_evalAtEndPoint, evalOnClosure_evalAtEndPoint] at e2
        exact e2) r'
    rw [← key r]; congr 1; exact Subtype.ext hy
  exact (hval _ (evalOnClosure_awayLift B.adm B.gauss (isAdmissible_terminalPoint B) r)).symm

theorem withEndPoint_transportedPoint_eq_self_of_basePoint (B : SeriesEvaluationOnClosure.BaseData k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAtPoint_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAtPoint_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (hback : (withEndPoint B W sg frac).transportedPoint (isAdmissible_terminalPoint B) = B.P₀) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.transportedPoint h) c) : (withEndPoint B W sg frac).transportedPoint h' = Q := by
  refine AlgHom.ext fun z => ?_
  have e1 := (withEndPoint B W sg frac).transportedPoint_of_mem_preimageSubring h' z (terminalPoint_mem_closureSubring (withEndPoint B W sg frac) z)
  have e2 := (withEndPoint B W sg frac).transportedPoint_of_mem_preimageSubring (isAdmissible_terminalPoint B) z (terminalPoint_mem_closureSubring (withEndPoint B W sg frac) z)
  rw [hback] at e2
  rw [e1]
  change evalOnClosure B.adm B.gauss h' ⟨W z, _⟩ = Q z
  rw [evalOnClosure_transportedPoint B h h']
  have e3 : (⟨_, evalOnClosure_mem_closureSubring B ⟨W z, terminalPoint_mem_closureSubring (withEndPoint B W sg frac) z⟩⟩ : B.closureSubring) = ⟨B.P₀ z, apply_mem_rangeClosure B.adm z⟩ :=
    Subtype.ext e2.symm
  rw [e3, evalOnClosure_algHom]

theorem transportedPoint_withEndPoint_eq_basePoint_of_isometry (B : SeriesEvaluationOnClosure.BaseData k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAtPoint_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAtPoint_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (hc : ∀ i, γ (B.c₀ i) = B.c₀ i)
    (hP : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.P₀ = B.W₀) (hW : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W = B.P₀) :
    (withEndPoint B W sg frac).transportedPoint (isAdmissible_terminalPoint B) = B.P₀ ∧ B.transportedPoint (isAdmissible_terminalPoint (withEndPoint B W sg frac)) = B.P₀ := by
  have hγi : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by
    rw [← hγ (γ.symm x), AlgEquiv.apply_symm_apply]
  have hci : ∀ i, γ.symm (B.c₀ i) = B.c₀ i := fun i => by
    conv_lhs => rw [← hc i]
    exact γ.symm_apply_apply _
  have hPi : (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.W₀ = B.P₀ := by
    rw [← hP]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  have hWi : (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.P₀ = W := by
    rw [← hW]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  constructor
  · have h1 := (withEndPoint B W sg frac).comp_transportedPoint (withEndPoint B W sg frac).adm γ hγ
    rw [SeriesEvaluationOnClosure.BaseData.transportedPoint_self] at h1
    change (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W = _ at h1
    rw [hW] at h1
    have h2 : (withEndPoint B W sg frac).transportedPoint (isAdmissible_terminalPoint B) =
        (withEndPoint B W sg frac).transportedPoint (isAdmissible_algEquiv_comp γ hγ (withEndPoint B W sg frac).adm) :=
      transportedPoint_congr (withEndPoint B W sg frac) hP.symm (funext hc).symm _ _
    exact h2.trans h1.symm
  · have h1 := B.comp_transportedPoint B.adm γ.symm hγi
    rw [SeriesEvaluationOnClosure.BaseData.transportedPoint_self, hPi] at h1
    have h2 : B.transportedPoint (isAdmissible_terminalPoint (withEndPoint B W sg frac)) = B.transportedPoint (isAdmissible_algEquiv_comp γ.symm hγi B.adm) :=
      transportedPoint_congr B hWi.symm (funext hci).symm _ _
    exact h2.trans h1.symm

end

end Desingularization.SemistableReduction.EquivariantActions.MoveChain
