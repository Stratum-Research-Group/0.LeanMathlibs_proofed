import Desingularization.LogResolution.ThickLocalUniformization.EndPoint
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

noncomputable def evalAtBase (B : LetterSetup.GaussBase k κ v U) : MvPolynomial (Fin N) K →+* B.closureSubring :=
  eval₂Hom ((B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict B.closureSubring (endPoint_mem_closureSubring B)) fun i => ⟨B.c₀ i, param_mem_rangeClosure B.adm i⟩

theorem coe_evalAtBase (B : LetterSetup.GaussBase k κ v U) (q : MvPolynomial (Fin N) K) :
    (evalAtBase B q : Desingularization.AbsorbingWords.RealHahnSeries κ) = evalAt B.W₀ B.c₀ q := by
  have : B.closureSubring.subtype.comp (evalAtBase B) = evalAt B.W₀ B.c₀ :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; rfl)
      (fun i => by simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; rfl)
  exact DFunLike.congr_fun this q

theorem closureEval_evalAtBase (B : LetterSetup.GaussBase k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (q : MvPolynomial (Fin N) K) :
    closureEval B.adm B.gauss h (evalAtBase B q) = evalAt (B.pointOf h) c q := by
  have : (closureEval B.adm B.gauss h).comp (evalAtBase B) = evalAt (B.pointOf h) c :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]
        rw [B.pointOf_eq_closureEval_of_mem h a (endPoint_mem_closureSubring B a)]; rfl)
      (fun i => by
        simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]
        exact closureEval_param_apply B.adm B.gauss h i)
  exact DFunLike.congr_fun this q

theorem closureEval_pointOf_eq (B : LetterSetup.GaussBase k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.pointOf h) c) (x : B.closureSubring) :
    closureEval B.adm B.gauss h' x = closureEval B.adm B.gauss h ⟨_, closureEval_endPoint_mem B x⟩ := by
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure_induction (p := fun x => closureEval B.adm B.gauss h' x = closureEval B.adm B.gauss h ⟨_, closureEval_endPoint_mem B x⟩)
    (isClosed_eq (continuous_closureEval _ _ h') ((continuous_closureEval _ _ h).comp
      ((continuous_closureEval _ _ (isAdmissible_endPoint B)).subtype_mk _))) (fun r => ?_) x
  rw [closureEval_awayLift]
  have hval : ∀ y : B.closureSubring, (y : Desingularization.AbsorbingWords.RealHahnSeries κ) = awayLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r →
      closureEval B.adm B.gauss h y = awayLift U (B.pointOf h) c h'.evalAt_ne_zero r := fun y hy => by
    have key : ∀ (r' : Localization.Away U),
        closureEval B.adm B.gauss h ⟨_, awayLift_endPoint_mem B r'⟩ = awayLift U (B.pointOf h) c h'.evalAt_ne_zero r' := fun r' =>
      eq_awayLift_of_mul_pow_eq U (φ := fun r' => closureEval B.adm B.gauss h ⟨_, awayLift_endPoint_mem B r'⟩) (fun r' p n e => by
        have e1 : (⟨_, awayLift_endPoint_mem B r'⟩ : B.closureSubring) * evalAtBase B U ^ n = evalAtBase B p := Subtype.ext (by
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, coe_evalAtBase]
          exact awayLift_mul_pow_eq_evalAt U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero e)
        have e2 := congrArg (closureEval B.adm B.gauss h) e1
        rw [map_mul, map_pow, closureEval_evalAtBase, closureEval_evalAtBase] at e2
        exact e2) r'
    rw [← key r]; congr 1; exact Subtype.ext hy
  exact (hval _ (closureEval_awayLift B.adm B.gauss (isAdmissible_endPoint B) r)).symm

theorem pointOf_withEndPoint_pointOf (B : LetterSetup.GaussBase k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (hback : (withEndPoint B W sg frac).pointOf (isAdmissible_endPoint B) = B.P₀) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.pointOf h) c) : (withEndPoint B W sg frac).pointOf h' = Q := by
  refine AlgHom.ext fun z => ?_
  have e1 := (withEndPoint B W sg frac).pointOf_eq_closureEval_of_mem h' z (endPoint_mem_closureSubring (withEndPoint B W sg frac) z)
  have e2 := (withEndPoint B W sg frac).pointOf_eq_closureEval_of_mem (isAdmissible_endPoint B) z (endPoint_mem_closureSubring (withEndPoint B W sg frac) z)
  rw [hback] at e2
  rw [e1]
  change closureEval B.adm B.gauss h' ⟨W z, _⟩ = Q z
  rw [closureEval_pointOf_eq B h h']
  have e3 : (⟨_, closureEval_endPoint_mem B ⟨W z, endPoint_mem_closureSubring (withEndPoint B W sg frac) z⟩⟩ : B.closureSubring) = ⟨B.P₀ z, apply_mem_rangeClosure B.adm z⟩ :=
    Subtype.ext e2.symm
  rw [e3, closureEval_algHom_apply]

theorem pointOf_endPoint_eq_basePoint_of_isometry (B : LetterSetup.GaussBase k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (hc : ∀ i, γ (B.c₀ i) = B.c₀ i)
    (hP : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.P₀ = B.W₀) (hW : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W = B.P₀) :
    (withEndPoint B W sg frac).pointOf (isAdmissible_endPoint B) = B.P₀ ∧ B.pointOf (isAdmissible_endPoint (withEndPoint B W sg frac)) = B.P₀ := by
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
  · have h1 := (withEndPoint B W sg frac).comp_pointOf (withEndPoint B W sg frac).adm γ hγ
    rw [LetterSetup.GaussBase.pointOf_isAdmissible_eq_endPoint] at h1
    change (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W = _ at h1
    rw [hW] at h1
    have h2 : (withEndPoint B W sg frac).pointOf (isAdmissible_endPoint B) =
        (withEndPoint B W sg frac).pointOf (isAdmissible_comp_algEquiv γ hγ (withEndPoint B W sg frac).adm) :=
      pointOf_congr (withEndPoint B W sg frac) hP.symm (funext hc).symm _ _
    exact h2.trans h1.symm
  · have h1 := B.comp_pointOf B.adm γ.symm hγi
    rw [LetterSetup.GaussBase.pointOf_isAdmissible_eq_endPoint, hPi] at h1
    have h2 : B.pointOf (isAdmissible_endPoint (withEndPoint B W sg frac)) = B.pointOf (isAdmissible_comp_algEquiv γ.symm hγi B.adm) :=
      pointOf_congr B hWi.symm (funext hci).symm _ _
    exact h2.trans h1.symm

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
