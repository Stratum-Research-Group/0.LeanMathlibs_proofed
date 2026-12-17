import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericWordSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordProduct
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n)

def fiberSMulEquiv (g : 𝒜) (y₀ : Y) : S.Fiber y₀ ≃ S.Fiber (g • y₀) where
  toFun y := ⟨g • y.1, by rw [S.xi_smul, y.2, ← S.xi_smul]⟩
  invFun y := ⟨g⁻¹ • y.1, by rw [S.xi_smul, y.2, S.xi_smul, inv_smul_smul]⟩
  left_inv y := Subtype.ext (inv_smul_smul g y.1)
  right_inv y := Subtype.ext (smul_inv_smul g y.1)

theorem conj_fiberSMulEquiv_mem_finiteRankSupportSubgroup (g : 𝒜) (y₀ : Y) (γ : S.finiteRankSupportSubgroup y₀) :
    ((fiberSMulEquiv S g y₀).symm.trans γ.1).trans (fiberSMulEquiv S g y₀) ∈ S.finiteRankSupportSubgroup (g • y₀) := by
  obtain ⟨γ, hγ, T, fT, hT⟩ := γ
  refine ⟨fun g' hg' y y' e => ?_, S.res g '' T, ?_, fun d hd y => ?_⟩
  · have h1 := hγ (g⁻¹ * g' * g) (by simpa using S.Gp_normal.conj_mem g' hg' g⁻¹)
      ((fiberSMulEquiv S g y₀).symm y) ((fiberSMulEquiv S g y₀).symm y') (by
        change g⁻¹ • y'.1 = (g⁻¹ * g' * g) • g⁻¹ • y.1
        rw [e]; simp [mul_smul])
    change g • (γ ((fiberSMulEquiv S g y₀).symm y')).1 = g' • g • (γ ((fiberSMulEquiv S g y₀).symm y)).1
    rw [h1]; simp [mul_smul]
  · rw [← Matroid.eRk_lt_top_iff] at fT ⊢
    exact (AlgebraicMatroid.eRk_image_of_injective (S.res g).toAlgHom (S.res g).injective T).trans_lt fT
  · let d' : S.Stabilizer y₀ := MoveSystem.Stabilizer.mk S (g⁻¹ * d.val * g) (by
      rw [mul_smul, mul_smul, MoveSystem.Stabilizer.smul_eq_self d, inv_smul_smul])
    have hd' : ∀ c ∈ T, d' • c = c := fun c hc => by
      rw [MoveSystem.Stabilizer.smul_def, MoveSystem.Stabilizer.val_mk, map_mul, map_mul, AlgEquiv.mul_apply,
        AlgEquiv.mul_apply, ← MoveSystem.Stabilizer.smul_def, hd _ ⟨c, hc, rfl⟩, map_inv, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    have h2 := hT d' hd' ((fiberSMulEquiv S g y₀).symm y)
    have h3 : (fiberSMulEquiv S g y₀).symm (d • y) = d' • (fiberSMulEquiv S g y₀).symm y :=
      Subtype.ext (by
        change g⁻¹ • d.val • y.1 = (g⁻¹ * d.val * g) • g⁻¹ • y.1
        simp [mul_smul])
    apply Subtype.ext
    change g • (γ ((fiberSMulEquiv S g y₀).symm (d • y))).1 = d.val • g • (γ ((fiberSMulEquiv S g y₀).symm y)).1
    rw [h3, h2]
    change g • (g⁻¹ * d.val * g) • _ = _
    simp [mul_smul]

def conjFiberGroup (g : 𝒜) (y₀ : Y) : S.finiteRankSupportSubgroup y₀ →* S.finiteRankSupportSubgroup (g • y₀) where
  toFun γ := ⟨((fiberSMulEquiv S g y₀).symm.trans γ.1).trans (fiberSMulEquiv S g y₀), conj_fiberSMulEquiv_mem_finiteRankSupportSubgroup S g y₀ γ⟩
  map_one' := Subtype.ext (Equiv.ext fun y => by simp)
  map_mul' γ δ := Subtype.ext (Equiv.ext fun y => by simp [Equiv.Perm.mul_apply])

theorem conjFiberGroup_apply_basePoint (g : 𝒜) (y₀ : Y) (γ : S.finiteRankSupportSubgroup y₀) :
    ((conjFiberGroup S g y₀ γ).1 (S.basePoint (g • y₀))).1 = g • (γ.1 (S.basePoint y₀)).1 := by
  change g • (γ.1 ((fiberSMulEquiv S g y₀).symm (S.basePoint (g • y₀)))).1 = _
  congr 3
  exact Subtype.ext (inv_smul_smul g y₀)

theorem conjFiberGroup_injective (g : 𝒜) (y₀ : Y) : Function.Injective (conjFiberGroup S g y₀) := by
  intro γ δ e
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  have := congrArg (fun x : S.finiteRankSupportSubgroup (g • y₀) => (x.1 (S.basePoint (g • y₀))).1) e
  simp only [conjFiberGroup_apply_basePoint] at this
  exact MulAction.injective g this

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem ofFiberGroupWithGaloisAction_smul_apply_basePoint {w : Y} {L' : IntermediateField k κ} {hL : S.L (S.xi w) ≤ L'} (σ : κ ≃ₐ[L'] κ)
    (γ : FiberGroupWithGaloisAction S w L' hL) : ((ofFiberGroupWithGaloisAction (σ • γ)).1 (S.basePoint w)).1 =
      (liftToStabilizer hL σ).val • ((ofFiberGroupWithGaloisAction γ).1 (S.basePoint w)).1 := by
  rw [ofFiberGroupWithGaloisAction_smul σ γ (liftToStabilizer hL σ) (liftToStabilizer_smul hL σ), MoveSystem.finiteRankSupportSubgroup.smul_apply_basePoint]
  rfl

theorem smul_toFiberGroupWithGaloisAction (E : IsEquivariantExtension S R sh u h) {w : Y} {L' : IntermediateField k κ}
    (hL : S.L (S.xi w) ≤ L') (σ : κ ≃ₐ[L'] κ) (α : Fin (M * N) → κ) (s : κ)
    (hu : MvPolynomial.aeval α (u w) ≠ 0) :
    σ • toFiberGroupWithGaloisAction hL (h w α s) = toFiberGroupWithGaloisAction hL (h w (fun i => σ (α i)) (σ s)) := by
  apply ofFiberGroupWithGaloisAction_injective
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  rw [ofFiberGroupWithGaloisAction_smul_apply_basePoint]
  simp only [ofFiberGroupWithGaloisAction_toFiberGroupWithGaloisAction]
  have h1 := wordAtBasePoint_smul E (liftToStabilizer hL σ).val α s hu
  rw [MoveSystem.Stabilizer.smul_eq_self] at h1
  simp only [← MoveSystem.Stabilizer.smul_def, liftToStabilizer_smul] at h1
  exact h1.symm

theorem smul_toFiberGroupWithGaloisAction_wordEval (E : IsEquivariantExtension S R sh u h) {w : Y} {L' : IntermediateField k κ}
    (hL : S.L (S.xi w) ≤ L') (σ : κ ≃ₐ[L'] κ) {e : ℕ} (αc : Fin e → Fin (M * N) → κ)
    (hc : ∀ j i (g : 𝒜), S.res g (αc j i) = αc j i)
    (hu : ∀ j w, MvPolynomial.aeval (αc j) (u w) ≠ 0) (s : Fin e → κ) :
    σ • toFiberGroupWithGaloisAction hL (wordEval (h w) (fun _ => 1) αc s) =
      toFiberGroupWithGaloisAction hL (wordEval (h w) (fun _ => 1) αc fun i => σ (s i)) := by
  apply ofFiberGroupWithGaloisAction_injective
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  rw [ofFiberGroupWithGaloisAction_smul_apply_basePoint]
  simp only [ofFiberGroupWithGaloisAction_toFiberGroupWithGaloisAction]
  rw [wordEval_apply_eq_wordProduct E e αc s (fun j => hu j w), wordEval_apply_eq_wordProduct E e αc _ (fun j => hu j w)]
  have h1 := wordProduct_smul E (liftToStabilizer hL σ).val e αc s w (fun j i => hc j i _) hu
  rw [MoveSystem.Stabilizer.smul_eq_self] at h1
  simp only [← MoveSystem.Stabilizer.smul_def, liftToStabilizer_smul] at h1
  exact h1.symm

variable (hxi : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s, S.xi (S.evalShape R sh α s y) = S.xi y)
include hxi

theorem wordAtBasePoint_wordAtBasePoint_eq_evalShape (E : IsEquivariantExtension S R sh u h) {w : Y} {α : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi w)) α) (s t : κ) :
    wordAtBasePoint h α s (wordAtBasePoint h α t w) = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s
      (S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) t w) := by
  have h1 := hxi w _ ((isGenericBlock_curry_iff_algebraicIndependent _ α).2 hα) t
  rw [wordAtBasePoint_eq_evalShape E hα t, wordAtBasePoint_eq_evalShape E (by rw [h1]; exact hα) s]

theorem apply_add_eq_mul (E : IsEquivariantExtension S R sh u h)
    (hadd : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ s t,
      S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
    {w : Y} {α : Fin (M * N) → κ} (hα : AlgebraicIndependent (S.L (S.xi w)) α) (s t : κ) :
    h w α (s + t) = h w α s * h w α t := by
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  simp only [apply_fiber_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne w))]
  change wordAtBasePoint h α (s + t) w = wordAtBasePoint h α s (wordAtBasePoint h α t w)
  rw [wordAtBasePoint_wordAtBasePoint_eq_evalShape hxi E hα, wordAtBasePoint_eq_evalShape E hα, hadd w _ ((isGenericBlock_curry_iff_algebraicIndependent _ α).2 hα)]

theorem commute_apply_of_algebraicIndependent (E : IsEquivariantExtension S R sh u h)
    (hcomm : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∀ β s t, IsGenericBlock k (S.L (S.xi y)) β →
      S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y))
    {w : Y} {α β : Fin (M * N) → κ} (hα : AlgebraicIndependent (S.L (S.xi w)) α)
    (hβ : AlgebraicIndependent (S.L (S.xi w)) β) (s t : κ) :
    Commute (h w α s) (h w β t) := by
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [apply_fiber_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne w)), apply_fiber_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hβ (E.ne w))]
  change wordAtBasePoint h α s (wordAtBasePoint h β t w) = wordAtBasePoint h β t (wordAtBasePoint h α s w)
  have h1 := hxi w _ ((isGenericBlock_curry_iff_algebraicIndependent _ β).2 hβ) t
  have h2 := hxi w _ ((isGenericBlock_curry_iff_algebraicIndependent _ α).2 hα) s
  rw [wordAtBasePoint_eq_evalShape E hβ, wordAtBasePoint_eq_evalShape E (by rw [h1]; exact hα), wordAtBasePoint_eq_evalShape E hα, wordAtBasePoint_eq_evalShape E (by rw [h2]; exact hβ),
    hcomm w _ ((isGenericBlock_curry_iff_algebraicIndependent _ α).2 hα) _ s t ((isGenericBlock_curry_iff_algebraicIndependent _ β).2 hβ)]

omit hxi in
theorem exists_apply_ne_one (E : IsEquivariantExtension S R sh u h)
    (hne : ∀ y α, IsGenericBlock k (S.L (S.xi y)) α → ∃ s, S.evalShape R sh α s y ≠ y)
    {w : Y} {α : Fin (M * N) → κ} (hα : AlgebraicIndependent (S.L (S.xi w)) α) :
    ∃ s, h w α s ≠ 1 := by
  obtain ⟨s, hs⟩ := hne w _ ((isGenericBlock_curry_iff_algebraicIndependent _ α).2 hα)
  refine ⟨s, fun e => hs ?_⟩
  have h1 := congrArg (fun γ : S.finiteRankSupportSubgroup w => (γ.1 (S.basePoint w)).1) e
  change wordAtBasePoint h α s w = w at h1
  rwa [wordAtBasePoint_eq_evalShape E hα] at h1

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
