import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCoverWordEvaluation
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n)
  (i : I) {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)

theorem moveFiberEquiv_conj_mem_finiteRankSupportSubgroup (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    ((S.moveFiberEquiv (i, true) hb).trans γ.1).trans (S.moveFiberEquiv (i, true) hb).symm ∈ S.finiteRankSupportSubgroup y := by
  obtain ⟨γ, hγ, T, fT, hT⟩ := γ
  have hlz : ∀ z : S.Fiber y, S.IsLegal z.1 b := fun z => hb.of_grade_eq z.2
  have hlv : ∀ v : S.Fiber (S.mv (i, true) b y), S.IsLegal v.1 b := fun v => (hb.move (i, true)).of_grade_eq v.2
  refine ⟨fun g hg z z' e => ?_, T ∪ range b, fT.union ((algebraicMatroid k κ).isRkFinite_of_finite
    (finite_range b)), fun d hd z => ?_⟩
  · have h1 := hγ g hg (S.moveFiberEquiv (i, true) hb z) (S.moveFiberEquiv (i, true) hb z') (by
      change S.mv (i, true) b z'.1 = g • S.mv (i, true) b z.1
      rw [e, S.smul_move_of_mem_fiberGroup hg _ (hlz z)])
    change S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z')).1 =
      g • S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z)).1
    rw [h1, S.smul_move_of_mem_fiberGroup hg _ (hlv _)]
  · have hdb : ∀ j, S.res d.val (b j) = b j := fun j => hd _ (Or.inr ⟨j, rfl⟩)
    let d' : S.Stabilizer (S.mv (i, true) b y) := MoveSystem.Stabilizer.mk S d.val (by
      rw [S.smul_move_of_residueAction_eq _ hb hdb, MoveSystem.Stabilizer.smul_eq_self d])
    have h1 : S.moveFiberEquiv (i, true) hb (d • z) = d' • S.moveFiberEquiv (i, true) hb z :=
      Subtype.ext (S.smul_move_of_residueAction_eq _ (hlz z) hdb).symm
    have h2 := hT d' (fun c hc => hd c (Or.inl hc)) (S.moveFiberEquiv (i, true) hb z)
    apply Subtype.ext
    change S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb (d • z))).1 =
      d.val • S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z)).1
    rw [h1, h2, S.smul_move_of_residueAction_eq _ (hlv _) hdb]
    rfl

def conjByMove : S.finiteRankSupportSubgroup (S.mv (i, true) b y) →* S.finiteRankSupportSubgroup y where
  toFun γ := ⟨((S.moveFiberEquiv (i, true) hb).trans γ.1).trans (S.moveFiberEquiv (i, true) hb).symm,
    moveFiberEquiv_conj_mem_finiteRankSupportSubgroup S i hb γ⟩
  map_one' := Subtype.ext (Equiv.ext fun z => by simp)
  map_mul' γ δ := Subtype.ext (Equiv.ext fun z => by simp [Equiv.Perm.mul_apply])

theorem conjByMove_apply (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) (z : S.Fiber y) :
    (γ.1 (S.moveFiberEquiv (i, true) hb z)).1 = S.mv (i, true) b ((conjByMove S i hb γ).1 z).1 := by
  change _ = ((S.moveFiberEquiv (i, true) hb) ((S.moveFiberEquiv (i, true) hb).symm
    (γ.1 (S.moveFiberEquiv (i, true) hb z)))).1
  rw [Equiv.apply_symm_apply]

theorem conjByMove_injective : Function.Injective (conjByMove S i hb) := by
  intro γ δ e
  refine Subtype.ext (Equiv.ext fun v => ?_)
  obtain ⟨z, rfl⟩ := (S.moveFiberEquiv (i, true) hb).surjective v
  apply Subtype.ext
  rw [conjByMove_apply, conjByMove_apply, e]

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
  {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)

include hb in
theorem conjByMove_smul {L₀ : IntermediateField k κ} (hy : S.L (S.xi y) ≤ L₀)
    (hy' : S.L (S.xi (S.mv (i, true) b y)) ≤ L₀) (hbL : ∀ j, b j ∈ L₀) (σ : κ ≃ₐ[L₀] κ)
    (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    σ • toFiberGroupWithGaloisAction hy (conjByMove S i hb γ) = toFiberGroupWithGaloisAction hy (conjByMove S i hb (ofFiberGroupWithGaloisAction (σ • toFiberGroupWithGaloisAction hy' γ))) := by
  set g := liftToStabilizer hy σ
  have hgb : ∀ j, S.res g.val (b j) = b j := fun j => by
    rw [← MoveSystem.Stabilizer.smul_def, liftToStabilizer_smul]; exact σ.commutes ⟨b j, hbL j⟩
  have hgb' : ∀ j, S.res g.val⁻¹ (b j) = b j := fun j => by
    conv_lhs => rw [← hgb j]
    exact S.residueAction_inv_residueAction _ _
  let g' : S.Stabilizer (S.mv (i, true) b y) := MoveSystem.Stabilizer.mk S g.val (by
    rw [S.smul_move_of_residueAction_eq _ hb hgb, MoveSystem.Stabilizer.smul_eq_self g])
  have hg' : ∀ c, g' • c = σ c := fun c => by
    rw [MoveSystem.Stabilizer.smul_def, MoveSystem.Stabilizer.val_mk, ← MoveSystem.Stabilizer.smul_def, liftToStabilizer_smul]
  apply ofFiberGroupWithGaloisAction_injective
  rw [ofFiberGroupWithGaloisAction_smul σ _ g (liftToStabilizer_smul hy σ), ofFiberGroupWithGaloisAction_smul σ _ g' hg']
  simp only [ofFiberGroupWithGaloisAction_toFiberGroupWithGaloisAction]
  refine Subtype.ext (Equiv.ext fun z => Subtype.ext ?_)
  have e1 : S.moveFiberEquiv (i, true) hb (g⁻¹ • z) = g'⁻¹ • S.moveFiberEquiv (i, true) hb z := Subtype.ext (by
    change S.mv (i, true) b (g.val⁻¹ • z.1) = g.val⁻¹ • S.mv (i, true) b z.1
    exact (S.smul_move_of_residueAction_eq _ (hb.of_grade_eq z.2) hgb').symm)
  change g.val • S.mv (i, !true) b (γ.1 (S.moveFiberEquiv (i, true) hb (g⁻¹ • z))).1 =
    S.mv (i, !true) b (g'.val • (γ.1 (g'⁻¹ • S.moveFiberEquiv (i, true) hb z)).1)
  rw [e1, S.smul_move_of_residueAction_eq _ ((hb.move (i, true)).of_grade_eq (γ.1 (g'⁻¹ • S.moveFiberEquiv (i, true) hb z)).2) hgb]
  rfl

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

include hb in
theorem conjByMove_eq_of_evalShape_move (E : IsEquivariantExtension S R sh u h) {B : Set κ} (fB : (algebraicMatroid k κ).IsRkFinite B)
    (hSubfieldSubset : (S.L (S.xi y) : Set κ) ⊆ B) (hbB : range b ⊆ B) {α α' : Fin (M * N) → κ}
    (hα : IsGenericBlock k B fun i j => α (finProdFinEquiv (i, j)))
    (hα' : IsGenericBlock k B fun i j => α' (finProdFinEquiv (i, j)))
    (hrel : ∀ t y'', S.xi y'' = S.xi y →
      S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) t (S.mv (i, true) b y'') =
        S.mv (i, true) b (S.evalShape R sh (fun i j => α' (finProdFinEquiv (i, j))) t y'')) (t : κ) :
    conjByMove S i hb (h (S.mv (i, true) b y) α t) = h y α' t := by
  have hαy' : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α :=
    (isGenericBlock_curry_iff_algebraicIndependent _ α).1 (hα.of_subset_closure fB ((S.residueField_move_subset_closure (i, true) hb).trans
      ((algebraicMatroid k κ).closure_subset_closure (union_subset hSubfieldSubset hbB))))
  have hα'y : AlgebraicIndependent (S.L (S.xi y)) α' := (isGenericBlock_curry_iff_algebraicIndependent _ α').1 (hα'.of_subset fB hSubfieldSubset)
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  have h1 := conjByMove_apply S i hb (h (S.mv (i, true) b y) α t) (S.basePoint y)
  rw [apply_fiber_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hαy' (E.ne _))] at h1
  change wordAtBasePoint h α t (S.mv (i, true) b y) = _ at h1
  rw [wordAtBasePoint_eq_evalShape E hαy', hrel t y rfl, ← wordAtBasePoint_eq_evalShape E hα'y] at h1
  exact (S.eq_of_move_eq (i, true) (hb.of_grade_eq ((conjByMove S i hb _).1 (S.basePoint y)).2)
    (hb.of_grade_eq ((h y α' t).1 (S.basePoint y)).2) h1.symm)

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
