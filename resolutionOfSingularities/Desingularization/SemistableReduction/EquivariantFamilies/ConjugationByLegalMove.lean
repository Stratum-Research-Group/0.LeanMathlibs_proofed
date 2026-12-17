import Desingularization.SemistableReduction.EquivariantFamilies.FiberGroupTransport
open Set

namespace Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n)
  (i : I) {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)

theorem conj_moveFiberEquiv_mem_finiteRankSupportSubgroup (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    ((S.moveFiberEquiv (i, true) hb).trans γ.1).trans (S.moveFiberEquiv (i, true) hb).symm ∈ S.finiteRankSupportSubgroup y := by
  obtain ⟨γ, hγ, T, fT, hT⟩ := γ
  have hlz : ∀ z : S.Fiber y, S.IsLegal z.1 b := fun z => hb.of_index_eq z.2
  have hlv : ∀ v : S.Fiber (S.mv (i, true) b y), S.IsLegal v.1 b := fun v => (hb.move (i, true)).of_index_eq v.2
  refine ⟨fun g hg z z' e => ?_, T ∪ range b, fT.union ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).isRkFinite_of_finite
    (finite_range b)), fun d hd z => ?_⟩
  · have h1 := hγ g hg (S.moveFiberEquiv (i, true) hb z) (S.moveFiberEquiv (i, true) hb z') (by
      change S.mv (i, true) b z'.1 = g • S.mv (i, true) b z.1
      rw [e, S.smul_move_of_mem_fiberGroup hg _ (hlz z)])
    change S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z')).1 =
      g • S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z)).1
    rw [h1, S.smul_move_of_mem_fiberGroup hg _ (hlv _)]
  · have hdb : ∀ j, S.res d.val (b j) = b j := fun j => hd _ (Or.inr ⟨j, rfl⟩)
    let d' : S.Stabilizer (S.mv (i, true) b y) := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S d.val (by
      rw [S.smul_move_of_toAut_eq _ hb hdb, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq d])
    have h1 : S.moveFiberEquiv (i, true) hb (d • z) = d' • S.moveFiberEquiv (i, true) hb z :=
      Subtype.ext (S.smul_move_of_toAut_eq _ (hlz z) hdb).symm
    have h2 := hT d' (fun c hc => hd c (Or.inl hc)) (S.moveFiberEquiv (i, true) hb z)
    apply Subtype.ext
    change S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb (d • z))).1 =
      d.val • S.mv (i, !true) b (γ (S.moveFiberEquiv (i, true) hb z)).1
    rw [h1, h2, S.smul_move_of_toAut_eq _ (hlv _) hdb]
    rfl

def conjByLegalMove : S.finiteRankSupportSubgroup (S.mv (i, true) b y) →* S.finiteRankSupportSubgroup y where
  toFun γ := ⟨((S.moveFiberEquiv (i, true) hb).trans γ.1).trans (S.moveFiberEquiv (i, true) hb).symm,
    conj_moveFiberEquiv_mem_finiteRankSupportSubgroup S i hb γ⟩
  map_one' := Subtype.ext (Equiv.ext fun z => by simp)
  map_mul' γ δ := Subtype.ext (Equiv.ext fun z => by simp [Equiv.Perm.mul_apply])

theorem conjByLegalMove_apply (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) (z : S.Fiber y) :
    (γ.1 (S.moveFiberEquiv (i, true) hb z)).1 = S.mv (i, true) b ((conjByLegalMove S i hb γ).1 z).1 := by
  change _ = ((S.moveFiberEquiv (i, true) hb) ((S.moveFiberEquiv (i, true) hb).symm
    (γ.1 (S.moveFiberEquiv (i, true) hb z)))).1
  rw [Equiv.apply_symm_apply]

theorem conjByLegalMove_injective : Function.Injective (conjByLegalMove S i hb) := by
  intro γ δ e
  refine Subtype.ext (Equiv.ext fun v => ?_)
  obtain ⟨z, rfl⟩ := (S.moveFiberEquiv (i, true) hb).surjective v
  apply Subtype.ext
  rw [conjByLegalMove_apply, conjByLegalMove_apply, e]

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)

include hb in
theorem smul_toFiberGroupWithAut_conjByLegalMove {L₀ : IntermediateField k κ} (hy : S.L (S.xi y) ≤ L₀)
    (hy' : S.L (S.xi (S.mv (i, true) b y)) ≤ L₀) (hbL : ∀ j, b j ∈ L₀) (σ : κ ≃ₐ[L₀] κ)
    (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    σ • toFiberGroupWithAut hy (conjByLegalMove S i hb γ) = toFiberGroupWithAut hy (conjByLegalMove S i hb (ofFiberGroupWithAut (σ • toFiberGroupWithAut hy' γ))) := by
  set g := liftToStabilizer hy σ
  have hgb : ∀ j, S.res g.val (b j) = b j := fun j => by
    rw [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, liftStabilizer_smul]; exact σ.commutes ⟨b j, hbL j⟩
  have hgb' : ∀ j, S.res g.val⁻¹ (b j) = b j := fun j => by
    conv_lhs => rw [← hgb j]
    exact S.toAut_inv_toAut _ _
  let g' : S.Stabilizer (S.mv (i, true) b y) := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq S g.val (by
    rw [S.smul_move_of_toAut_eq _ hb hgb, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq g])
  have hg' : ∀ c, g' • c = σ c := fun c => by
    rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_ofSmulEq, ← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, liftStabilizer_smul]
  apply toFiniteRankSupportSubgroup_injective
  rw [toFiniteRankSupportSubgroup_smul σ _ g (liftStabilizer_smul hy σ), toFiniteRankSupportSubgroup_smul σ _ g' hg']
  simp only [toFiniteRankSupportSubgroup_ofFiniteRankSupportSubgroup]
  refine Subtype.ext (Equiv.ext fun z => Subtype.ext ?_)
  have e1 : S.moveFiberEquiv (i, true) hb (g⁻¹ • z) = g'⁻¹ • S.moveFiberEquiv (i, true) hb z := Subtype.ext (by
    change S.mv (i, true) b (g.val⁻¹ • z.1) = g.val⁻¹ • S.mv (i, true) b z.1
    exact (S.smul_move_of_toAut_eq _ (hb.of_index_eq z.2) hgb').symm)
  change g.val • S.mv (i, !true) b (γ.1 (S.moveFiberEquiv (i, true) hb (g⁻¹ • z))).1 =
    S.mv (i, !true) b (g'.val • (γ.1 (g'⁻¹ • S.moveFiberEquiv (i, true) hb z)).1)
  rw [e1, S.smul_move_of_toAut_eq _ ((hb.move (i, true)).of_index_eq (γ.1 (g'⁻¹ • S.moveFiberEquiv (i, true) hb z)).2) hgb]
  rfl

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

include hb in
theorem conjByLegalMove_eq_of_evalShape_move (E : ExtendsEquivariantly S R sh u h) {B : Set κ} (fB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B)
    (hFieldSubset : (S.L (S.xi y) : Set κ) ⊆ B) (hbB : range b ⊆ B) {α α' : Fin (M * N) → κ}
    (hα : Desingularization.AbsorbingWords.IsGenericFamilyOver k B fun i j => α (finProdFinEquiv (i, j)))
    (hα' : Desingularization.AbsorbingWords.IsGenericFamilyOver k B fun i j => α' (finProdFinEquiv (i, j)))
    (hrel : ∀ t y'', S.xi y'' = S.xi y →
      S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) t (S.mv (i, true) b y'') =
        S.mv (i, true) b (S.evalShape R sh (fun i j => α' (finProdFinEquiv (i, j))) t y'')) (t : κ) :
    conjByLegalMove S i hb (h (S.mv (i, true) b y) α t) = h y α' t := by
  have hαy' : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α :=
    (isGenericFamilyOver_curry_iff_algebraicIndependent _ α).1 (hα.of_subset_closure fB ((S.defField_move_subset_closure (i, true) hb).trans
      ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure_subset_closure (union_subset hFieldSubset hbB))))
  have hα'y : AlgebraicIndependent (S.L (S.xi y)) α' := (isGenericFamilyOver_curry_iff_algebraicIndependent _ α').1 (hα'.of_subset fB hFieldSubset)
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  have h1 := conjByLegalMove_apply S i hb (h (S.mv (i, true) b y) α t) (S.fiberBasePoint y)
  rw [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hαy' (E.ne _))] at h1
  change wordAtBasePoint h α t (S.mv (i, true) b y) = _ at h1
  rw [wordAtBasePoint_eq_evalShape E hαy', hrel t y rfl, ← wordAtBasePoint_eq_evalShape E hα'y] at h1
  exact (S.move_injective (i, true) (hb.of_index_eq ((conjByLegalMove S i hb _).1 (S.fiberBasePoint y)).2)
    (hb.of_index_eq ((h y α' t).1 (S.fiberBasePoint y)).2) h1.symm)

end

end Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
