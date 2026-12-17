import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConjugationByMove
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isGeneric_iff_eRk {B : Set κ} (hB : (algebraicMatroid k κ).IsRkFinite B) {P : ℕ} {a : Fin P → κ} :
    IsGeneric k B a ↔ (algebraicMatroid k κ).eRk (B ∪ range a) = (algebraicMatroid k κ).eRk B + P := by
  have fU : (algebraicMatroid k κ).IsRkFinite (range a ∪ B) :=
    ((algebraicMatroid k κ).isRkFinite_of_finite (finite_range a)).union hB
  have hm : natRank (algebraicMatroid k κ) B ≤ natRank (algebraicMatroid k κ) (range a ∪ B) := natRank_mono fU subset_union_right
  rw [isGeneric_iff_relativeRank_eq_card hB, Fintype.card_fin, relativeRank, union_comm B, ← cast_natRank fU, ← cast_natRank hB]
  constructor
  · intro h1; norm_cast; omega
  · intro h1; norm_cast at h1; omega

theorem isGenericBlock_curry_iff_eRk {M N : ℕ} {B : Set κ} (hB : (algebraicMatroid k κ).IsRkFinite B)
    {α : Fin (M * N) → κ} :
    IsGenericBlock k B (fun i j => α (finProdFinEquiv (i, j))) ↔
      (algebraicMatroid k κ).eRk (B ∪ range α) = (algebraicMatroid k κ).eRk B + ↑(M * N) := by
  rw [isGenericBlock_iff_isGeneric_uncurry, ← isGeneric_iff_eRk hB]
  exact algebraicIndependent_equiv finProdFinEquiv

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n}
  {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}
include hb

theorem conjByMove_apply_eq (E : IsEquivariantExtension S R sh u h) {α α' : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α)
    (hrel : ∀ t w, S.xi w = S.xi y → wordAtBasePoint h α t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α' t w))
    (t : κ) : conjByMove S i hb (h (S.mv (i, true) b y) α t) = h y α' t := by
  apply MoveSystem.finiteRankSupportSubgroup.ext_basePoint S
  apply Subtype.ext
  have h1 := conjByMove_apply S i hb (h (S.mv (i, true) b y) α t) (S.basePoint y)
  rw [apply_fiber_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne _))] at h1
  change wordAtBasePoint h α t (S.mv (i, true) b y) = _ at h1
  rw [hrel t y rfl] at h1
  exact (S.eq_of_move_eq (i, true) (hb.of_grade_eq ((conjByMove S i hb _).1 (S.basePoint y)).2)
    (hb.of_grade_eq ((h y α' t).1 (S.basePoint y)).2) h1.symm)

theorem wordAtBasePoint_move_residueAction (E : IsEquivariantExtension S R sh u h) {α α₂ : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi y)) α)
    (hα₂ : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α₂)
    (hrel : ∀ t w, S.xi w = S.xi y → wordAtBasePoint h α₂ t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α t w))
    (g : 𝒜) (hgy : g • y = y) (hgb : ∀ j, S.res g (b j) = b j)
    (hgα : ∀ j, S.res g (α j) = α j) (t : κ) (w : Y) (hw : S.xi w = S.xi y) :
    wordAtBasePoint h (fun j => S.res g (α₂ j)) t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α t w) := by
  have hgy' : g⁻¹ • y = y := by rw [inv_smul_eq_iff, hgy]
  have hw' : S.xi (g⁻¹ • w) = S.xi y := by rw [S.xi_smul, hw, ← S.xi_smul, hgy']
  have hgb' : ∀ j, S.res g⁻¹ (b j) = b j := fun j => by
    conv_lhs => rw [← hgb j]
    exact S.residueAction_inv_residueAction _ _
  have e1 : S.mv (i, true) b w = g • S.mv (i, true) b (g⁻¹ • w) := by
    rw [S.smul_move_of_residueAction_eq _ (hb.of_grade_eq hw') hgb, smul_inv_smul]
  have e2 : t = S.res g (S.res g⁻¹ t) := (S.residueAction_residueAction_inv g t).symm
  have hu2 : MvPolynomial.aeval α₂ (u (S.mv (i, true) b (g⁻¹ • w))) ≠ 0 := by
    refine aeval_ne_zero_of_algebraicIndependent ?_ (E.ne _)
    rw [S.grade_move_congr (i, true) hb hw']
    exact hα₂
  have hu1 : MvPolynomial.aeval α (u (g⁻¹ • w)) ≠ 0 := by
    refine aeval_ne_zero_of_algebraicIndependent ?_ (E.ne _)
    rw [hw']
    exact hα
  have hv : S.xi (wordAtBasePoint h α (S.res g⁻¹ t) (g⁻¹ • w)) = S.xi y := by
    exact ((h (g⁻¹ • w) α (S.res g⁻¹ t)).1 (S.basePoint (g⁻¹ • w))).2.trans hw'
  rw [e1, e2, wordAtBasePoint_smul E g α₂ _ hu2, hrel _ _ hw', S.smul_move_of_residueAction_eq _ (hb.of_grade_eq hv) hgb,
    ← wordAtBasePoint_smul E g α _ hu1, smul_inv_smul]
  simp only [hgα]

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
