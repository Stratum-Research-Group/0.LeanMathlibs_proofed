import Desingularization.SemistableReduction.EquivariantFamilies.ConjugationByLegalMove
open Set

namespace Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isGenericOver_iff_eRk {B : Set κ} (hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B) {P : ℕ} {a : Fin P → κ} :
    Desingularization.AbsorbingWords.IsGenericOver k B a ↔ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range a) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + P := by
  have fU : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (range a ∪ B) :=
    ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).isRkFinite_of_finite (finite_range a)).union hB
  have hm : Desingularization.AbsorbingWords.rkNat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) B ≤ Desingularization.AbsorbingWords.rkNat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ) (range a ∪ B) := Desingularization.AbsorbingWords.rkNat_mono fU subset_union_right
  rw [Desingularization.AbsorbingWords.isGenericOver_iff_relRkNat_eq_card hB, Fintype.card_fin, Desingularization.AbsorbingWords.relRkNat, union_comm B, ← Desingularization.AbsorbingWords.cast_rkNat fU, ← Desingularization.AbsorbingWords.cast_rkNat hB]
  constructor
  · intro h1; norm_cast; omega
  · intro h1; norm_cast at h1; omega

theorem isGenericFamilyOver_curry_iff_eRk {M N : ℕ} {B : Set κ} (hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite B)
    {α : Fin (M * N) → κ} :
    Desingularization.AbsorbingWords.IsGenericFamilyOver k B (fun i j => α (finProdFinEquiv (i, j))) ↔
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk (B ∪ range α) = (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).eRk B + ↑(M * N) := by
  rw [Desingularization.AbsorbingWords.isGenericFamilyOver_iff_isGenericOver_uncurry, ← isGenericOver_iff_eRk hB]
  exact algebraicIndependent_equiv finProdFinEquiv

end

section
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i : I} {b : Fin N → κ} {y : Y} (hb : S.IsLegal y b)
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}
include hb

theorem conjByLegalMove_eq_of_wordAtBasePoint_move (E : ExtendsEquivariantly S R sh u h) {α α' : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.L (S.xi (S.mv (i, true) b y))) α)
    (hrel : ∀ t w, S.xi w = S.xi y → wordAtBasePoint h α t (S.mv (i, true) b w) = S.mv (i, true) b (wordAtBasePoint h α' t w))
    (t : κ) : conjByLegalMove S i hb (h (S.mv (i, true) b y) α t) = h y α' t := by
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  have h1 := conjByLegalMove_apply S i hb (h (S.mv (i, true) b y) α t) (S.fiberBasePoint y)
  rw [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hα (E.ne _))] at h1
  change wordAtBasePoint h α t (S.mv (i, true) b y) = _ at h1
  rw [hrel t y rfl] at h1
  exact (S.move_injective (i, true) (hb.of_index_eq ((conjByLegalMove S i hb _).1 (S.fiberBasePoint y)).2)
    (hb.of_index_eq ((h y α' t).1 (S.fiberBasePoint y)).2) h1.symm)

theorem wordAtBasePoint_move_of_toAut_fixes (E : ExtendsEquivariantly S R sh u h) {α α₂ : Fin (M * N) → κ}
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
    exact S.toAut_inv_toAut _ _
  have e1 : S.mv (i, true) b w = g • S.mv (i, true) b (g⁻¹ • w) := by
    rw [S.smul_move_of_toAut_eq _ (hb.of_index_eq hw') hgb, smul_inv_smul]
  have e2 : t = S.res g (S.res g⁻¹ t) := (S.toAut_toAut_inv g t).symm
  have hu2 : MvPolynomial.aeval α₂ (u (S.mv (i, true) b (g⁻¹ • w))) ≠ 0 := by
    refine aeval_ne_zero_of_algebraicIndependent ?_ (E.ne _)
    rw [S.index_move_congr (i, true) hb hw']
    exact hα₂
  have hu1 : MvPolynomial.aeval α (u (g⁻¹ • w)) ≠ 0 := by
    refine aeval_ne_zero_of_algebraicIndependent ?_ (E.ne _)
    rw [hw']
    exact hα
  have hv : S.xi (wordAtBasePoint h α (S.res g⁻¹ t) (g⁻¹ • w)) = S.xi y := by
    exact ((h (g⁻¹ • w) α (S.res g⁻¹ t)).1 (S.fiberBasePoint (g⁻¹ • w))).2.trans hw'
  rw [e1, e2, wordAtBasePoint_toAut_smul E g α₂ _ hu2, hrel _ _ hw', S.smul_move_of_toAut_eq _ (hb.of_index_eq hv) hgb,
    ← wordAtBasePoint_toAut_smul E g α _ hu1, smul_inv_smul]
  simp only [hgα]

end

end Desingularization.SemistableReduction.EquivariantActions.FiberGroupConjugation
