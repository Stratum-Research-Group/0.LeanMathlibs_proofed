import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ParametrizationDeterminant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CharacterRelationsClosure
open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

variable (L) in
def IsGenericOver {ι : Type*} [Fintype ι] (S : Set κ) (y : ι → κ) : Prop :=
  (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y) =
    (AlgebraicIndependent.matroid L κ).eRk S + Fintype.card ι

lemma isGenericOver_iff_isAlgebraicallyGenericOver {N : ℕ} {B : Set κ} {α : Fin N → κ} : IsGenericOver L B α ↔ IsAlgebraicallyGenericOver L B α := by
  simp [IsGenericOver, IsAlgebraicallyGenericOver]

lemma eq_add_and_eq_add_of_le_add {x y w : ℕ∞} {a b : ℕ} (hx : x ≠ ⊤) (h1 : y ≤ x + a) (h2 : w ≤ y + b)
    (h : w = x + (a + b)) : y = x + a ∧ w = y + b := by
  lift x to ℕ using hx
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
  lift y to ℕ using hy
  have hw : w ≠ ⊤ := by rw [h]; simp
  lift w to ℕ using hw
  norm_cast at *
  omega

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {S T : Set κ}

lemma isGenericOver_and_of_range_eq_union (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {w : ι → κ}
    {y : ι₁ → κ} {z : ι₂ → κ}
    (hr : range w = range y ∪ range z)
    (hc : Fintype.card ι = Fintype.card ι₁ + Fintype.card ι₂) (h : IsGenericOver L S w) :
    IsGenericOver L S y ∧ IsGenericOver L (S ∪ range y) z := by
  have e1 : (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y) ≤
      (AlgebraicIndependent.matroid L κ).eRk S + Fintype.card ι₁ :=
    ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
      (by gcongr; exact eRk_range_le_card y)
  have e2 : (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y ∪ range z) ≤
      (AlgebraicIndependent.matroid L κ).eRk (S ∪ range y) + Fintype.card ι₂ :=
    ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
      (by gcongr; exact eRk_range_le_card z)
  rw [IsGenericOver, hr, ← union_assoc, hc, Nat.cast_add] at h
  obtain ⟨h1, h2⟩ := eq_add_and_eq_add_of_le_add fS.eRk_lt_top.ne e1 e2 h
  exact ⟨h1, h2⟩

lemma isGenericOver_of_range_eq_union {w : ι → κ} {y : ι₁ → κ} {z : ι₂ → κ} (hr : range w = range y ∪ range z)
    (hc : Fintype.card ι = Fintype.card ι₁ + Fintype.card ι₂) (h1 : IsGenericOver L S y)
    (h2 : IsGenericOver L (S ∪ range y) z) : IsGenericOver L S w := by
  rw [IsGenericOver, hr, ← union_assoc, h2, h1, hc, Nat.cast_add, add_assoc]

lemma isGenericOver_mono (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T) (hST : S ⊆ T) {z : ι → κ}
    (h : IsGenericOver L T z) : IsGenericOver L S z := by
  have hs := (AlgebraicIndependent.matroid L κ).eRk_submod (S ∪ range z) T
  have h3 : (AlgebraicIndependent.matroid L κ).eRk S ≤
      (AlgebraicIndependent.matroid L κ).eRk ((S ∪ range z) ∩ T) :=
    (AlgebraicIndependent.matroid L κ).eRk_mono (subset_inter subset_union_left hST)
  have h4 : (S ∪ range z) ∪ T = T ∪ range z := by
    ext x; simp only [mem_union]; have := @hST x; tauto
  rw [h4, h] at hs
  have e1 : (AlgebraicIndependent.matroid L κ).eRk (S ∪ range z) ≤
      (AlgebraicIndependent.matroid L κ).eRk S + Fintype.card ι :=
    ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans
      (by gcongr; exact eRk_range_le_card z)
  have h5 : (AlgebraicIndependent.matroid L κ).eRk ((S ∪ range z) ∩ T) ≤
      (AlgebraicIndependent.matroid L κ).eRk T :=
    (AlgebraicIndependent.matroid L κ).eRk_mono inter_subset_right
  have x1 := fS.eRk_lt_top.ne
  have x2 := fT.eRk_lt_top.ne
  unfold IsGenericOver
  generalize (AlgebraicIndependent.matroid L κ).eRk S = x at *
  generalize (AlgebraicIndependent.matroid L κ).eRk T = t at *
  generalize (AlgebraicIndependent.matroid L κ).eRk (S ∪ range z) = y at *
  generalize (AlgebraicIndependent.matroid L κ).eRk ((S ∪ range z) ∩ T) = m at *
  lift x to ℕ using x1
  lift t to ℕ using x2
  have hy : y ≠ ⊤ := ne_top_of_le_ne_top (by simp) e1
  have hm : m ≠ ⊤ := ne_top_of_le_ne_top (by simp) h5
  lift y to ℕ using hy
  lift m to ℕ using hm
  norm_cast at *
  omega

lemma IsGenericOver.algebraicIndependent (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {y : ι → κ}
    (h : IsGenericOver L S y) :
    AlgebraicIndependent (matroidClosureField L S) y := by
  classical
  rw [IsGenericOver, eRk_union_eq_eRk_add_eRk_matroidClosureField] at h
  have hK : (AlgebraicIndependent.matroid (matroidClosureField L S) κ).eRk (range y) = Fintype.card ι := by
    exact WithTop.add_left_cancel fS.eRk_lt_top.ne h
  have h2 : (range y).encard = ((Finset.univ.image y).card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; simp
  have h1 := (AlgebraicIndependent.matroid (matroidClosureField L S) κ).eRk_le_encard (range y)
  rw [hK, h2] at h1
  have h3 : (Finset.univ.image y).card = (Finset.univ : Finset ι).card :=
    le_antisymm Finset.card_image_le (by rw [Finset.card_univ]; exact_mod_cast h1)
  have hinj : Function.Injective y := by
    have := Finset.card_image_iff.1 h3
    rw [Finset.coe_univ] at this
    exact injOn_univ.1 this
  have hI : (AlgebraicIndependent.matroid (matroidClosureField L S) κ).Indep (range y) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range y), hK, h2, h3,
      Finset.card_univ]
  exact (algebraicIndependent_subtype_range hinj).1
    (AlgebraicIndependent.matroid_indep_iff.1 hI)

lemma isGenericOver_of_algebraicIndependent {y : ι → κ} (h : AlgebraicIndependent (matroidClosureField L S) y) : IsGenericOver L S y :=
  eRk_union_range_of_algebraicIndependent h

lemma IsGenericOver.comp (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {y : ι → κ}
    (h : IsGenericOver L S y) {f : ι₁ → ι}
    (hf : Function.Injective f) : IsGenericOver L S (y ∘ f) :=
  isGenericOver_of_algebraicIndependent ((h.algebraicIndependent fS).comp f hf)

lemma exists_isGenericOver (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) (ι : Type*) [Fintype ι] :
    ∃ y : ι → κ, IsGenericOver L S y := by
  obtain ⟨α, h⟩ := TwistedCombination.exists_isAlgebraicallyGenericOver hinf fS (Fintype.card ι)
  refine ⟨α ∘ Fintype.equivFin ι, ?_⟩
  rw [← isGenericOver_iff_isAlgebraicallyGenericOver, IsGenericOver, Fintype.card_fin] at h
  rw [IsGenericOver, EquivLike.range_comp, h]

lemma exists_mem_fixingSubgroup_apply_eq_of_isGenericOver (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {ι : Type}
    [Fintype ι] {x y : ι → κ}
    (hx : IsGenericOver L S x) (hy : IsGenericOver L S y) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) ((AlgebraicIndependent.matroid L κ).closure S),
      ∀ i, σ (x i) = y i := by
  obtain ⟨σ, hσ, h⟩ := exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent (hx.algebraicIndependent fS) (hy.algebraicIndependent fS)
  rw [coe_matroidClosureField] at hσ
  exact ⟨σ, hσ, h⟩

end

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
