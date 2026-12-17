import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericWordEvaluation
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

variable (L) in
def IsJointlyGeneric {ι : Type*} [Fintype ι] (S : Set κ) (β : ι → Fin N → κ) : Prop :=
  IsGenericOver L S (fun x : ι × Fin N => β x.1 x.2)

section
variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {S : Set κ}

lemma IsJointlyGeneric.aeval_ne_zero (H : IsEquivariantAdditiveFamily h u) (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    {β : ι → Fin N → κ} (hβ : IsJointlyGeneric L S β) (j : ι) :
    MvPolynomial.aeval (β j) u ≠ 0 := aeval_ne_zero_of_isAlgebraicallyGenericOver H (isAlgebraicallyGenericOver_empty_of_isGenericOver fS hβ j)

lemma IsJointlyGeneric.isAlgebraicallyGenericOver (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {β : ι → Fin N → κ}
    (hβ : IsJointlyGeneric L S β) (j : ι) :
    IsAlgebraicallyGenericOver L ∅ (β j) := isAlgebraicallyGenericOver_empty_of_isGenericOver fS hβ j

lemma IsJointlyGeneric.comp (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {β : ι → Fin N → κ}
    (hβ : IsJointlyGeneric L S β) {f : ι' → ι}
    (hf : Function.Injective f) : IsJointlyGeneric L S (fun j => β (f j)) :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AdditivePolynomialFamily.IsGenericOver.comp fS hβ (f := Prod.map f id) (hf.prodMap Function.injective_id)

lemma range_uncurry_cons {m : ℕ} (a : Fin N → κ) (b : Fin m → Fin N → κ) :
    range (fun x : Fin (m + 1) × Fin N => (Fin.cons a b : Fin (m + 1) → Fin N → κ) x.1 x.2) =
      range a ∪ range (fun x : Fin m × Fin N => b x.1 x.2) := by
  ext y
  constructor
  · rintro ⟨⟨j, i⟩, rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl ⟨i, by simp⟩
    | succ j => exact Or.inr ⟨(j, i), by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨⟨j, i⟩, rfl⟩)
    · exact ⟨(0, i), by simp⟩
    · exact ⟨(j.succ, i), by simp⟩

lemma card_fin_succ_prod (m : ℕ) : Fintype.card (Fin (m + 1) × Fin N) =
    Fintype.card (Fin N) + Fintype.card (Fin m × Fin N) := by
  simp [Fintype.card_prod]; ring

lemma isJointlyGeneric_cons {m : ℕ} {a : Fin N → κ} {b : Fin m → Fin N → κ} (ha : IsGenericOver L S a)
    (hb : IsJointlyGeneric L (S ∪ range a) b) : IsJointlyGeneric L S (Fin.cons a b : Fin (m + 1) → Fin N → κ) :=
  isGenericOver_of_range_eq_union (range_uncurry_cons a b) (card_fin_succ_prod m) ha hb

lemma isGenericOver_and_isJointlyGeneric_of_cons (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {m : ℕ}
    {a : Fin N → κ} {b : Fin m → Fin N → κ}
    (h : IsJointlyGeneric L S (Fin.cons a b : Fin (m + 1) → Fin N → κ)) : IsGenericOver L S a ∧ IsJointlyGeneric L (S ∪ range a) b :=
  isGenericOver_and_of_range_eq_union fS (range_uncurry_cons a b) (card_fin_succ_prod m) h

lemma isRkFinite_range_uncurry {m : ℕ} (β : Fin m → Fin N → κ) :
    (AlgebraicIndependent.matroid L κ).IsRkFinite (range fun x : Fin m × Fin N => β x.1 x.2) :=
  isRkFinite_range_of_finite _

end

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u)
include hinf H

lemma isAdditive_thetaProduct_of_aeval_ne_zero {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) :
    IsAdditive (thetaProduct h β) := by
  have h1 : ∀ j, IsAdditive (h (β j)) := fun j => isAdditive_of_aeval_ne_zero hinf H (hU j)
  have h2 : ∀ i j s t, Commute (h (β i) s) (h (β j) t) := fun i j s t =>
    commute_of_aeval_ne_zero hinf H (hU i) (hU j) s t
  exact isAdditive_thetaProduct_of_commute h1 h2

omit hinf H in
noncomputable def thetaProductHom {m : ℕ} (β : Fin m → Fin N → κ) (hadd : IsAdditive (thetaProduct h β)) :
    Multiplicative (Fin m → κ) →* G :=
  MonoidHom.mk' (fun z => thetaProduct h β z.toAdd) fun a b => hadd a.toAdd b.toAdd

omit hinf in
lemma smul_thetaProduct_of_mem_fixingSubgroup {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0)
    {σ : κ ≃ₐ[L] κ}
    (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (range fun x : Fin m × Fin N => β x.1 x.2))
    (z : Fin m → κ) :
    σ • thetaProduct h β z = thetaProduct h β (fun j => σ (z j)) := by
  rw [smul_thetaProduct σ (fun j s => H.eqv σ (β j) s (hU j))]
  congr 1
  funext j i
  exact mem_fixingSubgroup_iff.1 hσ _ ⟨(j, i), rfl⟩

lemma isConnectedSubgroup_range_thetaProductHom {m : ℕ} {β : Fin m → Fin N → κ} (hU : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (thetaProductHom β (isAdditive_thetaProduct_of_aeval_ne_zero hinf H hU)).range := by
  refine isConnectedSubgroup_range hinf (isRkFinite_range_uncurry β) _ fun σ hσ x => ?_
  exact (smul_thetaProduct_of_mem_fixingSubgroup H hU hσ x.toAdd).symm

omit hinf H in
lemma thetaProduct_mem {m : ℕ} {β : Fin m → Fin N → κ} {K : Subgroup G} (hK : ∀ j s, h (β j) s ∈ K)
    (z : Fin m → κ) : thetaProduct h β z ∈ K := by
  unfold thetaProduct wordEval
  refine K.list_prod_mem fun x hx => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  simpa using hK j (z j)

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
