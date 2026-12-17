import Desingularization.LogResolution.FFiniteResolution.PBasis.GroundFieldChangeReductions
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisRingEquiv
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def centerLocalizationSubring {κ : Subfield Ω} (D : Subalgebra κ Ω) : Subring Ω where
  carrier := Desingularization.LogResolution.LocalMonomialization.centerLocalization w D
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    exact ⟨g * g', D.mul_mem hg hg', h * h', D.mul_mem hh hh', by rw [map_mul, hw, hw', one_mul],
      by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, D.one_mem, 1, D.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    have h0 : h ≠ 0 := fun h0 => by simp [h0] at hw
    have h0' : h' ≠ 0 := fun h0 => by simp [h0] at hw'
    exact ⟨g * h' + h * g', D.add_mem (D.mul_mem hg hh') (D.mul_mem hh hg'), h * h', D.mul_mem hh hh',
      by rw [map_mul, hw, hw', one_mul], by rw [div_add_div _ _ h0 h0']⟩
  zero_mem' := ⟨0, D.zero_mem, 1, D.one_mem, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩
    exact ⟨-g, D.neg_mem hg, h, hh, hw, by rw [neg_div]⟩

def IsResiduePBasisOfSubring (p : ℕ) (A : Subring Ω) {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Ω) : Prop :=
  (∀ i, u i ∈ A ∧ w (u i) = 1) ∧
  (∀ g ∈ A, ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ A) ∧ w (g - ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p) < 1) ∧
  ∀ a : (ι → Fin p) → Ω, (∀ I, a I ∈ A) → w (∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p) < 1 → ∀ I, w (a I) < 1

end

variable (p : ℕ) [Fact p.Prime]

def ExistsCenterSubalgebraAdaptedPBasis : Prop :=
  HasUniquePDegreeOfFrobeniusFinite.{u} p → PDegreeAddTrdeg.{u} p →
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
    ∃ (D : Subalgebra κ Ω) (ρ₀ : ℝ≥0) (d₁ a b c d M : ℕ) (sI : Fin a → L) (W : Fin b → L) (x' : Fin c → L)
      (s' : Fin d → L) (t'' : Fin M → L),
      D.FG ∧ (∀ x ∈ D, x ∈ L ∧ w x ≤ 1) ∧ ρ₀ < 1 ∧ (∀ x ∈ centerLocalizationSubring w D, w x < 1 → w x ≤ ρ₀) ∧
      IsResiduePBasisOfSubring w p (centerLocalizationSubring w D) (fun i => ((Sum.elim sI s' i : L) : Ω)) ∧
      IsPBasis p (Sum.elim sI (Sum.elim W (Sum.elim x' (Sum.elim s' t'')))) ∧
      (∀ i, w ((Sum.elim sI (Sum.elim W (Sum.elim x' (Sum.elim s' t''))) i : L) : Ω) ≤ 1) ∧
      IsResiduePBasis p (Desingularization.restrict w L) (Sum.elim sI W) ∧ IsValueGroupModPBasis p (Desingularization.restrict w L) x' ∧
      (∀ P : MvPolynomial (Fin b) Ω, (∀ m, P.coeff m ∈ centerLocalizationSubring w D) → (∃ m, w (P.coeff m) = 1) →
        w (MvPolynomial.eval (fun i => (W i : Ω)) P) = 1) ∧
      (∀ g ∈ (L : Set Ω), w g ≤ 1 → ∃ P : MvPolynomial (Option (Fin b)) Ω, (∀ m, P.coeff m ∈ centerLocalizationSubring w D) ∧
        (∃ m, w (P.coeff m) = 1) ∧ w (MvPolynomial.eval (fun o => Option.elim o g (fun i => (W i : Ω))) P) < 1) ∧
      Algebra.trdeg κ L = ((d₁ + b + c + M : ℕ) : Cardinal) ∧ Desingularization.residueTrdeg κ (Desingularization.restrict w L) = d₁ + b

def ExistsTrivialSubfieldLiftOfCenterResidue : Prop :=
  PBasisLiftUniqueOfAdicComplete.{u} p →
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω) (D : Subalgebra κ Ω), D.FG → (∀ x ∈ D, x ∈ L ∧ w x ≤ 1) →
    ∀ ρ₀ : ℝ≥0, ρ₀ < 1 → (∀ x ∈ centerLocalizationSubring w D, w x < 1 → w x ≤ ρ₀) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → Ω) (hu : ∀ i, u i ∈ centerLocalizationSubring w D), IsResiduePBasisOfSubring w p (centerLocalizationSubring w D) u →
    ∃ (κ' : Subfield Ω) (ι₀ : centerLocalizationSubring w D →+* κ') (ρ : ℝ≥0), ρ < 1 ∧ Function.Surjective ι₀ ∧
      (∀ y, ι₀ y = 0 ↔ w (y : Ω) < 1) ∧ (∀ y, w (((ι₀ y : κ') : Ω) - y) ≤ ρ) ∧
      (∀ i, ((ι₀ ⟨u i, hu i⟩ : κ') : Ω) = u i) ∧ IsPBasis p (fun i => ι₀ ⟨u i, hu i⟩) ∧
      InValuationClosure w (κ' : Set Ω) (L : Set Ω) ∧ ∀ z : κ', z ≠ 0 → w (z : Ω) = 1

def MutuallyDenseSameRatRankAndPBases : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₁ κ₂ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω)
    (L₂ : IntermediateField κ₂ Ω), InValuationClosure w (L₁ : Set Ω) L₂ → InValuationClosure w (L₂ : Set Ω) L₁ →
    Desingularization.rationalRank (Desingularization.restrict w L₁) = Desingularization.rationalRank (Desingularization.restrict w L₂) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u₁ : ι → L₁) (u₂ : ι → L₂), (∀ i, (u₁ i : Ω) = u₂ i) →
      (IsResiduePBasis p (Desingularization.restrict w L₁) u₁ → IsResiduePBasis p (Desingularization.restrict w L₂) u₂) ∧
      (IsValueGroupModPBasis p (Desingularization.restrict w L₁) u₁ → IsValueGroupModPBasis p (Desingularization.restrict w L₂) u₂)

def ThickPBasisTransferToClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₁ κ₂ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω)
    (L₂ : IntermediateField κ₂ Ω), InValuationClosure w (L₂ : Set Ω) L₁ → IsThick p (Desingularization.restrict w L₁) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t₁ : ι → L₁) (t₂ : ι → L₂), (∀ i, (t₁ i : Ω) = t₂ i) →
      IsPBasis p t₁ → IsPIndependent p t₂ ∧ (IsPBasis p t₂ → IsThick p (Desingularization.restrict w L₂))

def IsPBasisOfPIndepCardEq : Prop :=
  PDegreeAddTrdeg.{u} p → HasUniquePDegreeOfFrobeniusFinite.{u} p →
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (κ' : Subfield Ω) {e m : ℕ} (t₀ : Fin m → Ω) (y : Ω),
    HasPDegree p κ' e → IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) y →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (T : ι → IntermediateField.adjoin κ' (insert y (Set.range t₀))),
      IsPIndependent p T → Fintype.card ι = e + m →
      IsPBasis p T ∧ Algebra.trdeg κ' (IntermediateField.adjoin κ' (insert y (Set.range t₀))) = m ∧
        Algebra.EssFiniteType κ' (IntermediateField.adjoin κ' (insert y (Set.range t₀)))

def ResTrdegEqOfResiduallyIndep : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (A : Subring Ω), (∀ x ∈ A, w x ≤ 1) →
    ∀ (κ' : Subfield Ω) (ι₀ : A →+* κ'), Function.Surjective ι₀ → (∀ y, w (((ι₀ y : κ') : Ω) - y) < 1) →
    (∀ z : κ', z ≠ 0 → w (z : Ω) = 1) →
    ∀ (S : Set Ω) (L' : IntermediateField κ' Ω), InValuationClosure w (L' : Set Ω) S →
    ∀ {b : ℕ} (W : Fin b → L'),
      (∀ P : MvPolynomial (Fin b) Ω, (∀ m, P.coeff m ∈ A) → (∃ m, w (P.coeff m) = 1) →
        w (MvPolynomial.eval (fun i => (W i : Ω)) P) = 1) →
      (∀ g ∈ S, w g ≤ 1 → ∃ P : MvPolynomial (Option (Fin b)) Ω, (∀ m, P.coeff m ∈ A) ∧
        (∃ m, w (P.coeff m) = 1) ∧ w (MvPolynomial.eval (fun o => Option.elim o g (fun i => (W i : Ω))) P) < 1) →
      Desingularization.AlgebraicIndependentResidues κ' (Desingularization.restrict w L') W ∧ Desingularization.residueTrdeg κ' (Desingularization.restrict w L') = b

def CoefficientFieldExchange : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (L : IntermediateField κ Ω),
    (∀ c : κ, c ≠ 0 → w (c : Ω) = 1) →
    ∀ (D : Subalgebra κ Ω), D.FG → (∀ x ∈ D, x ∈ L ∧ w x ≤ 1) → ∀ ρ₀ : ℝ≥0, ρ₀ < 1 →
    (∀ x ∈ centerLocalizationSubring w D, w x < 1 → w x ≤ ρ₀) →
    ∀ (κ' : Subfield Ω) (ι₀ : centerLocalizationSubring w D →+* κ') (ρ : ℝ≥0), ρ < 1 → Function.Surjective ι₀ →
      (∀ y, ι₀ y = 0 ↔ w (y : Ω) < 1) → (∀ y, w (((ι₀ y : κ') : Ω) - y) ≤ ρ) →
      (∀ z : κ', z ≠ 0 → w (z : Ω) = 1) →
      ∀ L' : IntermediateField κ' Ω, GroundChangeDirection w κ κ' L' ∧ GroundChangeDirection w κ' κ L

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
