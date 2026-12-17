import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.AdaptedCoordinates
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.AdjoinFieldSpan
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.DerivationExtension
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.CoordinateDerivation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {L : IntermediateField k Ω} {n : ℕ} {τ τ₁ : Fin n → Ω} {E ρ : ℝ≥0} {d : Fin n → Derivation k L L}
  {p : ℕ}

theorem isIntegral_coord (hp : 0 < p) (hmem : ∀ i, τ i ∈ L) (hτ : ∀ i, τ₁ i ^ p = τ i)
    (x : (Fin n → Fin p) → L) : IsIntegral L (xCoord τ₁ x) := by
  refine IsIntegral.sum _ fun a _ => IsIntegral.mul (isIntegral_algebraMap (R := L) (x := x a)) ?_
  refine IsIntegral.prod _ fun i _ => IsIntegral.pow (IsIntegral.of_pow hp ?_) _
  rw [hτ]
  exact isIntegral_algebraMap (R := L) (x := ⟨τ i, hmem i⟩)

theorem adjoinField_ext [CharZero k] (hp : 0 < p) (hmem : ∀ i, τ i ∈ L) (hτ : ∀ i, τ₁ i ^ p = τ i)
    (D : Derivation k L L) : ∃ D₁ : Derivation k (sumNorm L τ₁) (sumNorm L τ₁),
      ∀ (h : L) (h' : sumNorm L τ₁), (h' : Ω) = h → ((D₁ h' : sumNorm L τ₁) : Ω) = (D h : L) := by
  letI : Algebra L (sumNorm L τ₁) := (IntermediateField.inclusion (le_adjoinField (τ₁ := τ₁))).toRingHom.toAlgebra
  haveI : IsScalarTower k L (sumNorm L τ₁) := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : IsScalarTower L (sumNorm L τ₁) Ω := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI : Algebra.IsAlgebraic L (sumNorm L τ₁) := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (algebraMap (sumNorm L τ₁) Ω).injective]
    obtain ⟨x, hx⟩ := span_eq_adjoinField hp hmem hτ z z.2
    have : algebraMap (sumNorm L τ₁) Ω z = xCoord τ₁ x := hx
    rw [this]
    exact (isIntegral_coord hp hmem hτ x).isAlgebraic⟩
  haveI : Algebra.FormallyEtale L (sumNorm L τ₁) := Algebra.FormallyEtale.of_isSeparable L _
  obtain ⟨D₁, h₁⟩ := exists_derivation_extension (k := k) (K := L) (K₁ := sumNorm L τ₁) D
  refine ⟨D₁, fun h h' hh => ?_⟩
  have : h' = algebraMap L (sumNorm L τ₁) h := Subtype.ext hh
  rw [this, h₁]
  rfl

def parameter (L : IntermediateField k Ω) (τ₁ : Fin n → Ω) (j : Fin n) : sumNorm L τ₁ := ⟨τ₁ j, root_mem_adjoinField j⟩

def lift (τ₁ : Fin n → Ω) (x : L) : sumNorm L τ₁ := ⟨x, le_adjoinField x.2⟩

theorem coe_monomial_eq (a : Fin n → Fin p) : ((monomial (parameter L τ₁) a : sumNorm L τ₁) : Ω) = monomial τ₁ a := by
  unfold monomial
  push_cast
  rfl

theorem coord_eq (δ : Fin n → Derivation k (sumNorm L τ₁) (sumNorm L τ₁))
    (h1 : ∀ (i : Fin n) (h : L) (h' : sumNorm L τ₁), (h' : Ω) = h →
      ((δ i h' : sumNorm L τ₁) : Ω) = (p : Ω) * ((d i h : L) : Ω))
    (h2 : ∀ i j : Fin n, δ i (parameter L τ₁ j) = if i = j then parameter L τ₁ j else 0)
    (i : Fin n) (x : (Fin n → Fin p) → L) (z : sumNorm L τ₁) (hz : (z : Ω) = xCoord τ₁ x) :
    ((δ i z : sumNorm L τ₁) : Ω) = xCoord τ₁ (derivX d i x) := by
  have hz' : z = ∑ a, lift τ₁ (x a) * monomial (parameter L τ₁) a := by
    apply Subtype.ext
    rw [hz]
    push_cast
    simp_rw [coe_monomial_eq]
    rfl
  rw [hz', map_sum]
  push_cast
  unfold xCoord
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.leibniz, derivation_monomial_eq h2]
  simp only [smul_eq_mul]
  push_cast
  rw [coe_monomial_eq, h1 i (x a) (lift τ₁ (x a)) rfl]
  simp only [derivX, lift]
  push_cast
  ring

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
