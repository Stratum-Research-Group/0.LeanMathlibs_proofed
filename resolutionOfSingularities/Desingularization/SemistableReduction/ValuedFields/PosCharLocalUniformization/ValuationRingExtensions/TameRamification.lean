import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def IsTamelyRamified (p N : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω) (θ' : Ω) : Prop :=
  0 < N ∧ Nat.Coprime N p ∧ (∀ i, x' i ^ N = x i) ∧ IsSemistableShape w C x' W θ' ∧
    henselization w (grothendieckGroup C x W θ) ⊆ henselization w (grothendieckGroup C x' W θ')

def BaseChangeCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s N : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω)
    (θ' : Ω) (F F' : IntermediateField C Ω), IsSemistableShape w C x W θ → IsTamelyRamified p N w C x W θ x' θ' →
      (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') →
      ∀ z : Ω, IsAlgebraic F z → immersionAdjoint w F z →
        immersionAdjoint w F' z

def DegreeCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s N : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (x' : Fin r → Ω)
    (θ' : Ω) (F F' : IntermediateField C Ω), IsSemistableShape w C x W θ → IsTamelyRamified p N w C x W θ x' θ' →
      (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') →
      ∀ b ∈ F', immersionAdjoint w F b → b ∈ F

def CompletionCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (F : IntermediateField C Ω), IsSemistableShape w C x W θ → (F : Set Ω) = henselization w (grothendieckGroup C x W θ) →
    ∀ z : Ω, IsAlgebraic F z → immersionAdjoint w F z → z ∉ F →
      ∃ (N : ℕ) (x' : Fin r → Ω) (θ' : Ω) (F' : IntermediateField C Ω),
        IsTamelyRamified p N w C x W θ x' θ' ∧ (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') ∧
        ∃ y ∈ adjoin F' ({z} : Set Ω), y ∉ F' ∧ (y ^ p - y ∈ F' ∨ y ^ p ∈ F')

theorem isImmediate_adjoin_of_mem {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}
    {K : IntermediateField C Ω} {z y : Ω} (hz : immersionAdjoint w K z) (hy : y ∈ adjoin K ({z} : Set Ω)) :
    immersionAdjoint w K y := fun a ha ha0 =>
  hz a ((adjoin_simple_le_iff.2 hy) ha) ha0

theorem extension_of_generators (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hb : BaseChangeCompatible p w C) (hc : CompletionCompatible p w C) : linkEulerCharacteristic p w C := by
  intro hp hS hK r s x W θ F hsh hF z hz himm
  by_contra hzF
  obtain ⟨N, x', θ', F', hT, hF', y, hy, hyF, hyp⟩ := hc hp hS r s x W θ F hsh hF z hz himm hzF
  have himm' := hb hp hS r s N x W θ x' θ' F F' hsh hT hF hF' z hz himm
  have hyi := isImmediate_adjoin_of_mem himm' hy
  obtain ⟨hPolyIntegral, hAS⟩ := hK r s x' W θ' F' hT.2.2.2.1 hF'
  rcases hyp with h | h
  · exact hyF (hAS y h hyi)
  · exact hyF (hPolyIntegral y h hyi)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
