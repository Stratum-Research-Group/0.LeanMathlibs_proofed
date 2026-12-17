import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.TiltingDatum
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationRingData
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def SemistableReductionOfGoodBasis : Prop :=
  ∀ (K : IntermediateField k Ω) (n : ℕ) (τ : Fin n → valuationRing w K) (E : ℝ≥0), 1 ≤ E →
    (IsGoodBasis w E K τ ↔ GoodBasis.IsGoodBasis w K (fun i => (τ i : Ω)) E)

def HasGoodResidueExtension : Prop :=
  ∀ (K : IntermediateField k Ω) (n : ℕ) (τ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k K K),
    GoodBasis.GoodBasisData w K τ E d → GoodBasis.ExistsUniformConstant w p K τ d

def HasGoodStrictHenselization : Prop :=
  ∀ (K : IntermediateField k Ω) (n : ℕ) (τ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k K K),
    GoodBasis.GoodBasisData w K τ E d → GoodBasis.ExistsGlobalSectionLift w K τ E ∧ GoodBasis.ExistsSectionLift w p K E d

def HasGoodTransversality : Prop :=
  ∀ (K : IntermediateField k Ω) (n : ℕ) (τ τ₁ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k K K),
    GoodBasis.GoodBasisData w K τ E d → (∀ i, τ₁ i ^ p = τ i) → E ^ GoodBasis.constantSeq p n * Tilting.tiltToQuotient p w < 1 →
    GoodBasis.ExistsSemistableReduction w p K τ τ₁ E (Tilting.tiltToQuotient p w) d

end

def UniformSemistableReductionOfGoodBasis : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => SemistableReductionOfGoodBasis k Ω w
def UniversalGoodResidueExtension : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => HasGoodResidueExtension k Ω w p
def UniversalGoodStrictHenselization : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => HasGoodStrictHenselization k Ω w p
def UniversalGoodTransversality : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => HasGoodTransversality k Ω w p
def UniversalNearSupremum : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => HasNearSupremum k Ω w
def AllNarrow : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => IsNarrow k Ω w
def UniversalDescent : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => HasDescent k Ω w
def UniversalInitialReduction : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => HasInitialReduction k Ω w
def HenselizationInvertible : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => LocalUniformization.IsHenselizationInvariant k Ω w
def AllHaveSemistableModel : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => LocalUniformization.SemistableModelExists k Ω w
def tiltedTransfer : Prop := ExistsTiltingDatumForAll.{u} fun _ k _ Ω _ _ w _ _ _ _ _ => HasTransfer k Ω w

def HasIntrinsicTransversality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharZero k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) [Tilting.MixedCharValuedField p w], Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
    ∀ (L : IntermediateField k Ω) (n : ℕ) (τb : Fin n → Tilting.tiltIntegers p w) (E : ℝ≥0) (d₀ : Fin n → Derivation k L L),
      GoodBasis.GoodBasisData w L (ValuationTower.tauPow τb 0) E d₀ → E ^ GoodBasis.constantSeq p n * Tilting.tiltToQuotient p w < 1 →
      ValuationTower.ValuationRingData L τb ∧ ValuationTower.DerivationBasis L τb E ∧ ValuationTower.ProjectiveDenseGenerators L τb E

def SemistableReductionOfDerivationBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharZero k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) [Tilting.MixedCharValuedField p w], Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
    ∀ (L : IntermediateField k Ω) (n : ℕ) (τb : Fin n → Tilting.tiltIntegers p w) (E : ℝ≥0), (∀ i, (Tilting.untilt p w (τb i)) ∈ L) →
      ValuationTower.ValuationRingData L τb → ValuationTower.DerivationBasis L τb E →
      TiltingDatum p w (Tilting.tiltFieldValuation p w) (Tilting.untiltField p w) E L (fun i => algebraMap (Tilting.tiltIntegers p w) (Tilting.tiltMaximalIdeal p w) (τb i)) (ValuationTower.lattice L τb)

def ValueBoundImplication : Prop := UniversalGoodTransversality.{u} → HasIntrinsicTransversality.{u} → AbhyankarProperty.{u}

theorem isGoodReduction_of (hT1 : GoodBasis.ExistsSemistableReductionOfFrame.{u}) (hExistsFrameOfBasis : GoodBasis.ExistsFrameOfBasis.{u}) (hK : UniversalGoodResidueExtension.{u}) (hS : UniversalGoodStrictHenselization.{u}) : UniversalGoodTransversality.{u} := by
  intro p _ k _ _ Ω _ _ _ w hc hG hp K n τ τ₁ E d hB hr hs
  exact hT1 k Ω w p hG hp K n τ τ₁ E (Tilting.tiltToQuotient p w) d (hExistsFrameOfBasis k Ω w K n τ E d hB) hr (Tilting.sqrtNormP_sq p w) hs
    (hS p k Ω w hc hG hp K n τ E d hB).2 (hK p k Ω w hc hG hp K n τ E d hB)

theorem of_hasIntrinsicTransversality (hT1 : UniversalGoodTransversality.{u}) (hExistsFrameOfBasis : GoodBasis.ExistsFrameOfBasis.{u}) (hBU : GoodBasis.ExistsBasisLift.{u}) (hTow : ValuationTower.towerOfSemistable.{u})
    (hT2 : ValuationTower.valuationRingDataOfSemistable.{u}) : HasIntrinsicTransversality.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG L n τb E d₀ hB hs
  have hc : PositiveCharacteristic.IsCompleteValuation w := Tilting.MixedCharValuedField.complete (p := p)
  have hp : w (p : Ω) < 1 := Tilting.MixedCharValuedField.wp_lt
  have : IsAlgClosed k := hG.1
  obtain ⟨Es, d, -, hT⟩ := hTow p k Ω w L n τb E d₀ hB (hExistsFrameOfBasis k Ω w L n _ E d₀ hB) hs
    (fun M τ τ₁ E' d h1 h2 h3 => hT1 p k Ω w hc hG hp M n τ τ₁ E' d h1 h2 h3)
    (fun M τ τ₁ E' E₁ d d₁ h1 h2 h3 => hBU k Ω w p M n τ τ₁ E' E₁ d d₁ h1 h2 h3)
  exact hT2 p k Ω w L n τb E Es d hT

theorem of_hausdorffProperty (hOwn : HasIntrinsicTransversality.{u}) (hDerivationBasis : SemistableReductionOfDerivationBasis.{u}) (hGB : UniformSemistableReductionOfGoodBasis.{u}) : HausdorffProperty.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG K n τ E _ hτ hS τf hτf
  have hc : PositiveCharacteristic.IsCompleteValuation w := Tilting.MixedCharValuedField.complete (p := p)
  have hp : w (p : Ω) < 1 := Tilting.MixedCharValuedField.wp_lt
  have hle : ∀ i, Tilting.tiltFieldValuation p w (τf i) ≤ 1 := fun i => by rw [← Tilting.norm_fracSharp, hτf]; exact (τ i).2.2
  choose τb hτb using fun i => Tilting.integers_fracValuation.exists_of_le_one (hle i)
  have hsh : ∀ i, Tilting.untilt p w (τb i) = (τ i : Ω) := fun i => by rw [← hτf i, ← hτb i, Tilting.untiltField_algebraMap]
  have h0 : ValuationTower.tauPow τb 0 = fun i => (τ i : Ω) := funext hsh
  obtain ⟨d₀, hd⟩ := (hGB p k Ω w hc hG hp K n τ E hS.1.le).1 hτ
  have hs : E ^ GoodBasis.constantSeq p n * Tilting.tiltToQuotient p w < 1 := by
    have h2 : (E ^ GoodBasis.constantSeq p n * Tilting.tiltToQuotient p w) ^ 2 < 1 := by rw [mul_pow, Tilting.sqrtNormP_sq]; exact hS.2
    exact (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 h2
  obtain ⟨h1, h2, -⟩ := hOwn p k Ω w hG K n τb E d₀ (h0 ▸ hd) hs
  have h3 := hDerivationBasis p k Ω w hG K n τb E (fun i => by rw [hsh]; exact (τ i).2.1) h1 h2
  have e : (fun i => algebraMap (Tilting.tiltIntegers p w) (Tilting.tiltMaximalIdeal p w) (τb i)) = τf := funext hτb
  exact ⟨ValuationTower.lattice K τb, e ▸ h3⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
