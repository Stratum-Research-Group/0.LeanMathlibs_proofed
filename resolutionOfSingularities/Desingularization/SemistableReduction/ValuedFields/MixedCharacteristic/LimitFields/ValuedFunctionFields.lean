import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationRingData
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

section
variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

noncomputable def baseField (k : Type u) [Field k] [Algebra k Ω] {n : ℕ} (τb : Fin n → tiltIntegers p w) : IntermediateField k Ω :=
  adjoin k (Set.range (tauPow τb 0))

noncomputable def transcendenceBasis {n : ℕ} (τb : Fin n → tiltIntegers p w) (i : Fin n) : tiltMaximalIdeal p w := algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (τb i)

noncomputable def fiber (k : Type u) [Field k] [Algebra k Ω] {n : ℕ} (τb : Fin n → tiltIntegers p w) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) := adjoin (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Set.range (transcendenceBasis τb))

noncomputable def extensionField (k : Type u) [Field k] [Algebra k Ω] {n : ℕ} (τb : Fin n → tiltIntegers p w) (θ : tiltMaximalIdeal p w) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) := fiber k τb ⊔ (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k)⟮θ⟯

def IsDenseIn (M N : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)) : Prop :=
  ∀ z ∈ N, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ M, tiltFieldValuation p w (z - y) < ε

structure ValuedFunctionFieldHypotheses (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) : Prop where
  ground : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))
  vff : IsValuedFunctionFieldOverGround k (restrict w L)
  basis : ∃ d₀ : Fin n → Derivation k L L, GoodBasisData w L (tauPow τb 0) E d₀
  small : E ^ constantSeq p n * tiltToQuotient p w < 1
  iL : ValuationRingData L τb
  derivationBasisL : DerivationBasis L τb E
  iK : ValuationRingData (baseField k τb) τb
  derivationBasisBase : DerivationBasis (baseField k τb) τb E
  projectiveDenseGenBase : ProjectiveDenseGenerators (baseField k τb) τb E

def IsFiniteRank (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Prop :=
  ∃ m : ℕ, ∀ x : Fin (m + 1) → tiltMaximalIdeal p w, (∀ i, x i ∈ lattice L τb) →
    ∃ c : Fin (m + 1) → tiltMaximalIdeal p w, (∀ i, c i ∈ lattice (baseField k τb) τb) ∧ c ≠ 0 ∧ ∑ i, c i * x i = 0

def primitiveElement (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Prop :=
  ∃ θ ∈ lattice L τb, IsSeparable (fiber k τb) θ ∧ IsDenseIn (extensionField k τb θ) (lattice L τb)

end

def ForallRationalRankAddResidueTranscendenceDegreeLe (X : ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) [MixedCharValuedField p w]
    (_ : IntermediateField k Ω) (n : ℕ) (_ : Fin n → tiltIntegers p w) (_ : ℝ≥0), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type u) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0) [MixedCharValuedField p w] (L : IntermediateField k Ω) (n : ℕ) (τb : Fin n → tiltIntegers p w) (E : ℝ≥0),
    ValuedFunctionFieldHypotheses L τb E → X p k Ω w L n τb E

def RationalRankFinite : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun _ _ _ _ _ _ _ _ _ L _ τb _ => IsFiniteRank L τb
def ExistsDenseSubfield : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun _ _ k _ _ _ _ _ _ _ _ τb _ => IsDenseIn (fiber k τb) (lattice (baseField k τb) τb)
def ExistsPrimitiveElement : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun _ _ k _ _ _ _ _ _ L _ τb _ =>
  IsFiniteRank L τb → IsDenseIn (fiber k τb) (lattice (baseField k τb) τb) → primitiveElement L τb
def ThickValuedFunctionField : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun p _ k _ _ _ _ w _ L _ τb _ =>
  ∀ θ ∈ lattice L τb, IsSeparable (fiber k τb) θ → ReductionImplications.IsBroad (tiltFieldValuation p w) (extensionField k τb θ)
def TranscendenceDegreeBound : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun p _ k _ _ _ _ w _ L _ τb _ =>
  ∀ θ ∈ lattice L τb, IsSeparable (fiber k τb) θ → Algebra.trdeg (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (extensionField k τb θ) = Algebra.trdeg k L
def RationalRankAddResidueTranscendenceDegreeEq : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun p _ k _ _ _ _ w _ L _ τb _ =>
  ∀ M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w), M ≤ lattice L τb → IsDenseIn M (lattice L τb) →
    rationalRank (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (restrict (tiltFieldValuation p w) M) = rationalRank k (restrict w L) ∧
    residueTranscendenceDegree (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (restrict (tiltFieldValuation p w) M) = residueTranscendenceDegree k (restrict w L)
def ExistsValuedFunctionFieldOverGround : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun p _ k _ _ _ _ w _ _ _ τb _ =>
  ∀ θ : tiltMaximalIdeal p w, IsValuedFunctionFieldOverGround (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (restrict (tiltFieldValuation p w) (extensionField k τb θ))

def RationalRankAddResidueTranscendenceDegreeLe : Prop := ForallRationalRankAddResidueTranscendenceDegreeLe.{u} fun p _ k _ _ _ _ w _ L _ τb _ =>
  ∃ M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w), ReductionImplications.IsModel w (tiltFieldValuation p w) L (lattice L τb) M

theorem level_le {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
    {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} (ht : ∀ i, τb i ∈ valuationBound L τb) {θ : tiltMaximalIdeal p w}
    (hθ : θ ∈ lattice L τb) : extensionField k τb θ ≤ lattice L τb := by
  refine sup_le ?_ ?_
  · refine adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨τb i, ht i, rfl⟩
  · exact adjoin_le_iff.2 (by rintro _ rfl; exact hθ)

theorem isAlgClosedNontrivialCountableValued_of_isValueIndependent (h1 : RationalRankFinite.{u}) (h2 : ExistsDenseSubfield.{u}) (h3 : ExistsPrimitiveElement.{u}) (h4 : ThickValuedFunctionField.{u}) (h5 : TranscendenceDegreeBound.{u})
    (h6 : RationalRankAddResidueTranscendenceDegreeEq.{u}) (h7 : ExistsValuedFunctionFieldOverGround.{u}) : RationalRankAddResidueTranscendenceDegreeLe.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H
  obtain ⟨θ, hθ, hsep, hd⟩ := h3 p k Ω w L n τb E H (h1 p k Ω w L n τb E H) (h2 p k Ω w L n τb E H)
  have hle := level_le (k := k) H.iL.tau hθ
  obtain ⟨hr, hs⟩ := h6 p k Ω w L n τb E H _ hle hd
  exact ⟨extensionField k τb θ, h7 p k Ω w L n τb E H θ, h4 p k Ω w L n τb E H θ hθ hsep, hle, hd,
    h5 p k Ω w L n τb E H θ hθ hsep, hr, hs⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
