import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AlgClosedCountableValuedReduction
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ValuationInvariants
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic

section

def SimpleExtensionRel (B B' : Type*) [CommRing B] [CommRing B'] [Algebra B B'] : Prop :=
  ∀ s : Finset B', ∃ (z : B') (g : B[X]), g.Monic ∧ aeval z g = 0 ∧ (∀ f : B[X], aeval z f = 0 → g ∣ f) ∧
    aeval z (derivative g) ≠ 0 ∧ ∀ x ∈ s, ∃ a b : B[X], IsUnit (aeval z b) ∧ x * aeval z b = aeval z a

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

noncomputable abbrev valuationRingOfClosure : Subring k := (w.comap (algebraMap k Ω)).integer

noncomputable abbrev IsAdmissibleExtension (K : IntermediateField k Ω) : Subring K := (restrict w K).integer

@[reducible] noncomputable def closureAlgebra (K : IntermediateField k Ω) : Algebra (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) :=
  FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)

noncomputable def valuationRingHom {K K' : IntermediateField k Ω} (h : K ≤ K') : IsAdmissibleExtension w K →+* IsAdmissibleExtension w K' :=
  ((IntermediateField.inclusion h).toRingHom).restrict (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') (fun _ ha => ha)

@[simp] theorem coe_integersHom {K K' : IntermediateField k Ω} (h : K ≤ K') (x : IsAdmissibleExtension w K) :
    (((valuationRingHom w h x : IsAdmissibleExtension w K') : K') : Ω) = ((x : K) : Ω) := rfl

@[reducible] noncomputable def valuationRingAlgebra {K K' : IntermediateField k Ω} (h : K ≤ K') : Algebra (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') :=
  (valuationRingHom w h).toAlgebra

theorem integersHom_injective {K K' : IntermediateField k Ω} (h : K ≤ K') : Function.Injective (valuationRingHom w h) :=
  fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun y : IsAdmissibleExtension w K' => ((y : K') : Ω)) e))

theorem isTower_closure {K K' : IntermediateField k Ω} (h : K ≤ K') :
    letI := closureAlgebra w K; letI := closureAlgebra w K'; letI := valuationRingAlgebra w h
    IsScalarTower (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') :=
  letI := closureAlgebra w K; letI := closureAlgebra w K'; letI := valuationRingAlgebra w h
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem isTower_integers {K K' K'' : IntermediateField k Ω} (h : K ≤ K') (h' : K' ≤ K'') :
    letI := valuationRingAlgebra w h; letI := valuationRingAlgebra w h'; letI := valuationRingAlgebra w (h.trans h')
    IsScalarTower (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') (IsAdmissibleExtension w K'') :=
  letI := valuationRingAlgebra w h; letI := valuationRingAlgebra w h'; letI := valuationRingAlgebra w (h.trans h')
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def HasIntegralCoeffs {K : IntermediateField k Ω} (f : K[X]) : Prop := ∀ i, w (f.coeff i : Ω) ≤ 1

def simpleGenerator (K K' : IntermediateField k Ω) : Prop :=
  K ≤ K' ∧ ∀ s : Finset Ω, (∀ x ∈ s, x ∈ K' ∧ w x ≤ 1) →
    ∃ z ∈ K', IsIntegral K z ∧ HasIntegralCoeffs w (minpoly K z) ∧
      ∀ x ∈ s, ∃ a b : K[X], HasIntegralCoeffs w a ∧ HasIntegralCoeffs w b ∧ w (aeval z b) = 1 ∧ x * aeval z b = aeval z a

def IsSimpleExtension {K K' : IntermediateField k Ω} (h : K ≤ K') : Prop :=
  letI := valuationRingAlgebra w h
  SimpleExtensionRel (IsAdmissibleExtension w K) (IsAdmissibleExtension w K')

inductive IsFieldTower : IntermediateField k Ω → IntermediateField k Ω → Prop
  | refl (K : IntermediateField k Ω) : IsFieldTower K K
  | step {K K' K'' : IntermediateField k Ω} : IsFieldTower K K' → simpleGenerator w K' K'' → IsFieldTower K K''

theorem IsFieldTower.le {K K' : IntermediateField k Ω} (h : IsFieldTower w K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | step _ h2 ih => exact ih.trans h2.1

noncomputable def algClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  (algebraicClosure L Ω).restrictScalars k

theorem mem_closure {L : IntermediateField k Ω} {x : Ω} : x ∈ algClosure L ↔ IsAlgebraic L x := by
  change x ∈ algebraicClosure L Ω ↔ _
  exact mem_algebraicClosure_iff

theorem le_closure (L : IntermediateField k Ω) : L ≤ algClosure L := fun x hx =>
  mem_closure.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : L))

def towerUnion (L : IntermediateField k Ω) : Prop :=
  ∃ 𝒯 : Set (IntermediateField k Ω), 𝒯.Nonempty ∧ DirectedOn (· ≤ ·) 𝒯 ∧ (∀ K ∈ 𝒯, IsFieldTower w L K ∧ K ≤ algClosure L) ∧
    ∀ x ∈ algClosure L, ∃ K ∈ 𝒯, x ∈ K

end

def SemistableReductionMixedCharSingle (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) : Prop :=
  ∀ K : IntermediateField k Ω,
    FormalSmoothness.TorsionFreeDifferentials (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl) ∧ FormalSmoothness.VanishingFirstHomologyOfQuotient (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl) ∧
    FormalSmoothness.FlatnessCondition p (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)

def SemistableReductionMixedCharForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun p k _ Ω _ _ w => SemistableReductionMixedCharSingle k Ω w p

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic
