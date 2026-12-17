import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ReducibilityConditions
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SemistableReductionExistence
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AffineSemistableReduction
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgClosedOfResidueField
open IntermediateField Polynomial
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

section
variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ) (ϑ : ℝ≥0)

def ExistsRegularModel : Prop :=
  ∀ (l : IntermediateField k Ω) (U c a : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → 0 < j → affineData w p ϑ l U c a j (dist w U l) → IsConvergent w U c → (∃ c'' ∈ l, ∀ b ∈ l, w b ≠ w (U - c'')) →
    LiesBelow k Ω w l (fun _ d => p * d ≤ listPotential w l U ψ) →
    OutsideAffineLocus w l U ψ ((U - c) ^ p ^ j - a) (dist w U l ^ p ^ j)

def ExistsSmoothModel : Prop :=
  ∀ (l : IntermediateField k Ω) (U c a : Ω) (j : ℕ) (ψ : Finset (Polynomial Ω)), LocalUniformizationAbove w l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U → LeadingTermNeZero ψ →
    CoefficientFamily l ψ → 0 < j → affineData w p ϑ l U c a j (dist w U l) → IsConvergent w U c → (∀ c'' ∈ l, ∃ b ∈ l, w b = w (U - c'')) →
    LiesBelow k Ω w l (fun U' d => w U' < 1 ∧ p * d ≤ listPotential w l U ψ) →
    OutsideAffineLocus w l U ψ ((U - c) ^ p ^ j - a) (dist w U l ^ p ^ j)

def ExistsModelOverHenselization : Prop :=
  ∀ (l : IntermediateField k Ω) (U : Ω) (ψ : Finset (Polynomial Ω)),
    (w U < 1 → OutsideLocusAtZero w l U ψ → OutsideLocus w l U ψ) ∧
    (∀ (c a : Ω) (j : ℕ) (ρ : ℝ≥0), ρ ≤ 1 → affineData w p ϑ l U c a j ρ →
      (w U < 1 ∨ (w U = 1 ∧ ρ = 1 ∧ c = 0)) →
      OutsideAffineLocus w l U ψ ((U - c) ^ p ^ j - a) (ρ ^ p ^ j) → OutsideAffineHenselizationLocus w l U ψ ((U - c) ^ p ^ j - a) (ρ ^ p ^ j)) ∧
    (∀ (a : Ω) (ρ : ℝ≥0), a ∈ l → w (U - a) < ρ → ρ ≤ w U → w U ≤ 1 →
      OutsideLocusAtZero w l (U - a) (taylorCoefficients a ψ) → OutsideAffineLocus w l U ψ (U - a) ρ)

def DescendsAlongFiniteExtension : Prop :=
  ∀ (l : IntermediateField k Ω) (U c a : Ω) (q : ℕ) (ρ : ℝ≥0) (f : Polynomial Ω) (ψ : Finset (Polynomial Ω)),
    LocalUniformizationAbove w l → Desingularization.SemistableReduction.RegularModels.ChartExpansion.StandardForm w l U → CoefficientFamily l ψ → Coefficients l f → c ∈ l → w c ≤ 1 → ρ ≤ 1 → FarFromRoots w f a ρ → w ((U - c) ^ q - a) < ρ →
    OutsideAffineHenselizationLocus w (l ⊔ k⟮a⟯) U ψ ((U - c) ^ q - a) ρ → OutsideLocus w l U ψ

def GluesLocalModels : Prop :=
  DomainCondition k Ω w → ExistsRegularModel k Ω w p ϑ → ExistsSmoothModel k Ω w p ϑ → ExistsModelOverHenselization k Ω w p ϑ → IsConstantReducible k Ω w p ϑ → DescendsAlongFiniteExtension k Ω w → DecreasesInvariant k Ω w → ReducedPart k Ω w

end

def ExistsCenterForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => DomainCondition k Ω w
def InductionOnRationalRankForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => DecreasesInvariant k Ω w
def DescendsAlongFiniteExtensionForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => DescendsAlongFiniteExtension k Ω w
def IsHenselizationInvariantForAll : Prop := SemistableReductionMixedCharOfAlgClosedCountableValued.{u} fun _ k _ Ω _ _ w => ValuationCharts.IsHenselizationInvariant k Ω w
def ExistsRegularModelForAll : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => ExistsRegularModel k Ω w p ϑ
def ExistsSmoothModelForAll : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => ExistsSmoothModel k Ω w p ϑ
def ExistsModelOverHenselizationForAll : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => ExistsModelOverHenselization k Ω w p ϑ
def GluesLocalModelsForAll : Prop := AllConditionsHold.{u} fun p k _ Ω _ _ w ϑ => GluesLocalModels k Ω w p ϑ

theorem forall_of_steps (hGl : GluesLocalModelsForAll.{u}) (hExistsCenterForAll : ExistsCenterForAll.{u}) (hExistsRegularModelForAll : ExistsRegularModelForAll.{u}) (h34 : ExistsSmoothModelForAll.{u}) (hH : ExistsModelOverHenselizationForAll.{u})
    (hC : AllConstantReducible.{u}) (hD : DescendsAlongFiniteExtensionForAll.{u}) (hP : InductionOnRationalRankForAll.{u}) (hI : IsHenselizationInvariantForAll.{u}) : AllHaveSemistableModel.{u} := by
  intro p _ k _ _ Ω _ _ _ w hc hG hp
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  obtain ⟨ϑ, h1, h2⟩ := exists_between hp
  exact exists_semistable_reduction
    (hGl p k Ω w hc hG hp ϑ h1 h2 (hExistsCenterForAll p k Ω w hc hG hp) (hExistsRegularModelForAll p k Ω w hc hG hp ϑ h1 h2) (h34 p k Ω w hc hG hp ϑ h1 h2)
      (hH p k Ω w hc hG hp ϑ h1 h2) (hC p k Ω w hc hG hp ϑ h1 h2) (hD p k Ω w hc hG hp) (hP p k Ω w hc hG hp))
    (ValuationCharts.ChartConstruction.rank_one hG) (hI p k Ω w hc hG hp) affine_semistableReduction (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le (Or.inr hG)) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (Or.inr hG))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps
