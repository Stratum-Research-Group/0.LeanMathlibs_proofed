import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradedDictionary (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A] (𝒜 : ℤ → AddSubgroup A)
    (r0 : ℕ) (T' w : A) {K' K'' : Type u} [Field K'] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'] [Field K''] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'']
    [Algebra K' K''] [IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K' K''] (ι : A →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] K'') (c f : K') : Prop :=
  Function.Injective ι ∧ algebraMap K' K'' f = ι (T' ^ r0 * w) ∧
    Transcendental K' (ι T') ∧ IntermediateField.adjoin K' {ι T'} = ⊤ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart ι.range ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') (ι T') ι.range ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn ι.range (algebraMap K' K'' c * ι T' ^ r0) ∧ f ≠ 0 ∧
    (∀ (l : ℤ), ∀ g ∈ 𝒜 l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HasWeight (K' := K') (ι T') l (ι g))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.ExistsGradedDictionary (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A] (𝒜 : ℤ → AddSubgroup A) (r0 : ℕ) (T' w : A),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsGoodGradedChart p 𝒜 r0 T' w →
    ∃ (K' K'' : Type u) (_ : Field K') (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K') (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K')
      (_ : Field K'') (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'') (_ : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'') (_ : Algebra K' K'')
      (_ : IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K' K'') (ι : A →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] K'') (c f : K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradedDictionary p 𝒜 r0 T' w ι c f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.SncOfRegularSncAtPrimes : Prop :=
  ∀ (k K A : Type u) [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [CommRing A] [Algebra k A]
    (ι : A →ₐ[k] K) (t : A), Function.Injective ι → (∀ (P : Ideal A) (_ : P.IsPrime), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsRegularSncAt P t) →
    ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec ι.range, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal (ι t)) R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdealIsSpanProd (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A] (𝒜 : ℤ → AddSubgroup A) (r0 : ℕ) (T' w : A)
    (K' K'' : Type u) [Field K'] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'] [Field K''] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'']
    [Algebra K' K''] [IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K' K''] (ι : A →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] K'') (c f : K'),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsGoodGradedChart p 𝒜 r0 T' w → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradedDictionary p 𝒜 r0 T' w ι c f →
    ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec ι.range, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightIdealRangeProduct (K' := K') (ι T') r0 R =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (ι '' ((∏ l ∈ Finset.range r0, Ideal.span (𝒜 (l : ℤ) : Set A) : Ideal A) : Set A))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.Defs
