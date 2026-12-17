import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSpans
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.RegularDescent
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

private theorem le_adjoinInverse_self {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (R : Subalgebra A K) (t : K) : R ≤ adjoinInverse R t := by
  unfold adjoinInverse
  exact SubalgebraLocalization.le_adjoin_inverse R

theorem regular_ideal_of_descent (hD : RegularityDescends.{u}) : RegularIdealSpans.{u} := by
  have hB := ValuativeIdealOverlaps.boundedSetLocalizes_of_regularDescent hD
  intro k _ _ _ p _ _ A K _ _ _ _ _ hfin hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hDim hArc hJet
    mc cc hspan hcc mn nnG mJ JG hcov hloc hJG hthird i l x hx hxnz
  have hXle : secondChart cc nnG i l ≤ adjoinInverse (secondChart cc nnG i l) x := le_adjoinInverse_self _ x
  have key : ∀ f ∈ secondChart cc nnG i l,
      f ∈ Submodule.span (secondChart cc nnG i l) (Set.range (JG i l)) ↔
        f ∈ valuationBoundedSet S Ach J d (secondChart cc nnG i l) :=
    fun f hf => mem_span_iff_mem_valuationBoundedSet S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ hthird i l f hf
  have vmono : ∀ f ∈ valuationBoundedSet S Ach J d (secondChart cc nnG i l),
      f ∈ valuationBoundedSet S Ach J d (adjoinInverse (secondChart cc nnG i l) x) := by
    intro f hf
    obtain ⟨hfX, hmem⟩ := (mem_valuationBoundedSet_iff S Ach J d _ f).1 hf
    exact (mem_valuationBoundedSet_iff S Ach J d _ f).2
      ⟨hXle hfX, ValuativeIdealOverlaps.boundedValuationIdeal_mono S Ach J d hXle hmem⟩
  apply Set.Subset.antisymm
  · intro z hz
    have h1 := hB k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hDim hArc hJet
      mc cc hspan hcc mn nnG hcov hloc i l x hx hxnz hz
    refine (Submodule.span_le.2 ?_ :
      Submodule.span (adjoinInverse (secondChart cc nnG i l) x)
          (Subtype.val '' (ValuativeIdealBounds.boundedValuationIdeal S Ach J d (secondChart cc nnG i l) :
            Set (secondChart cc nnG i l))) ≤
        Submodule.span (adjoinInverse (secondChart cc nnG i l) x) (Set.range (JG i l))) h1
    rintro _ ⟨f, hf, rfl⟩
    have hfv : (f : K) ∈ valuationBoundedSet S Ach J d (secondChart cc nnG i l) :=
      (mem_valuationBoundedSet_iff S Ach J d _ f).2 ⟨f.2, hf⟩
    exact span_mono_ring hXle _ ((key f f.2).2 hfv)
  · apply span_valuationBoundedSet_subset
    rintro _ ⟨l', rfl⟩
    exact vmono _ ((key _ (hJG i l l').1).1 (Submodule.subset_span ⟨l', rfl⟩))

theorem regularity_of_local_descent (hX : DoubleChartLocalization.{u}) (hD : RegularityDescends.{u}) : ChainRegularOverIdeal.{u} := by
  exact regularity_of_local_descent_ideal hX hD (regular_ideal_of_descent hD)

end

end Desingularization.FunctorialResolution.ChainConstruction
