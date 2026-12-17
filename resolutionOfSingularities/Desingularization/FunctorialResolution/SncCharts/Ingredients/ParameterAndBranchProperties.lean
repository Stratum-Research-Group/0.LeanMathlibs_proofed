import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.MinimalPrimeCountOfSncIdeal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (m : ℕ) (z : Fin m → R) (S : Finset (Fin m))
    (I : Ideal R), Ideal.span (Set.range z) = maximalIdeal R → ringKrullDim R = m →
    I.radical = (Ideal.span {∏ i ∈ S, z i}).radical → _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount I = S.card

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.BlowupChartParametersExtendToRegularSystem : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (m : ℕ) (z : Fin m → R),
    Ideal.span (Set.range z) = maximalIdeal R → ringKrullDim R = m →
    ∀ (n : ℕ) (i : Fin m), i.val < n → n ≤ m →
    ∀ Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < n})) (z i)),
      Q.asIdeal.comap (algebraMap R (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < n})) (z i))) = maximalIdeal R →
      let B := _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < n})) (z i)
      let F : Fin m → Localization.AtPrime Q.asIdeal := fun j =>
        if h : j.val < n ∧ j ≠ i then
          algebraMap B (Localization.AtPrime Q.asIdeal)
            ⟨algebraMap R (Localization.Away (z i)) (z j) * IsLocalization.Away.invSelf (z i),
              Algebra.subset_adjoin ⟨z j, Ideal.subset_span ⟨j, h.1, rfl⟩, rfl⟩⟩
        else algebraMap R (Localization.AtPrime Q.asIdeal) (z j)
      ∃ (p : ℕ) (w : Fin p → Localization.AtPrime Q.asIdeal) (ι : {j // F j ∈ maximalIdeal (Localization.AtPrime Q.asIdeal)} → Fin p),
        Ideal.span (Set.range w) = maximalIdeal _ ∧ ringKrullDim (Localization.AtPrime Q.asIdeal) = p ∧
        Function.Injective ι ∧ ∀ j, F j.1 = w (ι j)

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
