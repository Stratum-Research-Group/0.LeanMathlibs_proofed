import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
universe u

theorem goodDescendsFromGaussPoint_of_gaussExtension (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k]
    (hP1 : GaussExtensionPrincipalDescent k) (hP2 : GaussExtensionKrullDimEq k) (hP3 : GaussExtensionRegularityDescent k) : GoodDescendsFromGaussPoint k := by
  intro K _ _ _ j π A S p hp _ hA hg hpπ R _ hRA hgood
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨-, -, -, hN, hF, hI, -⟩ := hB.pt ⟨A, hA, hRA⟩
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hSR : S ⊆ R := fun s hs => hAR (hg.1 hs)
  have hio : (inclusionAlgHom (k := k) (K := K) (j := j) : K → RationalFunctionField K j) = algebraMap K (RationalFunctionField K j) :=
    funext inclusionAlgHom_apply
  obtain ⟨C⟩ := hgood
  unfold extendBoundary at C
  rw [hio] at C
  have hπ := hg.2 R hRA
  have hpS : (p : K) ∈ spanIn R S := hπ ▸ hpπ R hRA
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k K)).2
      (Nat.cast_ne_zero.2 hp.ne_zero)
  unfold IsLogRegular
  rw [hπ]
  exact nonempty_logCoordinates_of_gaussPoint hP1 hP2 hP3 R hN hI hF hSR hpS hp0 C

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
