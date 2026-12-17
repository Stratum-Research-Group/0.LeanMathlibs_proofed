import Desingularization.CubePatching.CollarCutoff
import Desingularization.CubePatching.SeenByAllFunctions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.CenterOfDominatingRing
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartRankFormula
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartAtSncPoint
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.JacobianDeterminantComposition
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.JacobianNormUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.Patching.SeeingModelInputs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
section
open IsLocalRing

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.prime_of_toCotangent_ne_zero {R : Type*} [CommRing R] [IsRegularLocalRing R] (y : R) (hy : y ∈ maximalIdeal R)
    (h0 : (maximalIdeal R).toCotangent ⟨y, hy⟩ ≠ 0) : Prime y := by
  have hli : LinearIndependent (ResidueField R)
      (fun j : Fin 1 => (maximalIdeal R).toCotangent ⟨(fun _ : Fin 1 => y) j, hy⟩) :=
    linearIndependent_unique_iff.mpr h0
  obtain ⟨_, hreg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (fun _ : Fin 1 => y) (fun _ => hy) hli
  have hd := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (R ⧸ Ideal.span (Set.range fun _ : Fin 1 => y))
  rw [Set.range_const] at hd
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply h0
    rw [show (⟨0, hy⟩ : maximalIdeal R) = 0 from rfl, map_zero]
  exact (Ideal.span_singleton_prime hy0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.not_dvd_of_partialRegularSystem {R : Type*} [CommRing R] [IsLocalRing R] {s : ℕ} (y : Fin s → R) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters y)
    {k k' : Fin s} (hk : k ≠ k') : ¬ y k ∣ y k' := by
  classical
  obtain ⟨hm, hli⟩ := hy
  rintro ⟨r, hr⟩
  have hc : (maximalIdeal R).toCotangent ⟨y k', hm k'⟩ =
      (algebraMap R (ResidueField R) r) • (maximalIdeal R).toCotangent ⟨y k, hm k⟩ := by
    have : (⟨y k', hm k'⟩ : maximalIdeal R) = r • ⟨y k, hm k⟩ := Subtype.ext (by simp [hr, mul_comm])
    rw [this, map_smul, algebraMap_smul]
  rw [linearIndependent_iff'] at hli
  have := hli {k, k'} (fun i => if i = k' then 1 else -(algebraMap R (ResidueField R) r)) (by
    rw [Finset.sum_pair hk, if_neg hk, if_pos rfl, one_smul, hc, neg_smul, neg_add_cancel])
    k' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp at this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
