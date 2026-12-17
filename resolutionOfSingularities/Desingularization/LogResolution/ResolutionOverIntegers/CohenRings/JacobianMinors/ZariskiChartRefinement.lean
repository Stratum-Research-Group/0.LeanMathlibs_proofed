import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalFractionOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.ChartsOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SmallerZariskiChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsChartContainingCoordinates_of_existsSmallerZariskiChart (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartOfNatCastNeZero Λ) (hAway : ExistsSmallerZariskiChart Λ) (hFN : FiniteNormalization Λ) :
    ExistsChartContainingCoordinates Λ p κ red s t φ := by
  intro hB S c fd XT j H ym xm C hst b yb hyb x hx hZx hρx
  obtain ⟨-, -, hsnc, -, -, -, hTπ, -⟩ := hst
  have hself : ∀ {R}, R ∈ H.F.X → pullback H.F.X H.F.π R = H.F.π R := fun hR =>
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq H.F H.F.idl hR
  have hpinv : ∀ R ∈ H.F.X, IsPrincipalAt H.F.π R := fun R hR => by
    obtain ⟨g, hg⟩ := (hsnc R hR).2
    exact ⟨g, by rw [← hself hR]; exact hg⟩
  let FF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ H.K j p t := { toEquivariantBoundaryVariety := H.F, pe := H.pe, algebraMap_mem_boundaryIdeal := H.boundaryContainsParameters, pinv := hpinv }
  have hp : (p : H.K) ≠ 0 := by
    have h1 : algebraMap Λ H.K (p : Λ) = (p : H.K) := map_natCast (algebraMap Λ H.K) p
    rw [← h1]
    intro h0
    exact hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ H.K) (h0.trans (map_zero _).symm))
  obtain ⟨c0, hxc0, -⟩ := hZ p κ red e m s t φ hB H.K j FF H.F.X H.F.X x hp
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.baseIsModel Λ hB hFN H.K j H.F) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self H.F.var) hx (hsnc x hx)
    (by rw [hself hx]; exact hZx)
  let c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X := ofEqOnSpec c0 (fun R hR => (hself (c0.sub hR)).symm)
  obtain ⟨c2, hxc2, hTc⟩ := hAway H.K p H.F.π H.F.X c1 x
    (Set.range (fun i => ym.ρ (yb i)) ∪ Set.range ym.T) hxc0
    ((Set.finite_range _).union (Set.finite_range _))
    (Set.union_subset (Set.range_subset_iff.2 hρx) (Set.range_subset_iff.2 (fun l => (hTπ x hx l).1)))
  exact ⟨c2, hxc2, fun i => hTc (Or.inl ⟨i, rfl⟩), fun l => hTc (Or.inr ⟨l, rfl⟩)⟩

end

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsUniformCokernelBound_of_existsStrictChart (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartOfNatCastNeZero Λ) (hFN : FiniteNormalization Λ) : ExistsUniformCokernelBound Λ p κ red s t φ :=
  existsUniformCokernelBound_of_existsChartContainingCoordinates (existsChartContainingCoordinates_of_existsSmallerZariskiChart hZ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.SmallerZariskiChart.existsSmallerZariskiChart Λ) hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.LocalFraction.localFractionOfCoordinateImage Λ p κ red s t φ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
