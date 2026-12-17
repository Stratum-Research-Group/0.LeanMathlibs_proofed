import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundedIdealHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentLocallyProduct
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DominatedChartAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace exists_chart_adjoinCoords_away_of_dominates)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem normDescentAlongLocallyProductMap_of_frobeniusLiftBase (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hI : IntegralClosureProperties Λ) (hV : ValuativeCriterion Λ) (hPt : ValuativePointProperties Λ) (hGr : GradingProperties Λ)
    (hIclInv : IntegralClosureInvariant Λ) (hTo : UntiltPointHasSeminorm Λ t) (hOf : SeminormPointLiftsToUntiltPoint Λ t κ p) (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V)
    (hS : SharpSurjective V) : NormDescentAlongLocallyProductMap V Λ κ hW := by
  intro hAC hF1 K Kh _ _ _ _ _ _ _ _ jj jj' F Fh O' J φ' hFp hsc hφ hlink _ hOnto hLocallyProduct hGenericFibers hπ hO hJ hJinv hJcos hyp
  · have hLF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap.hasLocalMaxForm_of_idealNorm_eq hB hVar hId hPt hC hN hS hTo hOf hAC hF1 F Fh O' J hFp hsc hO hLocallyProduct hGenericFibers hπ hJ hJcos hyp
    have hpreOO : IsOpenSubspace (preimageSpace Fh.X O') (preimageSpace Fh.X O') := by
      refine ⟨subset_rfl, fun R' h => ?_⟩
      obtain ⟨hR'X, R₁, hR₁O, hd⟩ := h
      obtain ⟨A₂, n₂, z₂, hz₂, D₂₀, f₂, -, -, -, -, -, -, -, -, -, hch2, hsub2, hR'2⟩ :=
        exists_chart_adjoinCoords_away_of_dominates hB hVar F Fh O' hO hLocallyProduct hR'X hR₁O hd
      exact ⟨_, hch2, hR'2, hsub2⟩
    have hloc : ∀ R ∈ O', (1 : K) ∉ pullback F.X F.π R → ∃ Ach : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧
        spec Ach ⊆ O' ∧ ∃ T : Finset K, (∀ f ∈ T, f ∈ Ach) ∧
          IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set K)) (pullback F.X F.π) ∧
          ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), 0 < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap.descendedNorm V t Fh O' J w ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap.descendedNorm V t Fh O' J w = ⨆ f ∈ T, w.v f := by
      intro R hR hz
      obtain ⟨A, hA, hRA, hAO, T, hTA, hcos, hv⟩ := hLF R hR hz
      refine ⟨A, hA, hRA, hAO, T, hTA, hcos, fun w hw => ?_⟩
      have e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap.descendedNorm V t Fh O' J w = ⨆ f ∈ T, w.v f := by
        unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap.descendedNorm; rw [(hv w hw).2, csSup_singleton]
      exact ⟨e ▸ (hv w hw).1, e⟩
    have hIdl0 := (isCoherentIdeal_boundedIdeal_of_locally_sup hB hVar hId hI hV hPt F O' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap.descendedNorm V t Fh O' J) hO hloc).1
    exact exists_isHomogeneousIdeal_idealNorm_eq V hB hVar hId hI hV hPt F Fh O' J hO hLF
      (isHomogeneousIdeal_boundedIdeal hB hVar hId hI hV hPt hGr hIclInv hTo hOf hC hAC hF1 F Fh O' J φ' hφ hlink hFp hsc hO hOnto hπ hLF hJ
        hJinv hJcos hpreOO hIdl0)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
