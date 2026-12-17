import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedComponentNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ValuationSubalgebraOfSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ValuationSubalgebraOfIdealNorm

universe u

theorem componentBoundExtendsFromTopPoints_of_valuativeCriterion (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hT : ValuativeCriterion k) :
    ComponentBoundExtendsFromTopPoints k := by
  intro K _ _ _ jj F J hJ _hcos Ach L fl hA _hAinv hAX hfl _hsum hyp w hw l hl
  obtain ⟨SJ, hSJf, hSJA, ⟨g0, hg0S, hg0⟩, hgen⟩ := hJ Ach hA hAX
  have hpi : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgenπ⟩ := F.idl Ach hA hAX
    rw [hgenπ ⊤ (hB.top hA.2.1)]
    have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k K) S)
      (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k K)) (Submodule.subset_span hfS)
    simpa [spanIn, Subalgebra.smul_def, hf0] using h
  obtain ⟨-, -, R, ⟨hR, hZ⟩, hcw⟩ := hw
  have hxR : fl l ∈ R := VarietyProperties.le_of_mem_spec hR (hfl l hl).1
  have hicl : fl l ∈ idealIntegralClosure R (J R) := by
    rw [hgen R hR, hC.span.2.1]
    refine (hT.test ⟨Ach, hA, hR⟩ hSJf ⟨g0, hg0S, hg0⟩).2 ?_
    intro w' hw' hcw'
    have htube : w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube, EquivariantBoundaryVariety.tube, Set.mem_ofPred_eq]
      refine ⟨by rw [hw']; exact hV.top F.var, by rw [hw']; exact hpi, R, ⟨hR, hZ⟩, hcw'⟩
    have h1 := hyp w' hw' htube l hl
    have hne : hSJf.toFinset.Nonempty := ⟨g0, hSJf.mem_toFinset.2 hg0S⟩
    obtain ⟨g', hg'mem, hg'eq⟩ := Finset.exists_mem_eq_sup' hne w'.v
    refine ⟨g', hSJf.mem_toFinset.1 hg'mem, h1.trans ?_⟩
    rw [← hg'eq]
    exact idealNorm_le_of_spanIn hB hV F.var (fun R hR => hR) hw' (hAX hR) hcw' (hgen R hR)
      ((w'.nonneg g0).trans (Finset.le_sup' w'.v (hSJf.mem_toFinset.2 hg0S)))
      (fun g2 hg2 => Finset.le_sup' w'.v (hSJf.mem_toFinset.2 hg2))
  have hWo : IsOpenSubspace F.X F.X := ⟨le_rfl, fun R hR => hV.pt F.var hR⟩
  have hJR : ∀ R ∈ F.X, J R ⊆ R := fun R hR => (hI.at_pt hWo hJ hR).1
  have hbdd : BddAbove {t | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f} := ⟨1, by
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (hc.2 f (hJR R hR hf)).1⟩
  have hM0 : 0 ≤ idealNorm F.X J w :=
    Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  exact hC.norm hcw (fun g hg => hcw.1 (hJR R (hAX hR) hg)) (hcw.1 hxR) hicl hM0
    (fun g hg => le_csSup hbdd ⟨R, hAX hR, hcw, g, hg, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
