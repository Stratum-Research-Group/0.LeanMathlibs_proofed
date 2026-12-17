import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AdmissibleIdealOnToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentMonomialGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.mem_of_forall_boundaryTube_toFun_le_one (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hVT : ValuativeCriterion k) (c : ZariskiChart p F₀.π F₀.X)
    {A : Subalgebra k K'} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hcA : mapToExtensionField (K' := K') c.A ≤ A) (hAX : spec A ⊆ X'.F.X)
    {f : K'} {K₀ : ℕ} (hfA : f * chartBoundaryGenerator (K' := K') c ^ K₀ ∈ A)
    (hval : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec A), w.v f ≤ 1) : f ∈ A := by
  have hq : chartBoundaryGenerator (K' := K') c ∈ A := chartBoundaryGenerator_mem_of_le c hcA
  have htop : (⊤ : Subalgebra k K') ∈ X'.F.X := VarietyProperties.top_mem_of_isNormalVariety hB X'.F.var
  have h1top : (1 : K') ∈ X'.F.π ⊤ := StratumLocalization.one_mem_idealSheaf_top X'.F.var X'.F.idl htop
  rw [hB.mem_local]
  intro R hR
  rw [hVT.mem ⟨A, hA, hR⟩]
  intro w hwtop hwc
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have hq1 : w.v (chartBoundaryGenerator (K' := K') c) ≤ 1 := (hwc.2 _ (hAR hq)).1
  have hfq1 : w.v (f * chartBoundaryGenerator (K' := K') c ^ K₀) ≤ 1 := (hwc.2 _ (hAR hfA)).1
  have hmem : ∀ x : K', x ∈ w.R := fun x => by rw [hwtop]; exact Algebra.mem_top
  rw [w.mul _ (hmem _) _ (hmem _), toFun_pow_of_mem w (hmem _)] at hfq1
  rcases lt_or_eq_of_le hq1 with hlt | heq
  · have htube : w ∈ X'.F.tube (spec A) := ⟨by rw [hwtop]; exact htop, by rw [hwtop]; exact h1top, R, hR, hwc⟩
    exact hval w ⟨htube, by rw [idealNorm_boundaryIdeal_eq_toFun_chartBoundaryGenerator hB hPt c hcA hAX htube]; exact hlt⟩
  · rw [heq, one_pow, mul_one] at hfq1
    exact hfq1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.pow_mul_mem_piece {j : ℕ} (G : TorusGrading k K' j) {f h : K'} {a b : Fin j → ℤ} (hf : f ∈ G.pc a) (hh : h ∈ G.pc b) :
    ∀ n : ℕ, f ^ n * h ∈ G.pc (n • a + b)
  | 0 => by simpa using hh
  | n + 1 => by
    have := G.mul _ _ _ _ hf (pow_mul_mem_piece G hf hh n)
    rw [pow_succ, mul_comm (f ^ n) f, mul_assoc, succ_nsmul, add_comm (n • a) a, add_assoc]
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.spanIn_range_isUnitIn_mul {R : Subalgebra k K'} {r : ℕ} (u h : Fin r → K') (hu : ∀ i, IsUnitIn R (u i)) :
    spanIn R (Set.range fun i => u i * h i) = spanIn R (Set.range h) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem (Submodule.span R (Set.range h)) (⟨u i, (hu i).1⟩ : R)
      (Submodule.subset_span ⟨i, rfl⟩)
    rwa [Subalgebra.smul_def] at this
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem (Submodule.span R (Set.range fun i => u i * h i)) (⟨(u i)⁻¹, (hu i).2.2⟩ : R)
      (Submodule.subset_span ⟨i, rfl⟩)
    rw [Subalgebra.smul_def] at this
    change (u i)⁻¹ * (u i * h i) ∈ _ at this
    rwa [← mul_assoc, inv_mul_cancel₀ (hu i).2.1, one_mul] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
