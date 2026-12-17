import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ : Type u} [CommRing Λ] {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀]
  [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem eqOfDominatedByLocalRing : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.EqOfDominatedByLocalRing (Vp := Vp) (F₀ := F₀) (N := N) (X' := X') (V := V) := by
  intro hStd _ _ _ _ R hR R'' hR'' B hB d d'
  obtain ⟨W, hW, hVW⟩ := hStd.2.2.2
  let L : LocalSubring KV := ⟨B.toSubring⟩
  obtain ⟨Bv, hle, hloc⟩ := L.exists_le_valuationSubring
  let Ov : Subalgebra Λ KV := { Bv.toSubring with algebraMap_mem' := fun r => hle (B.algebraMap_mem r) }
  have dO : Dominates Ov B := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : Bv.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated Λ KV l X'.F W hW R (hVW.1 hR) R'' (hVW.1 hR'') Ov (fun x => Bv.mem_or_inv_mem x)
    ⟨d.1.trans dO.1, d.2.trans dO.2⟩ ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift
