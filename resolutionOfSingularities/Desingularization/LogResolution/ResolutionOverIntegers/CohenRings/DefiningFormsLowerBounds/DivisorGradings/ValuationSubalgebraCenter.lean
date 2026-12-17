import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ W : Subalgebra k K, (∀ z : K, z ∈ W ∨ z⁻¹ ∈ W) ∧ Dominates W O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let W : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨W, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem unitBallSubalgebra_dominates_of_center (hCy : UntiltFieldIsValued V) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t) {R : Subalgebra k K}
    (hc : IsCenter P R) :
    R ≤ unitBallSubalgebra hCy P ∧ nonUnitsIn R ⊆ nonUnitsIn (unitBallSubalgebra hCy P) := by
  refine ⟨fun x hx => ⟨hc.1 hx, ((hc.2 x hx).1)⟩, ?_⟩
  rintro f ⟨hfR, hfn⟩
  have hlt : P.seminorm f < 1 := ((hc.2 f hfR).2).2 hfn
  refine ⟨⟨hc.1 hfR, hlt.le⟩, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  have hfi' : f⁻¹ ∈ P.R ∧ P.seminorm f⁻¹ ≤ 1 := hfi
  have h := valuation_mul hCy P (hc.1 hfR) hfi'.1
  rw [mul_inv_cancel₀ hf0, valuation_one hCy P] at h
  nlinarith [valuation_nonneg P f, valuation_nonneg P f⁻¹, hfi'.2]

theorem isCenter_unique (hCy : UntiltFieldIsValued V) {U : PointSpace k K} (hVar : IsNormalVariety U)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K t)
    {R1 R2 : Subalgebra k K} (h1 : R1 ∈ U) (h2 : R2 ∈ U) (hc1 : IsCenter P R1)
    (hc2 : IsCenter P R2) : R1 = R2 := by
  obtain ⟨W, hW, hd⟩ := exists_valuationSubalgebra_dominates (unitBallSubalgebra hCy P)
  have d1 := unitBallSubalgebra_dominates_of_center hCy P hc1
  have d2 := unitBallSubalgebra_dominates_of_center hCy P hc2
  exact hVar.2 R1 h1 R2 h2 W hW ⟨d1.1.trans hd.1, d1.2.trans hd.2⟩
    ⟨d2.1.trans hd.1, d2.2.trans hd.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
