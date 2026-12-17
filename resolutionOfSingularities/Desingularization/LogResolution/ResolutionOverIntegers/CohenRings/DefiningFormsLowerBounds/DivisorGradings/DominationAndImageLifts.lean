import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealLiftTopology
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (imageIdeal)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ne mt : ℕ} {s : Fin ne → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem le_of_mem_spec (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) {L : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L]
    {A R : Subalgebra Λ L} (h : R ∈ spec A) : A ≤ R :=
  ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).spec_iff.1 h).2.1

theorem dominates_trans {L : Type u} [Field L] [Algebra Λ L] {A B C : Subalgebra Λ L} (h1 : Dominates C B)
    (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_lift_mem_spec_of_image_le (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (e : ClosedEmbedding F FY) {AY : Subalgebra Λ KY}
    (hAY : spec AY ⊆ FY.X) (hAη : AY ≤ e.η) {R' : Subalgebra Λ K} (hR' : R' ∈ F.X) (hle' : imageSubalgebra e AY ≤ R') :
    ∃ RY ∈ spec AY, RY ≤ e.η ∧ imageSubalgebra e RY = R' := by
  have hwl : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem F.var hR'
  have hSl := isLocalSubalgebra_liftSubalgebra e hwl
  have hAS : AY ≤ liftSubalgebra e R' := fun a ha =>
    (mem_liftSubalgebra e).2 ⟨⟨a, hAη ha⟩, hle' (residueMap_mem_imageSubalgebra e _ ha), rfl⟩
  obtain ⟨RY, ⟨hRYA, hdom⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).centre hSl hAS
  have hRYX : RY ∈ FY.X := hAY hRYA
  have hle : RY ≤ e.η := hdom.1.trans (liftSubalgebra_le_genericLocalRing e _)
  have hRYl : IsLocalSubalgebra RY := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).spec_iff.1 hRYA).1
  have key : ∀ x : e.η, (x : KY) ∈ RY → IsUnitIn R' (e.ρ x) → IsUnitIn RY (x : KY) := by
    intro x hx hu
    by_contra hn
    exact (hdom.2 ⟨hx, hn⟩).2 (isUnitIn_liftSubalgebra e hu)
  refine ⟨RY, hRYA, hle, ?_⟩
  have hmem : imageSubalgebra e RY ∈ F.X := (e.pts _).2 ⟨RY, hRYX, hle, rfl⟩
  obtain ⟨O, hO, hd⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).val_ex hwl
  have hd1 : Dominates R' (imageSubalgebra e RY) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
      exact residueMap_mem_of_mem_liftSubalgebra e (hdom.1 hx)
    · obtain ⟨hy, hnu⟩ := hy
      obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
      exact ⟨residueMap_mem_of_mem_liftSubalgebra e (hdom.1 hx), fun hu => hnu ((isUnitIn_imageSubalgebra_iff e hle hRYl x hx).2 (key x hx hu))⟩
  exact F.var.2 _ hmem _ hR' O hO (dominates_trans hd hd1) hd

theorem image_fg (e : ClosedEmbedding F FY) {AY : Subalgebra Λ KY} (hfg : AY.FG) (hAη : AY ≤ e.η) :
    (imageSubalgebra e AY).FG := by
  have h1 : (AY.comap e.η.val).map e.η.val = AY := by
    rw [Subalgebra.map_comap_eq]
    exact inf_eq_left.2 (fun x hx => ⟨⟨x, hAη hx⟩, rfl⟩)
  have h2 : (AY.comap e.η.val).FG :=
    Subalgebra.fg_of_fg_map _ e.η.val Subtype.val_injective (by rw [h1]; exact hfg)
  exact h2.map e.ρ

theorem spanIn_subset {L : Type u} [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {T : Set L} (hT : T ⊆ R) :
    spanIn R T ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
