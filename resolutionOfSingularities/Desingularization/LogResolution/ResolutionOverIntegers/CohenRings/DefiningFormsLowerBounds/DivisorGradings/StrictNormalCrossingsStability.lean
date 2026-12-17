import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousBasicOpenNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RegularLocalizationAtHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousPart
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity 
open scoped BigOperators
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.sncStable_of_gradedFiber_isRegular (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ]
    (hQuotRegular : QuotientByHomogeneousPartIsRegular Λ) : StrictNormalCrossingsOfHomogeneousPart Λ := by
  intro K _ _ _ n G B π S hBfg hBfrac hBinv hSfin hgen hShom q q0 hq hq0 hle hhom hsum hsnc
  classical
  haveI := hq
  haveI := hq0
  haveI : IsNoetherianRing B :=
    have : Algebra.FiniteType Λ B := (Subalgebra.fg_iff_finiteType _).1 hBfg
    Algebra.FiniteType.isNoetherianRing Λ _
  haveI := isLocalRing_localizationAt q0
  haveI := isNoetherianRing_localizationAt q0
  haveI := isLocalRing_localizationAt q
  haveI := isNoetherianRing_localizationAt q
  have hπ0 : π (localizationAt B q0) = spanIn (localizationAt B q0) S := hgen.2 _ ⟨q0, hq0, rfl⟩
  have hπ0sub : π (localizationAt B q0) ⊆ localizationAt B q0 := by
    rw [hπ0]; exact spanIn_subset (hgen.1.trans (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt B q0))
  obtain ⟨hreg0, s, x0, α, hx0, hα, hπx0⟩ := exists_monomial_generator_of_isStrictNormalCrossingsPrincipal π (localizationAt B q0) hπ0sub hsnc
  haveI := hreg0
  obtain ⟨hp, -⟩ := prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x0 hx0
  set X0 : localizationAt B q0 := ∏ l, x0 l ^ α l with hX0def
  have hX0 : X0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hp l).ne_zero
  let T : Set (localizationAt B q0) := {r | (r : K) ∈ S}
  have hTS : Subtype.val '' T = S := by
    ext f
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hf; exact ⟨⟨f, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt B q0 (hgen.1 hf)⟩, hf, rfl⟩
  have hTspan : Ideal.span T = Ideal.span {X0} := by
    ext r
    rw [mem_ideal_span_iff_mem_spanIn, mem_ideal_span_iff_mem_spanIn, Set.image_singleton, hTS, ← hπ0, hπx0]
  obtain ⟨g0, hg0T, u, hu, hgu⟩ := exists_mem_eq_unit_mul_of_span_eq_span_singleton T hX0 hTspan
  let g : B := ⟨g0, hgen.1 hg0T⟩
  have hgincl : toLocalization B q0 g = u * X0 := Subtype.ext (by rw [coe_toLocalization]; exact congrArg Subtype.val hgu)
  choose tt htG v hv htv using fun i => exists_isHomogeneous_eq_unit_mul_of_eq_unit_mul_prod_pow G hBinv x0 hx0 α hα g (hShom _ hg0T) u hu hgincl i
  have hxt : IsPartOfRegularSystemOfParameters (fun i => toLocalization B q0 (tt i)) := isPartOfRegularSystemOfParameters_of_eq_unit_mul hx0 v hv htv
  have hfib := hQuotRegular K n G B hBfg hBfrac hBinv q q0 hq hq0 hle hhom hsum
  obtain ⟨hreg, hxR⟩ := isRegularLocalRing_localizationAt_of_homogeneous_le G hBinv hle hhom hsum hfib tt htG hxt
  haveI := hreg
  let X : K := ∏ l, (tt l : K) ^ α l
  have hXhom : IsHomogeneous G X := isHomogeneous_prod_pow G _ htG α
  have hx0e : ∀ l, x0 l = ↑((hv l).unit⁻¹) * toLocalization B q0 (tt l) := fun l => by
    rw [htv l, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  let Uu : (localizationAt B q0)ˣ := ∏ l, (hv l).unit⁻¹ ^ α l
  have hX0eq : X0 = (Uu : localizationAt B q0) * ∏ l, toLocalization B q0 (tt l) ^ α l := by
    rw [hX0def]
    simp only [hx0e, mul_pow, Finset.prod_mul_distrib, Uu, Units.coe_prod, Units.val_pow_eq_pow_val]
  have hπX0 : π (localizationAt B q0) = spanIn (localizationAt B q0) {X} := by
    rw [hπx0]
    have e : ((X0 : localizationAt B q0) : K) = ((Uu : localizationAt B q0) : K) * X := by
      rw [hX0eq]; push_cast; rfl
    rw [e, spanIn_singleton_unit_mul ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit _).2 Uu.isUnit)]
  have hπR : π (localizationAt B q) = spanIn (localizationAt B q) S := hgen.2 _ ⟨q, hq, rfl⟩
  let sS := hSfin.toFinset
  let eS : Fin sS.card → K := fun j => (sS.equivFin.symm j : K)
  have heS : Set.range eS = S := by
    ext f
    constructor
    · rintro ⟨j, rfl⟩
      have := (sS.equivFin.symm j).2
      rwa [Set.Finite.mem_toFinset] at this
    · intro hf
      have hf' : f ∈ sS := by rw [Set.Finite.mem_toFinset]; exact hf
      exact ⟨sS.equivFin ⟨f, hf'⟩, by simp [eS]⟩
  have hSeS : ∀ j, IsHomogeneous G (eS j) := fun j => hShom _ (heS ▸ ⟨j, rfl⟩)
  choose δS hδS using hSeS
  obtain ⟨lX, hlX⟩ := hXhom
  have h1 : spanIn (localizationAt B q) S ⊆ spanIn (localizationAt B q) {X} := by
    show (Submodule.span (localizationAt B q) S : Set K) ⊆ Submodule.span (localizationAt B q) {X}
    refine Submodule.span_le.2 fun f hf => ?_
    obtain ⟨lf, hlf⟩ := hShom f hf
    have hf0 : f ∈ spanIn (localizationAt B q0) (Set.range fun _ : Fin 1 => X) := by
      rw [Set.range_const, ← hπX0, hπ0]
      exact Submodule.subset_span hf
    have := mem_spanIn_localizationAt_of_mem_piece G hBinv hq0 hhom (fun _ : Fin 1 => X) (fun _ => lX) (fun _ => hlX) hlf hf0
    rwa [Set.range_const] at this
  have h2 : spanIn (localizationAt B q) {X} ⊆ spanIn (localizationAt B q) S := by
    show (Submodule.span (localizationAt B q) {X} : Set K) ⊆ Submodule.span (localizationAt B q) S
    refine Submodule.span_le.2 fun f hf => ?_
    rw [Set.mem_singleton_iff] at hf
    subst hf
    have hX0' : X ∈ spanIn (localizationAt B q0) (Set.range eS) := by
      rw [heS, ← hπ0, hπX0]
      exact Submodule.subset_span rfl
    have := mem_spanIn_localizationAt_of_mem_piece G hBinv hq0 hhom eS δS hδS hlX hX0'
    rwa [heS] at this
  have hπR' : π (localizationAt B q) = spanIn (localizationAt B q) {((∏ l, toLocalization B q (tt l) ^ α l : localizationAt B q) : K)} := by
    have e : ((∏ l, toLocalization B q (tt l) ^ α l : localizationAt B q) : K) = X := by push_cast; rfl
    rw [e, hπR]
    exact Set.Subset.antisymm h1 h2
  exact isStrictNormalCrossingsPrincipal_of_regular_monomial π (localizationAt B q) s (fun i => toLocalization B q (tt i)) α hxR hα hπR'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
