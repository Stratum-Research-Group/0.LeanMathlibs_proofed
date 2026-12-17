import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BlowupModelResidueCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

universe u

section
variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable def removeLogCoords (C : LogChart n S) (U : Finset (Fin n)) : LogChart n S where
  xs := C.xs \ U
  τ := C.τ
  etale := C.etale
  eft := C.eft
  α := fun i => if i ∈ U then 0 else C.α i
  α_pos := fun i hi => by
    rw [Finset.mem_sdiff] at hi
    rw [if_neg hi.2]; exact C.α_pos i hi.1
  α_zero := fun i hi => by
    split_ifs with h
    · rfl
    · exact C.α_zero i (fun hx => hi (Finset.mem_sdiff.2 ⟨hx, h⟩))
  g := (∏ i ∈ U, C.coord i ^ C.α i) * C.g

theorem removeLogCoords_coord (C : LogChart n S) (U : Finset (Fin n)) (i : Fin n) : (removeLogCoords C U).coord i = C.coord i := rfl

theorem removeLogCoords_logCoords (C : LogChart n S) (U : Finset (Fin n)) : (removeLogCoords C U).xs = C.xs \ U := rfl

theorem prod_coord_pow_exponent_eq_removeLogCoords_mul (C : LogChart n S) (U : Finset (Fin n)) :
    (∏ i, C.coord i ^ C.α i) = (∏ i, (removeLogCoords C U).coord i ^ (removeLogCoords C U).α i) * ∏ i ∈ U, C.coord i ^ C.α i := by
  have e : ∏ i ∈ U, C.coord i ^ C.α i = ∏ i, if i ∈ U then C.coord i ^ C.α i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  show C.coord i ^ C.α i = C.coord i ^ (if i ∈ U then 0 else C.α i) * (if i ∈ U then C.coord i ^ C.α i else 1)
  split_ifs <;> simp

theorem removeLogCoords_equation (p : ℕ) (C : LogChart n S) (U : Finset (Fin n)) : (removeLogCoords C U).equation p = C.equation p := by
  unfold LogChart.equation
  rw [prod_coord_pow_exponent_eq_removeLogCoords_mul C U]
  show (p : S) - (∏ i, (removeLogCoords C U).coord i ^ (removeLogCoords C U).α i) * ((∏ i ∈ U, C.coord i ^ C.α i) * C.g) = _
  ring

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {π : IdealSheaf k K} {V : PointSpace k K}

noncomputable def localizationAwayChart (c : BoundaryZariskiChart p π V) (h : c.S) (h0 : ((c.σ h : c.A) : K) ≠ 0) (Ud : Finset (Fin c.n))
    (hUd : ∀ R' ∈ spec c.A, IsUnitIn R' ((c.σ h : c.A) : K) → ∀ i ∈ Ud, IsUnitIn R' ((c.σ (c.C.coord i) : c.A) : K)) :
    BoundaryZariskiChart p π V where
  n := c.n
  S := Localization.Away h
  C := removeLogCoords (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart c.C (algebraMap c.S _) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.formallyEtale_algebraMap_localizationAway h)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.essFiniteType_algebraMap_localizationAway h)) Ud
  A := adjoinInv c.A ((c.σ h : c.A) : K)
  chart := (isNormalAffineChart_adjoinInv_and_spec_eq c.chart (c.σ h).2 h0).1
  sub := fun R' hR' => c.sub (by rw [(isNormalAffineChart_adjoinInv_and_spec_eq c.chart (c.σ h).2 h0).2] at hR'; exact hR'.1)
  σ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift c.σ h h0
  surj := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_surjective c.σ h h0 c.surj
  ker := by
    rw [removeLogCoords_equation, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart_equation]
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.ker_localizationAwayLift c.σ h h0 _ c.ker
  pi := by
    intro R' hR'
    rw [(isNormalAffineChart_adjoinInv_and_spec_eq c.chart (c.σ h).2 h0).2] at hR'
    obtain ⟨h1, hu⟩ := hR'
    rw [c.pi R' h1]
    have e : (∏ i, (removeLogCoords (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart c.C (algebraMap c.S (Localization.Away h))
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.formallyEtale_algebraMap_localizationAway h) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.essFiniteType_algebraMap_localizationAway h)) Ud).coord i ^
        (removeLogCoords (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mapLogChart c.C (algebraMap c.S (Localization.Away h))
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.formallyEtale_algebraMap_localizationAway h) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.essFiniteType_algebraMap_localizationAway h)) Ud).α i) =
        algebraMap c.S (Localization.Away h) (∏ i, (removeLogCoords c.C Ud).coord i ^ (removeLogCoords c.C Ud).α i) := by
      rw [map_prod]; simp only [map_pow]; rfl
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_algebraMap, prod_coord_pow_exponent_eq_removeLogCoords_mul c.C Ud, map_mul, MulMemClass.coe_mul, mul_comm,
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation.spanIn_singleton_mul_of_isUnitIn]
    simp only [map_prod, map_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_prod _ _ fun i hi => isUnitIn_pow (hUd R' h1 hu i hi) _

theorem localizationAwayChart_subalgebra (c : BoundaryZariskiChart p π V) (h : c.S) (h0 : ((c.σ h : c.A) : K) ≠ 0) (Ud : Finset (Fin c.n)) (hUd) :
    (localizationAwayChart c h h0 Ud hUd).A = adjoinInv c.A ((c.σ h : c.A) : K) := rfl

theorem localizationAwayChart_coord (c : BoundaryZariskiChart p π V) (h : c.S) (h0 : ((c.σ h : c.A) : K) ≠ 0) (Ud : Finset (Fin c.n)) (hUd)
    (i : Fin c.n) : (localizationAwayChart c h h0 Ud hUd).C.coord i = algebraMap c.S (Localization.Away h) (c.C.coord i) := rfl

theorem localizationAwayChart_logCoords (c : BoundaryZariskiChart p π V) (h : c.S) (h0 : ((c.σ h : c.A) : K) ≠ 0) (Ud : Finset (Fin c.n)) (hUd) :
    (localizationAwayChart c h h0 Ud hUd).C.xs = c.C.xs \ Ud := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval
