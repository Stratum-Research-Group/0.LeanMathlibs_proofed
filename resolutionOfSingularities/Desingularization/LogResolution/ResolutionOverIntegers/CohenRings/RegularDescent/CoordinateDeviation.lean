import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogCoordinateFactor
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

noncomputable def coordDeviation (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (i : Fin n) : MvPowerSeries (Fin n') (WittVector p O) :=
  if i ∈ C.xs then logCoordFactor C C' L j' J' i - 1
  else J' (L.Φ (C.coord i)) - algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i)))

theorem constantCoeff_coordDeviation (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C')
    (j' : S' →+* WittVector p O) (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (hJ' : IsFormalExpansionMap C' j' J') (i : Fin n) : constantCoeff (coordDeviation C C' L j' J' i) = 0 := by
  rw [coordDeviation]
  split_ifs
  · rw [map_sub, constantCoeff_logCoordFactor C C' L j' J' hJ', map_one, sub_self]
  · rw [map_sub, hJ'.1, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, constantCoeff_C, sub_self]

theorem formalExpansion_toRingHom_coord_eq_add_coordDeviation (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (hJ' : IsFormalExpansionMap C' j' J') (i : Fin n) :
    J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * coordDeviation C C' L j' J' i := by
  rw [coordDeviation, StrictLogChart.logFactor]
  split_ifs with hi
  · rw [formalExpansion_toRingHom_coord_eq_mul_logCoordFactor C C' L j' J' hJ' i hi]
    ring
  · rw [map_one, map_one, map_one]
    ring

theorem subst_coordDeviation_eq_formalExpansion_toRingHom (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' : S' →+* WittVector p O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hJ' : IsFormalExpansionMap C' j' J') (hJ : IsFormalExpansionMap C (j'.comp L.Φ) J) (s : S) :
    subst (coordDeviation C C' L j' J') (J s) = J' (L.Φ s) := by
  have hE := constantCoeff_coordDeviation C C' L j' J' hJ'
  have ha : HasSubst (coordDeviation C C' L j' J') := hasSubst_of_constantCoeff_zero hE
  have key : (substAlgHom ha).toRingHom.comp J = J'.comp L.Φ := by
    refine ringHom_ext_mvPowerSeries_of_coord C _ _ (fun i => ?_) (fun x => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hJ.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom,
        subst_X ha, formalExpansion_toRingHom_coord_eq_add_coordDeviation C C' L j' J' hJ' i]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hE, hJ.1, hJ'.1]
      rfl
  have := RingHom.congr_fun key s
  simpa [coe_substAlgHom] using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem logLiftFormalExpansionFunctorial (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLiftFormalExpansionFunctorial V n n' S S' := by
  intro C C' L j' τ' J' J hL hJ' hJ
  exact ⟨UntiltNormEstimates.exists_isLift_comp_toRingHom V C C' L j' τ' hL, UntiltNormEstimates.coordDeviation C C' L j' J', UntiltNormEstimates.constantCoeff_coordDeviation C C' L j' J' hJ',
    UntiltNormEstimates.formalExpansion_toRingHom_coord_eq_add_coordDeviation C C' L j' J' hJ', UntiltNormEstimates.subst_coordDeviation_eq_formalExpansion_toRingHom C C' L j' J' J hJ' hJ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
