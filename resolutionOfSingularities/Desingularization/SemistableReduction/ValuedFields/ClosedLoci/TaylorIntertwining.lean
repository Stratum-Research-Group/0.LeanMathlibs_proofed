import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedSeriesComparison
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def TargetRing (T : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j) (GlobalFrames.series j P))
    (hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f))) :
    bounded (Fin j) P →+* MvPowerSeries (Fin j) (bounded (Fin j) P) where
  toFun f := liftRing (T f.1) (hTb f.1 f.2)
  map_one' := map_toSeries_injective (by rw [map_liftValuationRing, map_one]; show T 1 = 1; exact map_one T)
  map_mul' f g := map_toSeries_injective (by
    rw [map_liftValuationRing, map_mul, map_liftValuationRing, map_liftValuationRing]; show T (f.1 * g.1) = _; exact map_mul T f.1 g.1)
  map_zero' := map_toSeries_injective (by rw [map_liftValuationRing, map_zero]; show T 0 = 0; exact map_zero T)
  map_add' f g := map_toSeries_injective (by
    rw [map_liftValuationRing, map_add, map_liftValuationRing, map_liftValuationRing]; show T (f.1 + g.1) = _; exact map_add T f.1 g.1)

lemma coeff_taylor_valuationRing (T : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j) (GlobalFrames.series j P))
    (hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f))) (f : bounded (Fin j) P) (K : Fin j →₀ ℕ) :
    ((coeff K (TargetRing T hTb f) : bounded (Fin j) P) : GlobalFrames.series j P) = coeff K (T f.1) := rfl

theorem intertwines (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (β : Fin j → GlobalFrames.series j P) (hb : ∀ m, IsBounded (β m)) (hJ : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β))
    (T : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j) (GlobalFrames.series j P)) (hT : IsBoundedTaylorSeries β T)
    (hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f))) (S : bounded (Fin j) P →+* bounded (Fin j) P)
    (hSβ : ∀ m, S ⟨β m, hb m⟩ = ⟨β m, hb m⟩) (f : bounded (Fin j) P) (K : Fin j →₀ ℕ) :
    coeff K (T (S f).1) = (S ⟨coeff K (T f.1), hTb _ f.2 K⟩).1 := by
  haveI := charP_boundedSeries (j := j) (P := P) (p := p)
  have hc0 : ∀ h : bounded (Fin j) P, constantCoeff (TargetRing T hTb h) = h := fun h => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor_valuationRing, coeff_zero_eq_constantCoeff_apply, hT.1]
  have hTOβ : ∀ m, TargetRing T hTb ⟨β m, hb m⟩ = C ⟨β m, hb m⟩ + X m := fun m => map_toSeries_injective (by
    rw [map_add, map_C, map_X]
    show map (ringValuation j P) (liftRing (T (β m)) _) = _
    rw [map_liftValuationRing, hT.2]; rfl)
  have hdet : IsUnit (Matrix.of fun m i => (⟨pairing i (β m), isBounded_pderiv (hb m) i⟩ : bounded (Fin j) P)).det := by
    have hbj : IsBounded (GlobalFrames.jacobian β) := ⟨_, hJ.2⟩
    have hv : ringValuation j P (Matrix.of fun m i => (⟨pairing i (β m), isBounded_pderiv (hb m) i⟩ : bounded (Fin j) P)).det =
        GlobalFrames.jacobian β := by
      rw [RingHom.map_det]; congr 1
    have : (Matrix.of fun m i => (⟨pairing i (β m), isBounded_pderiv (hb m) i⟩ : bounded (Fin j) P)).det =
        ⟨GlobalFrames.jacobian β, hbj⟩ := Subtype.ext hv
    rw [this]; exact isUnit_of_isBounded hJ hbj
  have hΦ := exists_unique_lift (p := p) (ringVariable j P) (fun m => ⟨β m, hb m⟩)
    (Matrix.of fun m i => (⟨pairing i (β m), isBounded_pderiv (hb m) i⟩ : bounded (Fin j) P))
    (fun N f => ⟨_, quotientDecomposition_valuationRing N f⟩)
    (fun N m => ⟨_, quotientDecomposition_valuationRing (N + 1) ⟨β m, hb m⟩, fun i => by rw [Matrix.of_apply]; exact derivation_valuationRing N (hb m) i⟩)
    ((TargetRing T hTb).comp S) ((MvPowerSeries.map S).comp (TargetRing T hTb))
    (fun f => by
      simp only [RingHom.comp_apply]
      rw [constantCoeff_map, hc0, hc0])
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [hSβ, hTOβ, map_add, map_C, map_X, hSβ])
    (by simp only [RingHom.comp_apply]; rw [hc0]; exact hdet.map S)
  have := congrArg (fun Φ : bounded (Fin j) P →+* MvPowerSeries (Fin j) (bounded (Fin j) P) =>
    ((coeff K (Φ f) : bounded (Fin j) P) : GlobalFrames.series j P)) hΦ
  simp only [RingHom.comp_apply, coeff_map] at this
  rw [coeff_taylor_valuationRing] at this
  exact this

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood
