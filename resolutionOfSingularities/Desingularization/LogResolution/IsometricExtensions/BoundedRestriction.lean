import Desingularization.LogResolution.IsometricExtensions.BoundedFrobeniusDecomposition
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def restrictBounded (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) where
  toFun f := liftBounded (T f.1) (hTb f.1 f.2)
  map_one' := eq_of_map_boundedSubtype_eq (by rw [map_boundedSubtype_liftBounded, map_one]; show T 1 = 1; exact map_one T)
  map_mul' f g := eq_of_map_boundedSubtype_eq (by
    rw [map_boundedSubtype_liftBounded, map_mul, map_boundedSubtype_liftBounded, map_boundedSubtype_liftBounded]; show T (f.1 * g.1) = _; exact map_mul T f.1 g.1)
  map_zero' := eq_of_map_boundedSubtype_eq (by rw [map_boundedSubtype_liftBounded, map_zero]; show T 0 = 0; exact map_zero T)
  map_add' f g := eq_of_map_boundedSubtype_eq (by
    rw [map_boundedSubtype_liftBounded, map_add, map_boundedSubtype_liftBounded, map_boundedSubtype_liftBounded]; show T (f.1 + g.1) = _; exact map_add T f.1 g.1)

lemma coeff_restrictBounded (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    ((coeff K (restrictBounded T hTb f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = coeff K (T f.1) := rfl

theorem coeff_apply_ringHom_eq_of_fixes_coords (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hT : IsTaylorExpansionInCoords β T)
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (S : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (hSβ : ∀ m, S ⟨β m, hb m⟩ = ⟨β m, hb m⟩) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    coeff K (T (S f).1) = (S ⟨coeff K (T f.1), hTb _ f.2 K⟩).1 := by
  haveI := charP_boundedSeries (j := j) (P := P) (p := p)
  have hc0 : ∀ h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, constantCoeff (restrictBounded T hTb h) = h := fun h => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_restrictBounded, coeff_zero_eq_constantCoeff_apply, hT.1]
  have hTOβ : ∀ m, restrictBounded T hTb ⟨β m, hb m⟩ = C ⟨β m, hb m⟩ + X m := fun m => eq_of_map_boundedSubtype_eq (by
    rw [map_add, map_C, map_X]
    show map (boundedSubtype j P) (liftBounded (T (β m)) _) = _
    rw [map_boundedSubtype_liftBounded, hT.2]; rfl)
  have hdet : IsUnit (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det := by
    have hbj : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := ⟨_, hJ.2⟩
    have hv : boundedSubtype j P (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det =
        Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
      rw [RingHom.map_det]; congr 1
    have : (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).det =
        ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β, hbj⟩ := Subtype.ext hv
    rw [this]; exact isUnit_boundedSeries_of_hasConstantNorm hJ hbj
  have hΦ := ringHom_ext_of_isUnit_det_of_map_eq (p := p) (boundedX j P) (fun m => ⟨β m, hb m⟩)
    (Matrix.of fun m i => (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i (β m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P))
    (fun N f => ⟨_, isEvalWithPowCoeffs_frobeniusDecompositionBounded N f⟩)
    (fun N m => ⟨_, isEvalWithPowCoeffs_frobeniusDecompositionBounded (N + 1) ⟨β m, hb m⟩, fun i => by rw [Matrix.of_apply]; exact boundedFormalPartialDeriv_eq_aeval_pderiv N (hb m) i⟩)
    ((restrictBounded T hTb).comp S) ((MvPowerSeries.map S).comp (restrictBounded T hTb))
    (fun f => by
      simp only [RingHom.comp_apply]
      rw [constantCoeff_map, hc0, hc0])
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [hSβ, hTOβ, map_add, map_C, map_X, hSβ])
    (by simp only [RingHom.comp_apply]; rw [hc0]; exact hdet.map S)
  have := congrArg (fun Φ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =>
    ((coeff K (Φ f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) hΦ
  simp only [RingHom.comp_apply, coeff_map] at this
  rw [coeff_restrictBounded] at this
  exact this

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition
