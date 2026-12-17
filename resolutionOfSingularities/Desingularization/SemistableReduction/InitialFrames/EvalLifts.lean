import Desingularization.SemistableReduction.InitialFrames.UnitBallReduction
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma exists_map_subtype_eq_of_norm_coeff_le_one {p : MvPolynomial (Fin m) F} (hp : ∀ I, ‖p.coeff I‖ ≤ 1) :
    ∃ pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p := by
  classical
  refine ⟨∑ I ∈ p.support, MvPolynomial.monomial I ⟨p.coeff I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hp I)⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  conv_rhs => rw [p.as_sum]
  rfl

noncomputable def evalLifts (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) :
    MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) :=
  MvPolynomial.eval₂Hom C (fun l => liftValuationRing (τ l))

lemma mapSubtype_evalLifts {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    mapSubtype F m (evalLifts τ pO) = MvPolynomial.aeval τ (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO) := by
  show ((mapSubtype F m).comp (evalLifts τ)) pO =
    ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype)) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLifts, map_C]; rfl
  · simp [evalLifts, mapSubtype_liftValuationRing (hτ i)]

lemma map_residueHom_evalLifts {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} {w : Fin m → MvPolynomial (Fin m) (UnitBallResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (UnitBallResidueField F)) = reduction (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    map (residueHom F) (evalLifts τ pO) = (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (UnitBallResidueField F)) := by
  show ((map (residueHom F)).comp (evalLifts τ)) pO = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (residueHom F)))) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLifts, map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp [evalLifts, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hw i, reduction]

lemma reduction_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {w : Fin m → MvPolynomial (Fin m) (UnitBallResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (UnitBallResidueField F)) = reduction (τ l)) {p : MvPolynomial (Fin m) F}
    (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) (hpO : MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p) :
    reduction (MvPolynomial.aeval τ p) =
      (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (UnitBallResidueField F)) := by
  rw [← hpO, ← mapSubtype_evalLifts hτ, reduction, liftValuationRing_mapSubtype, map_residueHom_evalLifts hw]

lemma coeffsNormLeOne_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {p : MvPolynomial (Fin m) F}
    (hp : ∀ I, ‖p.coeff I‖ ≤ 1) : CoeffsNormLeOne (MvPolynomial.aeval τ p) := by
  obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hp
  rw [← hpO, ← mapSubtype_evalLifts hτ]
  exact coeffsNormLeOne_mapSubtype _

end
end Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation
