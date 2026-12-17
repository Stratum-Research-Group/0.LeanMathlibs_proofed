import Desingularization.LogResolution.OrthonormalFrames.RestrictedSeriesReduction
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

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

noncomputable def evalLiftsHom (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) :
    MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) :=
  MvPolynomial.eval₂Hom C (fun l => liftCoeffs (τ l))

lemma mapSubtypeHom_evalLiftsHom {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    mapSubtypeHom F m (evalLiftsHom τ pO) = MvPolynomial.aeval τ (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO) := by
  show ((mapSubtypeHom F m).comp (evalLiftsHom τ)) pO =
    ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype)) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLiftsHom, map_C]; rfl
  · simp [evalLiftsHom, mapSubtypeHom_liftCoeffs (hτ i)]

lemma map_residueHom_evalLiftsHom {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} {w : Fin m → MvPolynomial (Fin m) (ResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (ResidueField F)) = reduction (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    map (residueHom F) (evalLiftsHom τ pO) = (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (ResidueField F)) := by
  show ((map (residueHom F)).comp (evalLiftsHom τ)) pO = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (residueHom F)))) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLiftsHom, map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp [evalLiftsHom, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hw i, reduction]

lemma reduction_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {w : Fin m → MvPolynomial (Fin m) (ResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (ResidueField F)) = reduction (τ l)) {p : MvPolynomial (Fin m) F}
    (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) (hpO : MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p) :
    reduction (MvPolynomial.aeval τ p) =
      (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (ResidueField F)) := by
  rw [← hpO, ← mapSubtypeHom_evalLiftsHom hτ, reduction, liftCoeffs_mapSubtypeHom, map_residueHom_evalLiftsHom hw]

lemma coeffNormLeOne_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {p : MvPolynomial (Fin m) F}
    (hp : ∀ I, ‖p.coeff I‖ ≤ 1) : CoeffNormLeOne (MvPolynomial.aeval τ p) := by
  obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hp
  rw [← hpO, ← mapSubtypeHom_evalLiftsHom hτ]
  exact coeffNormLeOne_mapSubtypeHom _

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation
