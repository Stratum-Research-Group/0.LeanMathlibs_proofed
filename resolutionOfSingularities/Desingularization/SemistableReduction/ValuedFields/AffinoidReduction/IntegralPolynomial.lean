import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesReduction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma exists_integral_polynomial {p : MvPolynomial (Fin m) F} (hp : ∀ I, ‖p.coeff I‖ ≤ 1) :
    ∃ pO : MvPolynomial (Fin m) (stalk F), MvPolynomial.map (stalk F).subtype pO = p := by
  classical
  refine ⟨∑ I ∈ p.support, MvPolynomial.monomial I ⟨p.coeff I, mem_integers.2 (hp I)⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  conv_rhs => rw [p.as_sum]
  rfl

noncomputable def predatumMap (τ : Fin m → GlobalFrames.series m F) :
    MvPolynomial (Fin m) (stalk F) →+* MvPowerSeries (Fin m) (stalk F) :=
  MvPolynomial.eval₂Hom C (fun l => lowerBound (τ l))

lemma sub_Phi {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) (pO : MvPolynomial (Fin m) (stalk F)) :
    subalgebra F m (predatumMap τ pO) = MvPolynomial.aeval τ (MvPolynomial.map (stalk F).subtype pO) := by
  show ((subalgebra F m).comp (predatumMap τ)) pO =
    ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map (stalk F).subtype)) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [predatumMap, map_C]; rfl
  · simp [predatumMap, sub_lowOrder (hτ i)]

lemma reduction_Phi {τ : Fin m → GlobalFrames.series m F} {w : Fin m → MvPolynomial (Fin m) (residueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (residueField F)) = reduction (τ l)) (pO : MvPolynomial (Fin m) (stalk F)) :
    map (reducedSeries F) (predatumMap τ pO) = (MvPolynomial.aeval w (MvPolynomial.map (reducedSeries F) pO) : MvPowerSeries (Fin m) (residueField F)) := by
  show ((map (reducedSeries F)).comp (predatumMap τ)) pO = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (reducedSeries F)))) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [predatumMap, map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp [predatumMap, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hw i, reduction]

lemma reduction_aeval {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) {w : Fin m → MvPolynomial (Fin m) (residueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (residueField F)) = reduction (τ l)) {p : MvPolynomial (Fin m) F}
    (pO : MvPolynomial (Fin m) (stalk F)) (hpO : MvPolynomial.map (stalk F).subtype pO = p) :
    reduction (MvPolynomial.aeval τ p) =
      (MvPolynomial.aeval w (MvPolynomial.map (reducedSeries F) pO) : MvPowerSeries (Fin m) (residueField F)) := by
  rw [← hpO, ← sub_Phi hτ, reduction, lowOrder_sub, reduction_Phi hw]

lemma isIntegral_aeval {τ : Fin m → GlobalFrames.series m F} (hτ : ∀ l, IntegralityCondition (τ l)) {p : MvPolynomial (Fin m) F}
    (hp : ∀ I, ‖p.coeff I‖ ≤ 1) : IntegralityCondition (MvPolynomial.aeval τ p) := by
  obtain ⟨pO, hpO⟩ := exists_integral_polynomial hp
  rw [← hpO, ← sub_Phi hτ]
  exact isIntegral_sub _

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField
