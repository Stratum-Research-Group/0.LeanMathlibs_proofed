import Desingularization.SemistableReduction.LevelSubgroups.BaseTaylorExpansion
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : LevelData p η t j hj .top} {U : FrameSetting k p η j}

lemma isBounded_sub_X {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ₀.1.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

noncomputable def deckDifference (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    U.K' := ⟨Y.ξ (ofBoundedBaseSeries Y (isBounded_sub_X hδ₀ m)), by rw [← hK]; exact seriesEvaluation_mem_levelField Y _ _ (coe_ofBoundedBaseSeries Y _)⟩

lemma norm_deckDifference (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckDifference hK hδ₀ m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  show ‖Y.ξ _‖ = _
  rw [Y.ξ_iso, coe_ofBoundedBaseSeries, supNorm_extendVars hj (isBounded_sub_X hδ₀ m)]

lemma norm_deckDifference_le (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckDifference hK hδ₀ m‖ ≤ max (displacementNorm δ₀) 0 := by
  rw [norm_deckDifference]
  exact (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Finite.bddAbove_range _) m).trans
    (le_max_left _ _)

lemma restrictSubfield_baseCoordinateInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedBy Y U δ₀ δ) (i : Fin j) :
    restrictSubfield h (baseCoordinateInSubfield hK i) = baseCoordinateInSubfield hK i + deckDifference hK hδ₀ i := by
  apply Subtype.ext
  rw [coe_restrictSubfield]
  show (δ ⟨Y.uj i, _⟩ : P) = Y.uj i + Y.ξ _
  rw [apply_levelCoord_of_isInducedBy hK hδ₀ hi, levelCoord_eq_seriesEvaluation_X, ← RingHom.map_add]
  congr 1
  apply Subtype.ext
  show extendVars hj (δ₀ i) = extendVars hj (X i) + extendVars hj (δ₀ i - X i)
  rw [← extendVars_add]
  congr 1
  ring

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def deckTaylorShift (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) :
    Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + taylorRingHom hSt hK (deckDifference hK hδ₀ m)

lemma norm_coeff_taylorRingHom_le (hK : Y.Kj = U.K') (x : U.K') (J : Fin j →₀ ℕ) :
    ‖coeff J (taylorRingHom hSt hK x)‖ ≤ ‖x‖ :=
  norm_coeff_baseTaylor_le Y _ J

lemma isBounded_taylorRingHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorRingHom hSt hK x) :=
  ⟨_, norm_coeff_taylorRingHom_le hSt hK x⟩

lemma supNorm_taylorRingHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (taylorRingHom hSt hK x) = ‖x‖ := supNorm_baseTaylor Y _

lemma constantCoeff_taylorRingHom (hK : Y.Kj = U.K') (x : U.K') : constantCoeff (taylorRingHom hSt hK x) = x := constantCoeff_baseTaylor Y _

lemma admissible_deckTaylorShift (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hd : displacementNorm δ₀ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max (displacementNorm δ₀) 0) (deckTaylorShift hSt hK hδ₀) := by
  intro m
  have ha := norm_deckDifference_le hK hδ₀ m
  have h1 : max (displacementNorm δ₀) 0 ≤ 1 := (max_lt hd (by norm_num)).le
  refine ⟨fun I => ?_, ?_⟩
  · rw [deckTaylorShift, map_add]
    refine (norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_taylorRingHom_le hSt hK _ I).trans (ha.trans h1)))
    rw [coeff_X]
    split_ifs <;> simp
  · rw [deckTaylorShift, map_add, constantCoeff_X, zero_add, constantCoeff_taylorRingHom]
    exact ha

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
