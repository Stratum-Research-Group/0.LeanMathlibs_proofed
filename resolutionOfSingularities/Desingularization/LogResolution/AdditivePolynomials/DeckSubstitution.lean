import Desingularization.LogResolution.AdditivePolynomials.TaylorBase
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma hasBoundedCoeffs_sub_X_of_isDeckTransformation {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ₀.1.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

noncomputable def deckShiftSubfield (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    U.K' := ⟨Y.ξ (ofBoundedBaseSeries Y (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)), by rw [← hK]; exact boundedEval_mem_coeffField_of_eq_baseToAll Y _ _ (coe_ofBoundedBaseSeries Y _)⟩

lemma norm_deckShiftSubfield (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckShiftSubfield hK hδ₀ m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  show ‖Y.ξ _‖ = _
  rw [Y.ξ_iso, coe_ofBoundedBaseSeries, supNorm_baseToAll hj (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)]

lemma norm_deckShiftSubfield_le (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckShiftSubfield hK hδ₀ m‖ ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := by
  rw [norm_deckShiftSubfield]
  exact (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Finite.bddAbove_range _) m).trans
    (le_max_left _ _)

lemma restrictSubfield_coordInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    restrictSubfield h (coordInSubfield hK i) = coordInSubfield hK i + deckShiftSubfield hK hδ₀ i := by
  apply Subtype.ext
  rw [coe_restrictSubfield]
  show (δ ⟨Y.uj i, _⟩ : P) = Y.uj i + Y.ξ _
  rw [apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi, coeffCoords_eq_boundedEval_X, ← Y.ξ.map_add]
  congr 1
  apply Subtype.ext
  show baseToAll hj (δ₀ i) = baseToAll hj (X i) + baseToAll hj (δ₀ i - X i)
  rw [← baseToAll_add]
  congr 1
  ring

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def deckSubstitution (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) :
    Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)

lemma norm_coeff_taylorSubfieldHom_le (hK : Y.Kj = U.K') (x : U.K') (J : Fin j →₀ ℕ) :
    ‖coeff J (taylorSubfieldHom hSt hK x)‖ ≤ ‖x‖ :=
  norm_coeff_taylorBase_le Y _ J

lemma hasBoundedCoeffs_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubfieldHom hSt hK x) :=
  ⟨_, norm_coeff_taylorSubfieldHom_le hSt hK x⟩

lemma supNorm_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (taylorSubfieldHom hSt hK x) = ‖x‖ := supNorm_taylorBase Y _

lemma constantCoeff_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : constantCoeff (taylorSubfieldHom hSt hK x) = x := constantCoeff_taylorBase Y _

lemma isAdmissibleSubst_deckSubstitution (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) (deckSubstitution hSt hK hδ₀) := by
  intro m
  have ha := norm_deckShiftSubfield_le hK hδ₀ m
  have h1 : max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 ≤ 1 := (max_lt hd (by norm_num)).le
  refine ⟨fun I => ?_, ?_⟩
  · rw [deckSubstitution, map_add]
    refine (norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_taylorSubfieldHom_le hSt hK _ I).trans (ha.trans h1)))
    rw [coeff_X]
    split_ifs <;> simp
  · rw [deckSubstitution, map_add, constantCoeff_X, zero_add, constantCoeff_taylorSubfieldHom]
    exact ha

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
