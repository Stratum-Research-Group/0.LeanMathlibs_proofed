import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TranslationTorsor
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j}

lemma hasBoundedCoeffs_derivative {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    IsBounded (δ₀ m - X m) := hasBoundedCoeffs_sub (hδ₀.1.1 m).1.isBounded (hasBoundedCoeffs_X m)

noncomputable def actionOnField (hK : Y.Kj = U.K') {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    U.K' := ⟨Y.ξ (invariantOrbit Y (hasBoundedCoeffs_derivative hδ₀ m)), by rw [← hK]; exact generator_mem_invariants Y _ _ (coe_toIntegers Y _)⟩

lemma norm_coeff_invariants (hK : Y.Kj = U.K') {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖actionOnField hK hδ₀ m‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ m - X m) := by
  show ‖Y.ξ _‖ = _
  rw [Y.ξ_iso, coe_toIntegers, supNorm_lift hj (hasBoundedCoeffs_derivative hδ₀ m)]

lemma norm_coeff_invariants_le (hK : Y.Kj = U.K') {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖actionOnField hK hδ₀ m‖ ≤ max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0 := by
  rw [norm_coeff_invariants]
  exact (le_ciSup (f := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ₀ m - X m)) (Finite.bddAbove_range _) m).trans (le_max_left _ _)

lemma restrictInvariants_unit (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) {δ₀ : Fin j → series j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : Induced Y U δ₀ δ) (i : Fin j) :
    residueField h (unitOverField hK i) = unitOverField hK i + actionOnField hK hδ₀ i := by
  apply Subtype.ext
  rw [restrictInvariants_valuation]
  show (δ ⟨Y.uj i, _⟩ : P) = Y.uj i + Y.ξ _
  rw [isNormalized_unit hK hδ₀ hi, unit_generator, ← RingHom.map_add]
  congr 1; apply Subtype.ext
  show chartLift hj (δ₀ i) = chartLift hj (X i) + chartLift hj (δ₀ i - X i)
  rw [← lift_add]; congr 1; ring

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def translation (hK : Y.Kj = U.K') {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) :
    Fin j → series j P := fun m => X m + TorsorOverField hSt hK (actionOnField hK hδ₀ m)

lemma fieldTranslate_coeff_le (hK : Y.Kj = U.K') (x : U.K') (J : Fin j →₀ ℕ) : ‖coeff J (TorsorOverField hSt hK x)‖ ≤ ‖x‖ :=
  translate_le Y _ J

lemma hasBoundedCoeffs_fieldTranslate (hK : Y.Kj = U.K') (x : U.K') : IsBounded (TorsorOverField hSt hK x) := ⟨_, fieldTranslate_coeff_le hSt hK x⟩

lemma supNorm_fieldTranslate (hK : Y.Kj = U.K') (x : U.K') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (TorsorOverField hSt hK x) = ‖x‖ := supNorm_translate Y _

lemma fieldTranslate_const (hK : Y.Kj = U.K') (x : U.K') : constantCoeff (TorsorOverField hSt hK x) = x := translate_const Y _

lemma isAdmissible_automorphism (hK : Y.Kj = U.K') {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hd : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1) : IsAdmissible (max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0) (translation hSt hK hδ₀) := by
  intro m
  have ha := norm_coeff_invariants_le hK hδ₀ m
  have h1 : max (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) 0 ≤ 1 := (max_lt hd (by norm_num)).le
  refine ⟨fun I => ?_, ?_⟩
  · rw [translation, map_add]
    refine (norm_add_le_max _ _).trans (max_le ?_ ((fieldTranslate_coeff_le hSt hK _ I).trans (ha.trans h1)))
    rw [coeff_X]; split_ifs <;> simp
  · rw [translation, map_add, constantCoeff_X, zero_add, fieldTranslate_const]; exact ha

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
