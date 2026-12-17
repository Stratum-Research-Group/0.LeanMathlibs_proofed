import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckMapShift
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

lemma supNorm_map_linearCombination {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} (ρ : P ≃+* P)
    (hρ : ∀ x, ‖ρ x‖ = ‖x‖) {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • map (ρ : P →+* P) (F s)) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, ρ.symm (c s) • F s) := by
  have : ∑ s, c s • map (ρ : P →+* P) (F s) = map (ρ : P →+* P) (∑ s, ρ.symm (c s) • F s) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I; simp [coeff_map, map_mul]
  rw [this, DeckTransformationExistence.supNorm_map (ρ : P →+* P) hρ]

lemma extension_zero {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) :
    polynomialExtension hj (0 : Fin j → P) = 0 := by
  funext i; unfold polynomialExtension; split_ifs <;> rfl

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : ChartPredatum p η t j) (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H]
  [CompleteSpace H] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (hΦ : ∀ h : S.M, ∃ x : H, ι x = η h ∧ map ι (T x) = S.Φ h)
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1) (hsb : IsInSameBlock S hj 0 fun m => ι (a'H m))
include hι hle hc hiter hΦ ha hsb

lemma linearTerm_deckMap {a₀ : Fin j → P} (ha₀ : IsInDomain a₀) (m : Fin j) :
    evalAt (fun i => evalAt a₀ (deckTransformation hj ι T a'H i)) (beta S hj m) = evalAt a₀ (beta S hj m) := by
  obtain ⟨b, -, hbΦ⟩ := hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hβ : ∀ a, evalAt a (beta S hj m) = evalAt (polynomialExtension hj a) (map ι (T b)) := fun a => by
    rw [eval_extension]; unfold beta; rw [hbΦ]
  have hfix : evalAt (weightHom (n := n) a'H) (T b) = b := by
    apply ι.injective
    rw [eval_weight hj ι hι T hle a'H ha, ← hβ, ← hsb.1.2.2 m, hβ, extension_zero, eval_zero_point,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc]
  rw [hβ, hβ, ← shift_deckMap hj ι hι T hle hc hiter a'H ha ha₀, hfix]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (stalk P))]
include honto

lemma comp_deckMap (m : Fin j) : comparison (deckTransformation hj ι T a'H) (beta S hj m) = beta S hj m := by
  have hδ := isAutomorphism_deckMap hj ι hι T hle hc a'H ha
  have hβb : IsBounded (beta S hj m) := hasBoundedCoeffs_vectorCoeff S hj _ 0
  have hFb : IsBounded (comparison (deckTransformation hj ι T a'H) (beta S hj m) - beta S hj m) :=
    hasBoundedCoeffs_sub (DeckTransformationExistence.hasBoundedCoeffs_comp hδ hβb) hβb
  have hzero : ∀ x : Fin j → P, IsInDomain x →
      evalAt x (comparison (deckTransformation hj ι T a'H) (beta S hj m) - beta S hj m) = 0 := fun x hx => by
    rw [eval_sub hx (DeckTransformationExistence.hasBoundedCoeffs_comp hδ hβb) hβb, DeckTransformationExistence.eval_comp hδ hx hβb,
      linearTerm_deckMap S hj ι hι T hle hc hiter hΦ a'H ha hsb hx, sub_self]
  by_contra hne
  have hpos := supNorm_pos hFb (sub_ne_zero.2 hne)
  obtain ⟨x, hx, hgt⟩ := DeckTransformationExistence.exists_eval_gt honto hFb (half_pos hpos)
  rw [hzero x hx, norm_zero] at hgt
  linarith

lemma sameBlock_deckMap (hρ : ∀ a₀ : Fin j → P, IsInDomain a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = evalAt (polynomialExtension hj a₀) (map ι (T y)))
    {a₀ : Fin j → P} (ha₀ : IsInDomain a₀) : IsInSameBlock S hj a₀ fun m => evalAt a₀ (deckTransformation hj ι T a'H m) := by
  have hδ := isAutomorphism_deckMap hj ι hι T hle hc a'H ha
  set δa : Fin j → P := fun m => evalAt a₀ (deckTransformation hj ι T a'H m) with hδa
  have hδaD : IsInDomain δa := DeckTransformationExistence.mem_domain_eval hδ ha₀
  have ha' : IsInDomain fun m => ι (a'H m) := fun m => by rw [hι]; exact ha m
  obtain ⟨ρ, hρiso, hρι⟩ := hρ a₀ ha₀
  have hfib1 : ∀ h : S.M, fiberAt hj δa (S.Φ h) =
      map (ρ : P →+* P) (fiberAt hj (fun m => ι (a'H m)) (S.Φ h)) := fun h => by
    obtain ⟨x, -, hxΦ⟩ := hΦ h
    ext I
    rw [coeff_map]
    show evalAt δa (coordinateValuation hj (S.Φ h) I) = ρ (evalAt (fun m => ι (a'H m)) (coordinateValuation hj (S.Φ h) I))
    rw [← hxΦ, fiber_coeff_id ι hι hj T hle hiter hδaD, fiber_coeff_id ι hι hj T hle hiter ha',
      ← eval_weight hj ι hι T hle a'H ha, hρι, shift_deckMap hj ι hι T hle hc hiter a'H ha ha₀]
  have hfib0 : ∀ h : S.M, fiberAt hj a₀ (S.Φ h) = map (ρ : P →+* P) (fiberAt hj 0 (S.Φ h)) := fun h => by
    obtain ⟨x, -, hxΦ⟩ := hΦ h
    ext I
    rw [coeff_map]
    show evalAt a₀ (coordinateValuation hj (S.Φ h) I) = ρ (evalAt (0 : Fin j → P) (coordinateValuation hj (S.Φ h) I))
    rw [← hxΦ, fiber_coeff_id ι hι hj T hle hiter ha₀, fiber_coeff_id ι hι hj T hle hiter (fun m => by simp),
      extension_zero, eval_zero_point, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hc, hρι]
  refine ⟨⟨ha₀, hδaD, fun m => (linearTerm_deckMap S hj ι hι T hle hc hiter hΦ a'H ha hsb ha₀ m).symm⟩,
    fun r c h => ?_⟩
  unfold blockBound
  simp only [hfib1, hfib0]
  rw [supNorm_map_linearCombination ρ hρiso, supNorm_map_linearCombination ρ hρiso]
  have := hsb.2 r (fun s => ρ.symm (c s)) h
  unfold blockBound at this
  exact this

theorem exists_deckMap_of_taylor (hρ : ∀ a₀ : Fin j → P, IsInDomain a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = evalAt (polynomialExtension hj a₀) (map ι (T y))) :
    ∃ δ : Fin j → series j P, IsAutomorphism δ ∧
      (∀ m, constantCoeff (δ m) = ι (a'H m) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) ≤ ‖fun m => ι (a'H m)‖) ∧
      (∀ m, comparison δ (beta S hj m) = beta S hj m) ∧
      ∀ a, IsInDomain a → IsInSameBlock S hj a fun m => evalAt a (δ m) := by
  refine ⟨deckTransformation hj ι T a'H, isAutomorphism_deckMap hj ι hι T hle hc a'H ha, fun m => ⟨constantCoeff_deckMap hj ι hι T hle hc a'H m,
    ?_⟩, comp_deckMap S hj ι hι T hle hc hiter hΦ a'H ha hsb honto,
    fun a ha₀ => sameBlock_deckMap S hj ι hι T hle hc hiter hΦ a'H ha hsb honto hρ ha₀⟩
  refine (displacement_deckMap hj ι hι T hle a'H m).trans ?_
  rw [← hι]
  exact norm_le_pi_norm (fun m => ι (a'H m)) m

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
