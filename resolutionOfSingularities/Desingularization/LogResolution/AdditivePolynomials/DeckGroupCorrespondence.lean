import Desingularization.LogResolution.AdditivePolynomials.DeckTaylorExpansion
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma exists_isAdmissibleAut_isInducedByDeck [CompleteSpace P] (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (hD0 : DeckTransformProperties Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) : ∃ δ, IsAdmissibleAut Y U δ ∧ IsInducedByDeck Y U δ₀ δ := by
  obtain ⟨d, hE⟩ := hex δ₀ hδ₀
  obtain ⟨hd, hd'⟩ := isIsometricOnCombinations_transportEquiv_and_symm hK d hE.2.2
  refine ⟨autOfSubfieldEquiv hK hA d hd hd', isAdmissibleAut_autOfSubfieldEquiv hK hA d hd hd' hδ₀ (hD0.disp δ₀ hδ₀) hE,
    fun y f f' g hf hf' hy => ?_⟩
  have hm : Y.ξ f ∈ Y.Kj := boundedEval_mem_coeffField_of_eq_baseToAll Y g f hf
  rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨_, hm⟩ hy]
  exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

lemma isDeckTransformation_eq_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ δ₀' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hδ₀' : IsDeckTransformation Y.S₀ hj δ₀') (hi : IsInducedByDeck Y U δ₀ δ) (hi' : IsInducedByDeck Y U δ₀' δ) :
    δ₀ = δ₀' := by
  funext i
  have e := (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi i).symm.trans (apply_coeffCoords_of_isInducedByDeck hK hδ₀' hi' i)
  have := congrArg Subtype.val (eq_of_boundedEval_eq Y e)
  exact eq_of_baseToAll_eq hj this

theorem exists_corresponding_deckGroupAction (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) [CompleteSpace P] (hK : Y.Kj = U.K')
    (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) (hD0 : DeckTransformProperties Y.S₀ hj) (hD : DeckTransformProperties Y.S hj)
    (hinf : ¬ DeckTransformationsFinite Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d)
    (hcnt : (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckDisplacementValue Y δ₀ a → SameBlock Y.S hj 0 a ∧ ‖a‖ = Desingularization.LogResolution.DeckTransformations.displacement δ₀) ∧
      ∀ a, SameBlock Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckDisplacementValue Y δ₀ a) :
    ∃ D : DeckGroupAction U, IsDeckCorrespondence Y U D := by
  classical
  have hg := fun δ₀ (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) => exists_isAdmissibleAut_isInducedByDeck hK hA hD0 hex hδ₀
  let Φ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) → (U.AA ≃+* U.AA) := fun δ₀ =>
    if h : IsDeckTransformation Y.S₀ hj δ₀ then (hg δ₀ h).choose else 1
  have hΦ : ∀ δ₀ (h : IsDeckTransformation Y.S₀ hj δ₀), IsAdmissibleAut Y U (Φ δ₀) ∧ IsInducedByDeck Y U δ₀ (Φ δ₀) := fun δ₀ h => by
    simp only [Φ, dif_pos h]; exact (hg δ₀ h).choose_spec
  let Γ := admissibleAutSubgroup hD0 hK (Y := Y) (U := U)
  have hmem : ∀ δ, δ ∈ Γ ↔ IsAdmissibleAut Y U δ := fun δ => Iff.rfl
  refine ⟨⟨Γ, displacement U, fun δ hδ => ((hmem δ).1 hδ).iso, fun δ hδ => ((hmem δ).1 hδ).fixes_range,
    fun δ hδ => ⟨displacement_nonneg δ, displacement_lt_one ((hmem δ).1 hδ)⟩,
    fun δ hδ y hy => ⟨(((hmem δ).1 hδ).stab y).1 hy, norm_apply_sub_le_displacement_mul hU hT ((hmem δ).1 hδ) y hy⟩,
    fun δ hδ ρ hρ => ⟨fun hle i y hy => ?_, fun hall => ?_⟩, ?_, fun ρ hρ => ?_⟩,
    fun δ hδ => ?_, fun δ₁ hδ₁ => ?_⟩
  · have : y = coordInClosure U i := Subtype.ext hy
    subst this
    exact (le_ciSup (f := fun i => ‖(δ (coordInClosure U i) : P) - U.u i‖) (Finite.bddAbove_range _) i).trans hle
  · exact Real.iSup_le (fun i => hall i (coordInClosure U i) rfl) hρ
  · refine Set.infinite_of_injOn_mapsTo (f := Φ) (s := {δ₀ | IsDeckTransformation Y.S₀ hj δ₀}) ?_ ?_ hinf
    · intro δ₀ h₀ δ₀' h₀' he
      have h1 := (hΦ δ₀ h₀).2
      have h2 := (hΦ δ₀' h₀').2
      rw [he] at h1
      exact isDeckTransformation_eq_of_isInducedByDeck hK h₀ h₀' h1 h2
    · intro δ₀ h₀; exact (hΦ δ₀ h₀).1
  · refine ((hD0.fin ρ hρ).image Φ).subset ?_
    rintro δ ⟨hδ, hle⟩
    have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    refine ⟨δ₀, ⟨hδ₀, ?_⟩, ?_⟩
    · rw [← displacement_eq_displacement_of_isInducedByDeck hU hT hK h hδ₀ hi]; exact hle
    · exact isAdmissibleAut_eq_of_isInducedByDeck hU hT hK hA (hΦ δ₀ hδ₀).1 h hδ₀ (hΦ δ₀ hδ₀).2 hi
  · have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    have hval : IsDeckDisplacementValue Y δ₀ (fun m => (deckShiftSubfield hK hδ₀ m : P)) := fun m f hf => by
      show Y.ξ _ = _; congr 1; exact Subtype.ext hf.symm
    obtain ⟨hsb, -⟩ := hcnt.1 δ₀ _ hδ₀ hval
    obtain ⟨δ₁, ⟨hδ₁, ha⟩, -⟩ := hD.ex 0 _ hsb
    have h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P) := fun m => by
      rw [← evalTsum_zero]; exact (congrFun ha m).symm
    exact ⟨δ₁, hδ₁, isTaylorExpansionOfDeck_and_displacement_eq hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩
  · have hsb := hD.same δ₁ hδ₁ 0 (fun m => by simp)
    obtain ⟨δ₀, hδ₀, hval⟩ := hcnt.2 _ hsb
    obtain ⟨h, hi⟩ := hΦ δ₀ hδ₀
    have h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P) := fun m => by
      rw [← evalTsum_zero]; exact hval m (ofBoundedBaseSeries Y (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)) rfl
    exact ⟨Φ δ₀, h, isTaylorExpansionOfDeck_and_displacement_eq hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
