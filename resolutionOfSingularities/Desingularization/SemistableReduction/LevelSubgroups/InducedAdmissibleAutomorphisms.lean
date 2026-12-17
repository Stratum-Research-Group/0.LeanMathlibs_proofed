import Desingularization.SemistableReduction.LevelSubgroups.DeckTaylorCorrespondence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : LevelData p η t j hj .top} {U : FrameSetting k p η j}

lemma exists_isAdmissibleAut_isInducedBy [CompleteSpace P] (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (valueSubring η) = U.AA)
    (hD0 : DeckProperties Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricDeckExtension Y δ₀ d)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) : ∃ δ, IsAdmissibleAut Y U δ ∧ IsInducedBy Y U δ₀ δ := by
  obtain ⟨d, hE⟩ := hex δ₀ hδ₀
  obtain ⟨hd, hd'⟩ := isIsometricOnCombinations_transportEquiv hK d hE.2.2
  refine ⟨closureRingEquiv hK hA d hd hd', isAdmissibleAut_closureRingEquiv hK hA d hd hd' hδ₀ (hD0.disp δ₀ hδ₀) hE,
    fun y f f' g hf hf' hy => ?_⟩
  have hm : Y.ξ f ∈ Y.Kj := seriesEvaluation_mem_levelField Y g f hf
  rw [closureRingEquiv_apply_levelField hK hA d hd hd' y ⟨_, hm⟩ hy]
  exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

lemma eq_of_isInducedBy_of_isInducedBy (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ δ₀' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hδ₀' : IsDeckTransformation Y.S₀ hj δ₀') (hi : IsInducedBy Y U δ₀ δ) (hi' : IsInducedBy Y U δ₀' δ) :
    δ₀ = δ₀' := by
  funext i
  have e := (apply_levelCoord_of_isInducedBy hK hδ₀ hi i).symm.trans (apply_levelCoord_of_isInducedBy hK hδ₀' hi' i)
  have := congrArg Subtype.val (eq_of_seriesEvaluation_eq Y e)
  exact eq_of_extendVars_eq hj this

theorem exists_deckGroupAction_correspondsToDecks (hU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hT : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) [CompleteSpace P] (hK : Y.Kj = U.K')
    (hA : combinationClosure U.K' (valueSubring η) = U.AA)
    (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) (hD0 : DeckProperties Y.S₀ hj) (hD : DeckProperties Y.S hj)
    (hinf : ¬ DeckTransformationsFinite Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricDeckExtension Y δ₀ d)
    (hcnt : (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckValue Y δ₀ a → HasSameFiberSupNorms Y.S hj 0 a ∧ ‖a‖ = displacementNorm δ₀) ∧
      ∀ a, HasSameFiberSupNorms Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckValue Y δ₀ a) :
    ∃ D : DeckGroupAction U, CorrespondsToDecks Y U D := by
  classical
  have hg := fun δ₀ (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) => exists_isAdmissibleAut_isInducedBy hK hA hD0 hex hδ₀
  let Φ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) → (U.AA ≃+* U.AA) := fun δ₀ =>
    if h : IsDeckTransformation Y.S₀ hj δ₀ then (hg δ₀ h).choose else 1
  have hΦ : ∀ δ₀ (h : IsDeckTransformation Y.S₀ hj δ₀), IsAdmissibleAut Y U (Φ δ₀) ∧ IsInducedBy Y U δ₀ (Φ δ₀) := fun δ₀ h => by
    simp only [Φ, dif_pos h]; exact (hg δ₀ h).choose_spec
  let Γ := admissibleAutSubgroup hD0 hK (Y := Y) (U := U)
  have hmem : ∀ δ, δ ∈ Γ ↔ IsAdmissibleAut Y U δ := fun δ => Iff.rfl
  refine ⟨⟨Γ, displacement U, fun δ hδ => ((hmem δ).1 hδ).iso, fun δ hδ => ((hmem δ).1 hδ).apply_range_eq,
    fun δ hδ => ⟨displacement_nonneg δ, displacement_lt_one ((hmem δ).1 hδ)⟩,
    fun δ hδ y hy => ⟨(((hmem δ).1 hδ).stab y).1 hy, norm_apply_sub_le_displacement_mul hU hT ((hmem δ).1 hδ) y hy⟩,
    fun δ hδ ρ hρ => ⟨fun hle i y hy => ?_, fun hall => ?_⟩, ?_, fun ρ hρ => ?_⟩,
    fun δ hδ => ?_, fun δ₁ hδ₁ => ?_⟩
  · have : y = coordinateInClosure U i := Subtype.ext hy
    subst this
    exact (le_ciSup (f := fun i => ‖(δ (coordinateInClosure U i) : P) - U.u i‖) (Finite.bddAbove_range _) i).trans hle
  · exact Real.iSup_le (fun i => hall i (coordinateInClosure U i) rfl) hρ
  · refine Set.infinite_of_injOn_mapsTo (f := Φ) (s := {δ₀ | IsDeckTransformation Y.S₀ hj δ₀}) ?_ ?_ hinf
    · intro δ₀ h₀ δ₀' h₀' he
      have h1 := (hΦ δ₀ h₀).2
      have h2 := (hΦ δ₀' h₀').2
      rw [he] at h1
      exact eq_of_isInducedBy_of_isInducedBy hK h₀ h₀' h1 h2
    · intro δ₀ h₀; exact (hΦ δ₀ h₀).1
  · refine ((hD0.fin ρ hρ).image Φ).subset ?_
    rintro δ ⟨hδ, hle⟩
    have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    refine ⟨δ₀, ⟨hδ₀, ?_⟩, ?_⟩
    · rw [← displacement_eq_displacementNorm hU hT hK h hδ₀ hi]; exact hle
    · exact eq_of_isInducedBy hU hT hK hA (hΦ δ₀ hδ₀).1 h hδ₀ (hΦ δ₀ hδ₀).2 hi
  · have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    have hval : IsDeckValue Y δ₀ (fun m => (deckDifference hK hδ₀ m : P)) := fun m f hf => by
      show Y.ξ _ = _; congr 1; exact Subtype.ext hf.symm
    obtain ⟨hsb, -⟩ := hcnt.1 δ₀ _ hδ₀ hval
    obtain ⟨δ₁, ⟨hδ₁, ha⟩, -⟩ := hD.ex 0 _ hsb
    have h0 : ∀ m, constantCoeff (δ₁ m) = (deckDifference hK hδ₀ m : P) := fun m => by
      rw [← eval_zero_eq_constantCoeff]; exact (congrFun ha m).symm
    exact ⟨δ₁, hδ₁, taylorCorresponds_and_displacementNorm_eq hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩
  · have hsb := hD.same δ₁ hδ₁ 0 (fun m => by simp)
    obtain ⟨δ₀, hδ₀, hval⟩ := hcnt.2 _ hsb
    obtain ⟨h, hi⟩ := hΦ δ₀ hδ₀
    have h0 : ∀ m, constantCoeff (δ₁ m) = (deckDifference hK hδ₀ m : P) := fun m => by
      rw [← eval_zero_eq_constantCoeff]; exact hval m (ofBoundedBaseSeries Y (isBounded_sub_X hδ₀ m)) rfl
    exact ⟨Φ δ₀, h, taylorCorresponds_and_displacementNorm_eq hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
