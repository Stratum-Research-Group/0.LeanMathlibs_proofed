import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.JacobianCorrespondence
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j}

lemma exists_suitable [CompleteSpace P] (hK : Y.Kj = U.K') (hA : actionClosure U.K' (localRestriction η) = U.AA)
    (hD0 : DeckTransformationProperties Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, BaseFieldExtension Y δ₀ d)
    {δ₀ : Fin j → series j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) : ∃ δ, AdmissibleAction Y U δ ∧ Induced Y U δ₀ δ := by
  obtain ⟨d, hE⟩ := hex δ₀ hδ₀
  obtain ⟨hd, hd'⟩ := isometry_decomposition hK d hE.2.2
  refine ⟨mkDiagonal hK hA d hd hd', isNormalized_mkDelta hK hA d hd hd' hδ₀ (hD0.disp δ₀ hδ₀) hE, ?_⟩
  intro y f f' g hf hf' hy
  have hm : Y.ξ f ∈ Y.Kj := generator_mem_invariants Y g f hf
  rw [mkDelta_mem_invariants hK hA d hd hd' y ⟨_, hm⟩ hy]
  exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

lemma index_injective (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ δ₀' : Fin j → series j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hδ₀' : IsDeckTransformation Y.S₀ hj δ₀') (hi : Induced Y U δ₀ δ) (hi' : Induced Y U δ₀' δ) :
    δ₀ = δ₀' := by
  funext i
  have e := (isNormalized_unit hK hδ₀ hi i).symm.trans (isNormalized_unit hK hδ₀' hi' i)
  exact lift_injective hj (congrArg Subtype.val (generator_injective Y e))

theorem exists_action (hU : HullDynamics.unitSubgroup.{u} p) (hT : HullDynamics.taylorExpansion.{u} p) [CompleteSpace P] (hK : Y.Kj = U.K')
    (hA : actionClosure U.K' (localRestriction η) = U.AA)
    (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hjac : constantCoeff (jacobian (beta Y.S hj)) ≠ 0) (hD0 : DeckTransformationProperties Y.S₀ hj) (hD : DeckTransformationProperties Y.S hj)
    (hinf : ¬ FiniteDeckGroup Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, BaseFieldExtension Y δ₀ d)
    (hcnt : (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → valuationAt Y δ₀ a → IsInSameBlock Y.S hj 0 a ∧ ‖a‖ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) ∧
      ∀ a, IsInSameBlock Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ valuationAt Y δ₀ a) :
    ∃ D : DeckAction U, DeckCorrespondence Y U D := by
  classical
  have hg := fun δ₀ (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) => exists_suitable hK hA hD0 hex hδ₀
  let Φ : (Fin j → series j Y.P₀) → (U.AA ≃+* U.AA) := fun δ₀ =>
    if h : IsDeckTransformation Y.S₀ hj δ₀ then (hg δ₀ h).choose else 1
  have hΦ : ∀ δ₀ (h : IsDeckTransformation Y.S₀ hj δ₀), AdmissibleAction Y U (Φ δ₀) ∧ Induced Y U δ₀ (Φ δ₀) := fun δ₀ h => by
    simp only [Φ, dif_pos h]
    exact (hg δ₀ h).choose_spec
  let Γ := actingGroup hD0 hK (Y := Y) (U := U)
  have hmem : ∀ δ, δ ∈ Γ ↔ AdmissibleAction Y U δ := fun δ => Iff.rfl
  refine ⟨⟨Γ, derivation U, fun δ hδ => ((hmem δ).1 hδ).iso, fun δ hδ => ((hmem δ).1 hδ).isInvariant,
    fun δ hδ => ⟨displacement_nonneg δ, displacement_lt ((hmem δ).1 hδ)⟩,
    fun δ hδ y hy => ⟨(((hmem δ).1 hδ).stab y).1 hy, displacement_base hU hT ((hmem δ).1 hδ) y hy⟩,
    fun δ hδ ρ hρ => ⟨fun hle i y hy => ?_, fun hall => ?_⟩, ?_, fun ρ hρ => ?_⟩,
    fun δ hδ => ?_, fun δ₁ hδ₁ => ?_⟩
  · have : y = unitAction U i := Subtype.ext hy
    subst this
    exact (le_ciSup (f := fun i => ‖(δ (unitAction U i) : P) - U.u i‖) (Finite.bddAbove_range _) i).trans hle
  · exact Real.iSup_le (fun i => hall i (unitAction U i) rfl) hρ
  · refine Set.infinite_of_injOn_mapsTo (f := Φ) (s := {δ₀ | IsDeckTransformation Y.S₀ hj δ₀}) ?_ ?_ hinf
    · intro δ₀ h₀ δ₀' h₀' he
      have h1 := (hΦ δ₀ h₀).2
      have h2 := (hΦ δ₀' h₀').2
      rw [he] at h1
      exact index_injective hK h₀ h₀' h1 h2
    · intro δ₀ h₀
      exact (hΦ δ₀ h₀).1
  · refine ((hD0.fin ρ hρ).image Φ).subset ?_
    rintro δ ⟨hδ, hle⟩
    have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    refine ⟨δ₀, ⟨hδ₀, ?_⟩, ?_⟩
    · rw [← displacement_eq_supNorm hU hT hK h hδ₀ hi]
      exact hle
    · exact isNormalized_unique hU hT hK hA (hΦ δ₀ hδ₀).1 h hδ₀ (hΦ δ₀ hδ₀).2 hi
  · have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    have hval : valuationAt Y δ₀ (fun m => (actionOnField hK hδ₀ m : P)) := fun m f hf => by
      show Y.ξ _ = _
      congr 1
      exact Subtype.ext hf.symm
    obtain ⟨hsb, -⟩ := hcnt.1 δ₀ _ hδ₀ hval
    obtain ⟨δ₁, ⟨hδ₁, ha⟩, -⟩ := hD.ex 0 _ hsb
    have h0 : ∀ m, constantCoeff (δ₁ m) = (actionOnField hK hδ₀ m : P) := fun m => by
      rw [← evalAt_zero]
      exact (congrFun ha m).symm
    exact ⟨δ₁, hδ₁, correspondence_and_supNorm_eq_derivation hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩
  · have hsb := hD.same δ₁ hδ₁ 0 (fun m => by simp)
    obtain ⟨δ₀, hδ₀, hval⟩ := hcnt.2 _ hsb
    obtain ⟨h, hi⟩ := hΦ δ₀ hδ₀
    have h0 : ∀ m, constantCoeff (δ₁ m) = (actionOnField hK hδ₀ m : P) := fun m => by
      rw [← evalAt_zero]
      exact hval m (invariantOrbit Y (hasBoundedCoeffs_derivative hδ₀ m)) rfl
    exact ⟨Φ δ₀, h, correspondence_and_supNorm_eq_derivation hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
