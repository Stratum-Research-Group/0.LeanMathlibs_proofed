import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationComparison
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n}

noncomputable def mkDiagonal {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j} [CompleteSpace P]
    (hK : Y.Kj = U.K') (hA : actionClosure U.K' (localRestriction η) = U.AA)
    (d : Y.Kj ≃+* Y.Kj) (hd : IsIsomorphic (L := localRestriction η) (degreeOverField hK d : U.K' →+* U.K'))
    (hd' : IsIsomorphic (L := localRestriction η) ((degreeOverField hK d).symm : U.K' →+* U.K')) : U.AA ≃+* U.AA :=
  ((RingEquiv.subringCongr hA).symm.trans (extensionEquiv (degreeOverField hK d) hd hd')).trans
    (RingEquiv.subringCongr hA)

section
variable {Y : ChartDatum p η t j hj .top} {U : UnitData k p η j} [CompleteSpace P] (hK : Y.Kj = U.K')
  (hA : actionClosure U.K' (localRestriction η) = U.AA) (d : Y.Kj ≃+* Y.Kj)
  (hd : IsIsomorphic (L := localRestriction η) (degreeOverField hK d : U.K' →+* U.K'))
  (hd' : IsIsomorphic (L := localRestriction η) ((degreeOverField hK d).symm : U.K' →+* U.K'))

lemma mkDelta_valuation (y : U.AA) :
    (mkDiagonal hK hA d hd hd' y : P) = (extensionHom hd ((RingEquiv.subringCongr hA).symm y) : P) := rfl

lemma mkDelta_norm (y : U.AA) : ‖(mkDiagonal hK hA d hd hd' y : P)‖ = ‖(y : P)‖ := by
  rw [mkDelta_valuation]; exact norm_extendedHom hd _

lemma mkDelta_mem_invariants (y : U.AA) (x : Y.Kj) (hx : (y : P) = x) : (mkDiagonal hK hA d hd hd' y : P) = d x := by
  rw [mkDelta_valuation, extendedHom_baseField hd _ (RingEquiv.subfieldCongr hK x) hx]
  exact decomposition_apply hK d _ x rfl

lemma smul_mkDelta_eq (g : K) : mkDiagonal hK hA d hd hd' ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩ :=
  Subtype.ext (by rw [mkDelta_valuation]; exact extendedHom_extensionField hd _ ⟨η g, g, rfl⟩ rfl)
end

variable (Y : ChartDatum p η t j hj .top) (U : UnitData k p η j)

def Induced (δ₀ : Fin j → series j Y.P₀) (δ : U.AA ≃+* U.AA) : Prop :=
  ∀ (y : U.AA) (f f' : Y.O) (g : series j Y.P₀), (f : series n Y.P₀) = chartLift hj g →
    (f' : series n Y.P₀) = chartLift hj (comparison δ₀ g) → (y : P) = Y.ξ f → (δ y : P) = Y.ξ f'

structure AdmissibleAction (δ : U.AA ≃+* U.AA) : Prop where
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  isInvariant : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  stab : ∀ y : U.AA, (y : P) ∈ U.K' ↔ (δ y : P) ∈ U.K'
  near : ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖
  deck : ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ Induced Y U δ₀ δ

variable {Y U}

lemma isNormalized_one : AdmissibleAction Y U 1 := by
  have : CompleteSpace Y.P₀ := completeSpace_of_sphericallyComplete Y.big₀.sph
  refine ⟨fun y => rfl, fun g => rfl, fun y => Iff.rfl, ⟨0, by norm_num, fun y _ => by simp⟩,
    ⟨fun m => X m, isDeckTransformation_X _ _, fun y f f' g hf hf' hy => ?_⟩⟩
  rw [comp_X_eq_self, ← hf] at hf'
  have : f' = f := Subtype.ext hf'
  rw [this, ← hy]; rfl

lemma isNormalized_mul (hD0 : DeckTransformationProperties Y.S₀ hj) {δ δ' : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) (h' : AdmissibleAction Y U δ') :
    AdmissibleAction Y U (δ * δ') := by
  have : CompleteSpace Y.P₀ := completeSpace_of_sphericallyComplete Y.big₀.sph
  obtain ⟨c, hc1, hc⟩ := h.near
  obtain ⟨c', hc1', hc'⟩ := h'.near
  obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
  obtain ⟨δ₀', hδ₀', hi'⟩ := h'.deck
  refine ⟨fun y => ?_, fun g => ?_, fun y => ?_, ⟨max c c', max_lt hc1 hc1', fun y hy => ?_⟩,
    ⟨fun m => comparison δ₀ (δ₀' m), hD0.mul _ _ hδ₀ hδ₀', fun y f f' g hf hf' hy => ?_⟩⟩
  · show ‖(δ (δ' y) : P)‖ = _; rw [h.iso, h'.iso]
  · show δ (δ' _) = _; rw [h'.isInvariant, h.isInvariant]
  · show _ ↔ (δ (δ' y) : P) ∈ U.K'; rw [← h.stab, ← h'.stab]
  · show ‖(δ (δ' y) : P) - y‖ ≤ _
    have hy' := (h'.stab y).1 hy
    have e : (δ (δ' y) : P) - y = ((δ (δ' y) : P) - δ' y) + ((δ' y : P) - y) := by ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (hc _ hy').trans ?_
      rw [h'.iso]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact (hc' _ hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · show (δ (δ' y) : P) = _
    have hg : IsBounded g := hasBoundedCoeffs_of_lift Y hf
    have hg1 : IsBounded (comparison δ₀' g) := hasBoundedCoeffs_comparison_comp_automorphism hδ₀'.1 hg
    have e1 := hi' y f (invariantOrbit Y hg1) g hf rfl hy
    have e2 := hi (δ' y) (invariantOrbit Y hg1) (invariantOrbit Y (hasBoundedCoeffs_comparison_comp_automorphism hδ₀.1 hg1)) (comparison δ₀' g) rfl rfl e1
    rw [e2]; congr 1; apply Subtype.ext
    rw [coe_toIntegers, hf', comparison_comp_automorphism hδ₀.1 hδ₀'.1 hg]

lemma isNormalized_inv (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : AdmissibleAction Y U δ) : AdmissibleAction Y U δ⁻¹ := by
  have : CompleteSpace Y.P₀ := completeSpace_of_sphericallyComplete Y.big₀.sph
  obtain ⟨c, hc1, hc⟩ := h.near
  obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
  obtain ⟨σ, hσ, h1, h2⟩ := isAutomorphism_inv hδ₀.1
  have hinv : ∀ y, δ⁻¹ y = δ.symm y := fun y => rfl
  refine ⟨fun y => ?_, fun g => ?_, fun y => ?_, ⟨c, hc1, fun y hy => ?_⟩,
    ⟨σ, isDeckTransformation_inv _ _ hδ₀ hσ h1 h2, fun y f f' g hf hf' hy => ?_⟩⟩
  · rw [hinv, ← h.iso, RingEquiv.apply_symm_apply]
  · rw [hinv, RingEquiv.symm_apply_eq, h.isInvariant]
  · have := h.stab (δ.symm y); rw [RingEquiv.apply_symm_apply] at this; rw [hinv]; exact this.symm
  · rw [hinv]
    have e : ((δ (δ.symm y - y) : U.AA) : P) = (y : P) - δ y := by
      rw [map_sub, RingEquiv.apply_symm_apply]; rfl
    have e2 : ‖(δ.symm y : P) - y‖ = ‖((δ.symm y - y : U.AA) : P)‖ := rfl
    rw [e2, ← h.iso, e, norm_sub_rev]
    exact hc y hy
  · rw [hinv]
    have hg : IsBounded g := hasBoundedCoeffs_of_lift Y hf
    have hmem : Y.ξ f' ∈ U.K' := by
      rw [← hK]; exact generator_mem_invariants Y _ f' hf'
    have hz := hi ⟨Y.ξ f', invariants_le U hmem⟩ f' f (comparison σ g) hf'
      (by rw [hf, comparison_inv_cancel hδ₀.1 hσ h1 hg]) rfl
    have : δ ⟨Y.ξ f', invariants_le U hmem⟩ = y := Subtype.ext (by rw [hz, hy])
    rw [← this, RingEquiv.symm_apply_apply]

lemma isNormalized_mkDelta [CompleteSpace P] (hK : Y.Kj = U.K') (hA : actionClosure U.K' (localRestriction η) = U.AA)
    (d : Y.Kj ≃+* Y.Kj) (hd : IsIsomorphic (L := localRestriction η) (degreeOverField hK d : U.K' →+* U.K'))
    (hd' : IsIsomorphic (L := localRestriction η) ((degreeOverField hK d).symm : U.K' →+* U.K')) {δ₀ : Fin j → series j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ < 1) (hE : BaseFieldExtension Y δ₀ d) :
    AdmissibleAction Y U (mkDiagonal hK hA d hd hd') := by
  have mK : ∀ {x : P}, x ∈ Y.Kj ↔ x ∈ U.K' := fun {x} => by rw [hK]
  refine ⟨mkDelta_norm hK hA d hd hd', smul_mkDelta_eq hK hA d hd hd', fun y => ⟨fun hy => ?_, fun hy => ?_⟩,
    ⟨Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀, hdisp, fun y hy => ?_⟩, ⟨δ₀, hδ₀, fun y f f' g hf hf' hy => ?_⟩⟩
  · rw [mkDelta_mem_invariants hK hA d hd hd' y ⟨y, mK.2 hy⟩ rfl]; exact mK.1 (d _).2
  · set w : Y.Kj := d.symm ⟨_, mK.2 hy⟩
    have hz : mkDiagonal hK hA d hd hd' ⟨w, invariants_le U (mK.1 w.2)⟩ = mkDiagonal hK hA d hd hd' y :=
      Subtype.ext (by rw [mkDelta_mem_invariants hK hA d hd hd' _ w rfl, RingEquiv.apply_symm_apply])
    rw [← (mkDiagonal hK hA d hd hd').injective hz]; exact mK.1 w.2
  · rw [mkDelta_mem_invariants hK hA d hd hd' y ⟨y, mK.2 hy⟩ rfl]
    exact hE.2.1 _
  · have hm : Y.ξ f ∈ Y.Kj := generator_mem_invariants Y g f hf
    rw [mkDelta_mem_invariants hK hA d hd hd' y ⟨_, hm⟩ hy]
    exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

def actingGroup (hD0 : DeckTransformationProperties Y.S₀ hj) (hK : Y.Kj = U.K') : Subgroup (U.AA ≃+* U.AA) where
  carrier := {δ | AdmissibleAction Y U δ}
  one_mem' := isNormalized_one
  mul_mem' := isNormalized_mul hD0
  inv_mem' := isNormalized_inv hK

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TorsorAction
