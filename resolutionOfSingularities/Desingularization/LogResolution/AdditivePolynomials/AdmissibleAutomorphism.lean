import Desingularization.LogResolution.AdditivePolynomials.DeckTransformationInverse
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n}

noncomputable def autOfSubfieldEquiv {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j} [CompleteSpace P]
    (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (d : Y.Kj ≃+* Y.Kj) (hd : IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K'))
    (hd' : IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K')) : U.AA ≃+* U.AA :=
  ((RingEquiv.subringCongr hA).symm.trans (closureExtensionEquiv (transportEquiv hK d) hd hd')).trans
    (RingEquiv.subringCongr hA)

section
variable {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j} [CompleteSpace P] (hK : Y.Kj = U.K')
  (hA : combinationClosure U.K' (rangeSubring η) = U.AA) (d : Y.Kj ≃+* Y.Kj)
  (hd : IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K'))
  (hd' : IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K'))

lemma autOfSubfieldEquiv_apply_eq_closureExtensionHom (y : U.AA) :
    (autOfSubfieldEquiv hK hA d hd hd' y : P) = (closureExtensionHom hd ((RingEquiv.subringCongr hA).symm y) : P) := rfl

lemma norm_autOfSubfieldEquiv_apply (y : U.AA) : ‖(autOfSubfieldEquiv hK hA d hd hd' y : P)‖ = ‖(y : P)‖ := by
  rw [autOfSubfieldEquiv_apply_eq_closureExtensionHom]; exact norm_closureExtensionHom hd _

lemma autOfSubfieldEquiv_apply_of_eq (y : U.AA) (x : Y.Kj) (hx : (y : P) = x) : (autOfSubfieldEquiv hK hA d hd hd' y : P) = d x := by
  rw [autOfSubfieldEquiv_apply_eq_closureExtensionHom, closureExtensionHom_of_eq_scalar hd _ (RingEquiv.subfieldCongr hK x) hx]
  exact transportEquiv_apply hK d _ x rfl

lemma autOfSubfieldEquiv_apply_map (g : K) : autOfSubfieldEquiv hK hA d hd hd' ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩ :=
  Subtype.ext (by rw [autOfSubfieldEquiv_apply_eq_closureExtensionHom]; exact closureExtensionHom_of_eq_invariant hd _ ⟨η g, g, rfl⟩ rfl)
end

variable (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j)

def IsInducedByDeck (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (δ : U.AA ≃+* U.AA) : Prop :=
  ∀ (y : U.AA) (f f' : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g →
    (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) → (y : P) = Y.ξ f → (δ y : P) = Y.ξ f'

structure IsAdmissibleAut (δ : U.AA ≃+* U.AA) : Prop where
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  fixes_range : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  stab : ∀ y : U.AA, (y : P) ∈ U.K' ↔ (δ y : P) ∈ U.K'
  near : ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖
  deck : ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsInducedByDeck Y U δ₀ δ

variable {Y U}

lemma isAdmissibleAut_one : IsAdmissibleAut Y U 1 := by
  have : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  refine ⟨fun y => rfl, fun g => rfl, fun y => Iff.rfl, ⟨0, by norm_num, fun y _ => by simp⟩,
    ⟨fun m => X m, isDeckTransformation_X _ _, fun y f f' g hf hf' hy => ?_⟩⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, ← hf] at hf'
  have : f' = f := Subtype.ext hf'
  rw [this, ← hy]; rfl

lemma isAdmissibleAut_mul (hD0 : DeckTransformProperties Y.S₀ hj) {δ δ' : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (h' : IsAdmissibleAut Y U δ') :
    IsAdmissibleAut Y U (δ * δ') := by
  have : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  obtain ⟨c, hc1, hc⟩ := h.near
  obtain ⟨c', hc1', hc'⟩ := h'.near
  obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
  obtain ⟨δ₀', hδ₀', hi'⟩ := h'.deck
  refine ⟨fun y => ?_, fun g => ?_, fun y => ?_, ⟨max c c', max_lt hc1 hc1', fun y hy => ?_⟩,
    ⟨fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (δ₀' m), hD0.mul _ _ hδ₀ hδ₀', fun y f f' g hf hf' hy => ?_⟩⟩
  · show ‖(δ (δ' y) : P)‖ = _; rw [h.iso, h'.iso]
  · show δ (δ' _) = _; rw [h'.fixes_range, h.fixes_range]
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
    have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_coe_eq_baseToAll Y hf
    have hg1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀' g) := hasBoundedCoeffs_comp_of_isPolydiscAutomorphism hδ₀'.1 hg
    have e1 := hi' y f (ofBoundedBaseSeries Y hg1) g hf rfl hy
    have e2 := hi (δ' y) (ofBoundedBaseSeries Y hg1) (ofBoundedBaseSeries Y (hasBoundedCoeffs_comp_of_isPolydiscAutomorphism hδ₀.1 hg1)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀' g) rfl rfl e1
    rw [e2]; congr 1; apply Subtype.ext
    rw [coe_ofBoundedBaseSeries, hf', comp_comp_of_isPolydiscAutomorphism hδ₀.1 hδ₀'.1 hg]

lemma isAdmissibleAut_inv (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : IsAdmissibleAut Y U δ⁻¹ := by
  have : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  obtain ⟨c, hc1, hc⟩ := h.near
  obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ₀.1
  have hinv : ∀ y, δ⁻¹ y = δ.symm y := fun y => rfl
  refine ⟨fun y => ?_, fun g => ?_, fun y => ?_, ⟨c, hc1, fun y hy => ?_⟩,
    ⟨σ, isDeckTransformation_of_inverse _ _ hδ₀ hσ h1 h2, fun y f f' g hf hf' hy => ?_⟩⟩
  · rw [hinv, ← h.iso, RingEquiv.apply_symm_apply]
  · rw [hinv, RingEquiv.symm_apply_eq, h.fixes_range]
  · have := h.stab (δ.symm y); rw [RingEquiv.apply_symm_apply] at this; rw [hinv]; exact this.symm
  · rw [hinv]
    have e : ((δ (δ.symm y - y) : U.AA) : P) = (y : P) - δ y := by
      rw [map_sub, RingEquiv.apply_symm_apply]; rfl
    have e2 : ‖(δ.symm y : P) - y‖ = ‖((δ.symm y - y : U.AA) : P)‖ := rfl
    rw [e2, ← h.iso, e, norm_sub_rev]
    exact hc y hy
  · rw [hinv]
    have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_coe_eq_baseToAll Y hf
    have hmem : Y.ξ f' ∈ U.K' := by
      rw [← hK]; exact boundedEval_mem_coeffField_of_eq_baseToAll Y _ f' hf'
    have hz := hi ⟨Y.ξ f', mem_adjoinRangeClosure_of_mem_coeffField U hmem⟩ f' f (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ g) hf'
      (by rw [hf, comp_comp_eq_self_of_comp_eq_X hδ₀.1 hσ h1 hg]) rfl
    have : δ ⟨Y.ξ f', mem_adjoinRangeClosure_of_mem_coeffField U hmem⟩ = y := Subtype.ext (by rw [hz, hy])
    rw [← this, RingEquiv.symm_apply_apply]

lemma isAdmissibleAut_autOfSubfieldEquiv [CompleteSpace P] (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (d : Y.Kj ≃+* Y.Kj) (hd : IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K'))
    (hd' : IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K')) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : displacement δ₀ < 1) (hE : IsIsometricExtensionOfDeck Y δ₀ d) :
    IsAdmissibleAut Y U (autOfSubfieldEquiv hK hA d hd hd') := by
  have mK : ∀ {x : P}, x ∈ Y.Kj ↔ x ∈ U.K' := fun {x} => by rw [hK]
  refine ⟨norm_autOfSubfieldEquiv_apply hK hA d hd hd', autOfSubfieldEquiv_apply_map hK hA d hd hd', fun y => ⟨fun hy => ?_, fun hy => ?_⟩,
    ⟨displacement δ₀, hdisp, fun y hy => ?_⟩, ⟨δ₀, hδ₀, fun y f f' g hf hf' hy => ?_⟩⟩
  · rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨y, mK.2 hy⟩ rfl]; exact mK.1 (d _).2
  · set w : Y.Kj := d.symm ⟨_, mK.2 hy⟩
    have hz : autOfSubfieldEquiv hK hA d hd hd' ⟨w, mem_adjoinRangeClosure_of_mem_coeffField U (mK.1 w.2)⟩ = autOfSubfieldEquiv hK hA d hd hd' y :=
      Subtype.ext (by rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' _ w rfl, RingEquiv.apply_symm_apply])
    rw [← (autOfSubfieldEquiv hK hA d hd hd').injective hz]; exact mK.1 w.2
  · rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨y, mK.2 hy⟩ rfl]
    exact hE.2.1 _
  · have hm : Y.ξ f ∈ Y.Kj := boundedEval_mem_coeffField_of_eq_baseToAll Y g f hf
    rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨_, hm⟩ hy]
    exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

def admissibleAutSubgroup (hD0 : DeckTransformProperties Y.S₀ hj) (hK : Y.Kj = U.K') : Subgroup (U.AA ≃+* U.AA) where
  carrier := {δ | IsAdmissibleAut Y U δ}
  one_mem' := isAdmissibleAut_one
  mul_mem' := isAdmissibleAut_mul hD0
  inv_mem' := isAdmissibleAut_inv hK

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
