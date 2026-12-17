import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.EquivariantSectionNorms
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.PointEvaluation.ChartEvaluation
import Desingularization.FunctorialResolution.JetTubes.WeightComponents.ActionOnPoints
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.NearOneExpansions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

def pointOnTargetChart (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ) {ι Λ : Type} [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField}
    {ci cj : Λ → ι} {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hch : Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover (extendedCoaction S.ρ hρ S.M) Ach ci cj hh) (w : Λ) {κ : Type u} [Field κ] [Algebra k κ]
    (ev : Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w) →ₐ[k] HahnRing κ) : Ach (cj w) →ₐ[k] HahnRing κ :=
  ev.comp (((extendedCoaction S.ρ hρ S.M).comp (Ach (cj w)).val).codRestrict _ (fun f => hch.action_mem w f f.2))

theorem pointOnTargetChart_apply (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ) {ι Λ : Type} [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField}
    {ci cj : Λ → ι} {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hch : Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover (extendedCoaction S.ρ hρ S.M) Ach ci cj hh) (w : Λ) {κ : Type u} [Field κ] [Algebra k κ]
    (ev : Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w) →ₐ[k] HahnRing κ) (f : Ach (cj w)) :
    pointOnTargetChart S hρ hch w ev f = ev ⟨extendedCoaction S.ρ hρ S.M f, hch.action_mem w f f.2⟩ := rfl

theorem supNorm_sections_eq_of_transition (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) {ι Λ : Type}
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (hact : Desingularization.FunctorialResolution.VectorExtensionGroup.IsRationalAction (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M))
    (hch : Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover (extendedCoaction S.ρ hρ S.M) Ach ci cj hh)
    (hcf : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (hcov : ∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (Ach i))
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (hER : S.EquivariantResolvingIdeal (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) F Ach ci cj hh J)
    (hcoh : S.SupNormsCoherent Ach hco J) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (i₀ : ι) (w : Λ) (y : Ach i₀ →ₐ[k] HahnRing κ) (y' : Ach (ci w) →ₐ[k] HahnRing κ)
    (ev : Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w) →ₐ[k] HahnRing κ)
    (hev : ∀ (a : Ach (ci w)) (ha : algebraMap S.AmbientFunctionField (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) a ∈
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w)), ev ⟨_, ha⟩ = y' a)
    (P' : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → HahnRing κ)
    (hbr : ∀ v' (hv : extendedCoaction S.ρ hρ S.M (S.ambientCoordinate v') ∈ Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w)),
      ev ⟨_, hv⟩ = P' v')
    (hy : ∀ v', y ⟨_, hco i₀ v'⟩ = P' v')
    (hTn : hahnNorm (y' ⟨_, hco (ci w) (Sum.inr (Sum.inl ()))⟩) = hahnNorm (y ⟨_, hco i₀ (Sum.inr (Sum.inl ()))⟩))
    (hT0 : 0 < hahnNorm (y ⟨_, hco i₀ (Sum.inr (Sum.inl ()))⟩)) (hT1 : hahnNorm (y ⟨_, hco i₀ (Sum.inr (Sum.inl ()))⟩) < 1) :
    setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} =
      setNorm y' {a : Ach (ci w) | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach (ci w))} := by
  set z := pointOnTargetChart S hρ hch w ev with hz_def
  have hz : ∀ (f : Ach (cj w)) (hf : extendedCoaction S.ρ hρ S.M f ∈
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w)),
      z f = ev ⟨_, hf⟩ := fun _ _ => rfl
  have hER' := hER
  unfold JetSetup.EquivariantResolvingIdeal at hER'
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.X J := by
    have hadm := hER'.1
    unfold Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal at hadm
    exact hadm.1
  have hstab := hER'.2.2.1
  have hcoh' := hcoh
  unfold JetSetup.SupNormsCoherent at hcoh'
  have step1 := hcoh' κ hκ i₀ (cj w) y z
    (fun v' => (hy v').trans (hbr v' (hch.action_mem w _ (hco (cj w) v'))).symm) hT0 hT1
  rw [step1]
  have hne : ∀ i, {a : Ach i | (a : S.AmbientFunctionField) ∈
      Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)}.Nonempty :=
    fun i => ⟨0, EquivariantChartValuations.zero_mem_sections hJ (hcf i).1 (hcf i).2⟩
  unfold setNorm
  apply le_antisymm
  · apply EquivariantChartValuations.sSup_norm_image_le z (hne _)
    intro f hf
    exact EquivariantChartValuations.norm_le_sSup_sections_of_chart_transition hch hstab w y' ev z hev hz f hf
  · apply EquivariantChartValuations.sSup_norm_image_le y' (hne _)
    intro g hg
    exact EquivariantChartValuations.norm_le_sSup_sections_of_chart_transition_symm F hact hch hcf hJ hstab w y' ev z hev hz g hg

def groupCoordinates (S : JetSetup k A K Q q m) {κ : Type u} [Field κ] (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (v : (HahnRing κ)ˣ)
    (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ) : Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank) → HahnRing κ
  | .linear a b => (g₀ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) a b
  | .firstTorus => 1
  | .secondTorus => v
  | .translation l => Sum.elim t₁ tx (finSumFinEquiv.symm l)

theorem isUnit_groupCoordinates_det_mul (S : JetSetup k A K Q q m) {κ : Type u} [Field κ] (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (v : (HahnRing κ)ˣ)
    (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ) :
    IsUnit ((Matrix.of fun a b => groupCoordinates S g₀ v t₁ tx (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate.linear a b)).det * groupCoordinates S g₀ v t₁ tx .firstTorus *
      groupCoordinates S g₀ v t₁ tx .secondTorus) := by
  show IsUnit ((Matrix.of fun a b => ((g₀ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) a b)).det * 1 *
    (v : HahnRing κ))
  rw [mul_one]
  exact (Matrix.isUnits_det_units g₀).mul v.isUnit

theorem parameterAlgebra_le_chart (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i)
    (i : ι) : WeightComponents.polynomialSubalgebra k S.L S.jetData.rank ≤ Ach i := by
  rintro _ ⟨f, rfl⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact (Ach i).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p x hp =>
    rw [map_mul]
    exact mul_mem hp (hco i x)

theorem eval_coaction_coordinates (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (i : ι) (hw : Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    {κ : Type u} [Field κ] [Algebra k κ] (y' : Ach i →ₐ[k] HahnRing κ) (p : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → HahnRing κ)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (hy' : ∀ w, y' ⟨_, hco i w⟩ = p w)
    (ev : Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw →ₐ[k] HahnRing κ)
    (h1 : ∀ (a : Ach i) (ha : algebraMap S.AmbientFunctionField (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) a ∈
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw), ev ⟨_, ha⟩ = y' a)
    (h2 : ∀ (x : Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank)) (hx : algebraMap (MvPolynomial (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank
        (S.L + S.jetData.rank)) S.AmbientFunctionField) (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (MvPolynomial.X x) ∈
        Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw), ev ⟨_, hx⟩ = groupCoordinates S g₀ v t₁ tx x)
    (v' : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)
    (hv : extendedCoaction S.ρ hρ S.M (S.ambientCoordinate v') ∈ Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw) :
    ev ⟨_, hv⟩ = S.actOnPoint g₀ 1 v t₁ tx p v' := by
  have hR : Desingularization.FunctorialResolution.VectorExtensionGroup.coordinateRing S.jetData.rank (S.L + S.jetData.rank)
      (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤
      Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i) hw := by
    have hle := parameterAlgebra_le_chart S Ach hco i
    intro x hx
    unfold Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing
    apply Algebra.subset_adjoin
    left
    unfold Desingularization.FunctorialResolution.VectorExtensionGroup.coordinateRing at hx ⊢
    exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.union_subset_union_left _ (Set.image_mono hle))) hx
  have key := WeightComponents.coaction_coordinate_at_point hR S.ρ hρ S.M ev v'
  have e1 : WeightComponents.groupPoint hR ev = g₀ := by
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    rw [WeightComponents.groupPoint_apply]
    exact h2 _ _
  have e2 : WeightComponents.firstUnitPoint hR ev = 1 := by
    apply Units.ext
    rw [WeightComponents.firstUnitPoint_val]
    exact h2 _ _
  have e3 : WeightComponents.secondUnitPoint hR ev = v := by
    apply Units.ext
    rw [WeightComponents.secondUnitPoint_val]
    exact h2 _ _
  have e4 : WeightComponents.firstTranslationPoint hR ev = t₁ := by
    funext j
    refine (h2 _ _).trans ?_
    simp [groupCoordinates]
  have e5 : WeightComponents.secondTranslationPoint hR ev = tx := by
    funext j
    refine (h2 _ _).trans ?_
    simp [groupCoordinates]
  have e6 : WeightComponents.coordinatePoint hR ev = p := by
    funext u
    exact (h1 ⟨_, hco i u⟩ _).trans (hy' u)
  refine key.trans ?_
  rw [e1, e2, e3, e4, e5, e6]
  rfl

theorem supNorm_sections_invariant_under_action (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) {ι Λ : Type}
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (hact : Desingularization.FunctorialResolution.VectorExtensionGroup.IsRationalAction (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M))
    (hch : Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover (extendedCoaction S.ρ hρ S.M) Ach ci cj hh)
    (hcf : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (hcov : ∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (Ach i))
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (hER : S.EquivariantResolvingIdeal (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) F Ach ci cj hh J)
    (hcoh : S.SupNormsCoherent Ach hco J) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (i₀ i₀' : ι) (y : Ach i₀ →ₐ[k] HahnRing κ) (y' : Ach i₀' →ₐ[k] HahnRing κ) (p : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → HahnRing κ)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (hy' : ∀ w, y' ⟨_, hco i₀' w⟩ = p w) (hy : ∀ w, y ⟨_, hco i₀ w⟩ = S.actOnPoint g₀ 1 v t₁ tx p w)
    (hT0 : 0 < hahnNorm (p (Sum.inr (Sum.inl ())))) (hT1 : hahnNorm (p (Sum.inr (Sum.inl ()))) < 1) :
    setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} =
      setNorm y' {a : Ach i₀' | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀')} := by
  obtain ⟨w, hw, ev, h1, h2⟩ := PointEvaluation.exists_chart_evaluation hch i₀' y' (groupCoordinates S g₀ v t₁ tx)
    (isUnit_groupCoordinates_det_mul S g₀ v t₁ tx)
  subst hw
  have hT : S.actOnPoint g₀ 1 v t₁ tx p (Sum.inr (Sum.inl ())) = p (Sum.inr (Sum.inl ())) := by
    rw [JetSetup.actionOnPoints_eq]
    simp [WeightComponents.actionOnPoints]
  refine supNorm_sections_eq_of_transition S hρ F Ach ci cj hh J hact hch hcf hcov hco hER hcoh hκ i₀ w y y' ev h1
    (S.actOnPoint g₀ 1 v t₁ tx p) ?_ hy ?_ ?_ ?_
  · intro v' hv
    exact eval_coaction_coordinates S hρ Ach hco (ci w) (hh w) y' p g₀ v t₁ tx hy' ev h1 h2 v' hv
  · rw [hy', hy, hT]
  · rw [hy, hT]
    exact hT0
  · rw [hy, hT]
    exact hT1

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
