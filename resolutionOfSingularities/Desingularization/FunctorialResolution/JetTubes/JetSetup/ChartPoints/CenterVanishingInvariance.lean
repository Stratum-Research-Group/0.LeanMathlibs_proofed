import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints.TranslatedPatchMaps
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace HahnSeriesPoints

theorem away_lift_comp_apply {k B Λ Λ' : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing Λ] [Algebra k Λ]
    [CommRing Λ'] [Algebra k Λ'] (x : B) (ξ : B →ₐ[k] Λ) (ι : Λ →ₐ[k] Λ') (hu : IsUnit (ξ x))
    (hu' : IsUnit ((ι.comp ξ) x)) (w : Localization.Away x) :
    IsLocalization.Away.lift x hu' w = ι (IsLocalization.Away.lift x hu w) := by
  exact DFunLike.congr_fun (away_lift_comp x hu (ι : Λ →+* Λ') hu') w

end HahnSeriesPoints

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace ChartPoints

variable {D : S.PatchAtlas} {hρ : IsRepresentation S.ρ} {a a' : Fin D.numPatches} {R : Subalgebra k S.GroupFunctionField}

theorem firstCoefficient_eq_of_t_pow_eq_zero {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ) (h : S.tValue ξ ^ S.M = 0) :
    S.coefficientMapValues ξ = S.constantValues ξ := by
  funext l
  simp only [JetSetup.constantValues, h, zero_mul, add_zero]

private theorem representationEval_map_algHom {Λ₁ Λ₂ : Type u} [CommRing Λ₁] [Algebra k Λ₁] [CommRing Λ₂]
    [Algebra k Λ₂] (F : Λ₁ →ₐ[k] Λ₂) {r L : ℕ}
    (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GroupoidQuotient.GeneralLinearVariables r) k))
    (g : GL (Fin r) Λ₁) (u v : Λ₁ˣ) :
    (GroupoidQuotient.representationEval ρ g u v).map F =
      GroupoidQuotient.representationEval ρ (Matrix.GeneralLinearGroup.map (F : Λ₁ →+* Λ₂) g)
        (Units.map (F : Λ₁ →+* Λ₂).toMonoidHom u) (Units.map (F : Λ₁ →+* Λ₂).toMonoidHom v) := by
  ext i j
  simp only [GroupoidQuotient.representationEval, Matrix.map_apply]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext x
  rcases x with ij | ij | i
  · simp [Matrix.GeneralLinearGroup.map_apply]
  · simp [← map_inv, Matrix.GeneralLinearGroup.map_apply]
  · simp only [Sum.elim_inr, apply_ite F, Units.coe_map, Units.coe_map_inv]
    rfl

theorem inFrameLocus_of_translated_chart (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hL : S.LocalPointsLift) (hD : D.IsAdmissible)
    (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R)
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ψ : R →ₐ[k] Λ)
    {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (hPa : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf)
    {h' : MvPolynomial (Fin S.L) k} {hh' : S.baseEmbedding h' ≠ 0}
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))} {𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')}
    {b' : S.DilatationPolynomialRing h'} {hb' : toField hh' b' ≠ 0} {n' : ℕ} {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')}
    (hPa' : D.IsStandardPatch a' h' hh' φ' 𝔞' 𝔟' b' hb' n' jj' nf')
    (N : ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) ^ S.innerBound = 0) :
    (∀ s (hs : s ∈ D.centerSet a), (ψ.comp (patchRingToRing hR)) ⟨s, centerSet_subset_patchRing hD a hs⟩ = 0) ↔
      (∀ s (hs : s ∈ D.centerSet a'), (ψ.comp (translatedPatchMap hρ hα)) ⟨s, centerSet_subset_patchRing hD a' hs⟩ = 0) := by
  have hq : h ∈ S.quotientIdealA := hPa.1
  have hq' : h' ∈ S.quotientIdealA := hPa'.1
  have hBC := hPa.2.2.2.1
  have hBC' := hPa'.2.2.2.1
  have hb𝔟 : b ∈ 𝔟 := hPa.2.2.2.2.1
  have hb𝔟' : b' ∈ 𝔟' := hPa'.2.2.2.2.1
  have hX : D.patchRing a = localizedChart hh b := hPa.2.2.2.2.2.2.2.2.1
  have hX' : D.patchRing a' = localizedChart hh' b' := hPa'.2.2.2.2.2.2.2.2.1
  have hsp := hPa.2.2.2.2.2.2.2.2.2.2.1
  have hsp' := hPa'.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨φ₀, hC₀, hX₀, hsm₀, hsurj₀⟩ := h62.1 h hq
  obtain ⟨φ₀', hC₀', hX₀', hsm₀', hsurj₀'⟩ := h62.1 h' hq'
  have hφ₀ : S.IsCoordinateCompatible h φ₀ := ⟨hC₀, hX₀⟩
  have hφ₀' : S.IsCoordinateCompatible h' φ₀' := ⟨hC₀', hX₀'⟩
  have N' := translated_t_pow_eq_zero_of_t_pow_eq_zero hR hα ψ N
  rw [centerSet_vanishes_iff_standard_center_vanishes hD hX hsp,
    centerSet_vanishes_iff_standard_center_vanishes hD hX' hsp']
  have ht₁ : (ψ.comp (patchRingToRing hR)) ⟨S.tCoordinate ^ S.innerBound, pow_mem (tCoordinate_mem_patchRing a) _⟩ = 0 := by
    have e : (⟨S.tCoordinate ^ S.innerBound, pow_mem (tCoordinate_mem_patchRing a) _⟩ : D.patchRing a) =
        ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩ ^ S.innerBound := Subtype.ext (by simp)
    rw [e, map_pow]
    exact N
  have ht₂ : (ψ.comp (translatedPatchMap hρ hα)) ⟨S.tCoordinate ^ S.innerBound, pow_mem (tCoordinate_mem_patchRing a') _⟩ = 0 := by
    have e : (⟨S.tCoordinate ^ S.innerBound, pow_mem (tCoordinate_mem_patchRing a') _⟩ : D.patchRing a') =
        ⟨S.tCoordinate, tCoordinate_mem_patchRing a'⟩ ^ S.innerBound := Subtype.ext (by simp)
    rw [e, map_pow]
    exact N'
  rw [ht₁, ht₂]
  simp only [true_and]
  obtain ⟨Λ₁, _, _, _, ι₁, ξ₁, hu₁, hι₁, hl₁⟩ := hL h hq φ₀ hφ₀ hsm₀ hsurj₀ Λ (((ψ.comp (patchRingToRing hR)).comp (Subalgebra.inclusion hX.ge)).comp (patchRestriction hh b))
  obtain ⟨Λ₂, _, _, _, ι₂, ξ₂, hu₂, hι₂, hl₂⟩ :=
    hL h' hq' φ₀' hφ₀' hsm₀' hsurj₀' Λ₁ ((ι₁.comp ((ψ.comp (translatedPatchMap hρ hα)).comp (Subalgebra.inclusion hX'.ge))).comp (patchRestriction hh' b'))
  have hFi : Function.Injective (ι₂.comp ι₁) := hι₂.comp hι₁
  have hu₁' : IsUnit ((ι₂.comp ξ₁) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := hu₁.map ι₂
  have hl₁' : (IsLocalization.Away.lift _ hu₁').comp φ₀ =
      ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).comp ((((ψ.comp (patchRingToRing hR)).comp (Subalgebra.inclusion hX.ge)).comp (patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] Λ) :
        S.DilatationPolynomialRing h →+* Λ) := by
    refine RingHom.ext fun z => ?_
    have e := DFunLike.congr_fun hl₁ z
    simp only [RingHom.comp_apply] at e ⊢
    rw [HahnSeriesPoints.away_lift_comp_apply _ ξ₁ ι₂ hu₁ hu₁', e]
    rfl
  have hl₂' : (IsLocalization.Away.lift _ hu₂).comp φ₀' =
      ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).comp ((((ψ.comp (translatedPatchMap hρ hα)).comp (Subalgebra.inclusion hX'.ge)).comp (patchRestriction hh' b') : S.DilatationPolynomialRing h' →ₐ[k] Λ) :
        S.DilatationPolynomialRing h' →+* Λ) := by
    rw [hl₂]
    rfl
  have e₁ := inFrameLocus_of_chart (φ := φ₀) (θ := ((ψ.comp (patchRingToRing hR)).comp (Subalgebra.inclusion hX.ge))) (ι := ι₂.comp ι₁) (ξ := ι₂.comp ξ₁) (hu := hu₁') hφ₀ hl₁'
    (hBC φ₀ hφ₀) hb𝔟 hb hFi N
  have e₂ := inFrameLocus_of_chart (φ := φ₀') (θ := ((ψ.comp (translatedPatchMap hρ hα)).comp (Subalgebra.inclusion hX'.ge))) (ι := ι₂.comp ι₁) (ξ := ξ₂) (hu := hu₂) hφ₀' hl₂'
    (hBC' φ₀' hφ₀') hb𝔟' hb' hFi N'
  rw [← e₁, ← e₂]
  have hPt : (WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ) (Sum.inr (Sum.inl ())) ^ S.M = 0 := pow_eq_zero_of_le S.innerBound_le N
  have vt₁ : S.tValue (ι₂.comp ξ₁) = (ι₂.comp ι₁) ((WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ) (Sum.inr (Sum.inl ()))) :=
    frame_tValue_eq_of_compatible φ₀ _ (ι₂.comp ι₁) (ι₂.comp ξ₁) hu₁' hφ₀ hl₁'
  have vt₂ : S.tValue ξ₂ = ((Units.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).toMonoidHom (WeightComponents.firstUnitPoint (groupRing_le_of_patchRing_le hR) ψ)) : Λ₂) * S.tValue (ι₂.comp ξ₁) := by
    rw [frame_tValue_eq_of_compatible φ₀' _ (ι₂.comp ι₁) ξ₂ hu₂ hφ₀' hl₂', vt₁, Units.coe_map]
    refine (congrArg (ι₂.comp ι₁) (translated_t_eq_unit_mul hR hα ψ)).trans ?_
    exact map_mul _ _ _
  have ht : S.tValue (ι₂.comp ξ₁) ^ S.innerBound = 0 := by
    rw [vt₁, ← map_pow]
    exact (congrArg (ι₂.comp ι₁) N).trans (map_zero _)
  have tM₁ : S.tValue (ι₂.comp ξ₁) ^ S.M = 0 := by
    rw [vt₁, ← map_pow, hPt, map_zero]
  have tM₂ : S.tValue ξ₂ ^ S.M = 0 := by
    rw [vt₂, mul_pow, tM₁, mul_zero]
  have hc₁ : S.constantValues (ι₂.comp ξ₁) = (ι₂.comp ι₁) ∘ ((WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ) ∘ Sum.inl) :=
    funext fun l => frame_coord_eq_of_compatible φ₀ _ (ι₂.comp ι₁) (ι₂.comp ξ₁) hu₁' hφ₀ hl₁' l
  have hc₂ : S.constantValues ξ₂ = (ι₂.comp ι₁) ∘ ((GroupoidQuotient.representationEval S.ρ
      (WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ) (WeightComponents.firstUnitPoint (groupRing_le_of_patchRing_le hR) ψ)
      (WeightComponents.secondUnitPoint (groupRing_le_of_patchRing_le hR) ψ)).mulVec ((WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ) ∘ Sum.inl)) := by
    funext l
    rw [frame_coord_eq_of_compatible φ₀' _ (ι₂.comp ι₁) ξ₂ hu₂ hφ₀' hl₂' l]
    refine (congrArg (ι₂.comp ι₁) (apply_translatedPatchMap_coord hR hα ψ (Sum.inl l) _)).trans ?_
    simp only [WeightComponents.actionOnPoints, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
      hPt, mul_zero, zero_mul, add_zero, Function.comp_apply]
  have hx₁ : S.xValues (ι₂.comp ξ₁) = (ι₂.comp ι₁) ∘ ((WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ) ∘ Sum.inr ∘ Sum.inr) :=
    funext fun j => frame_xValue_eq_of_compatible φ₀ _ (ι₂.comp ι₁) (ι₂.comp ξ₁) hu₁' hφ₀ hl₁' j
  have hg : (↑(WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ)⁻¹ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ).map (ι₂.comp ι₁) =
      ↑((Matrix.GeneralLinearGroup.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂) (WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ)))⁻¹ := by
    ext i j
    rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
    rfl
  have hcmv : S.coefficientMapValues ξ₂ =
      (GroupoidQuotient.representationEval S.ρ (Matrix.GeneralLinearGroup.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂) (WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ)) (Units.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).toMonoidHom (WeightComponents.firstUnitPoint (groupRing_le_of_patchRing_le hR) ψ)) (Units.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).toMonoidHom (WeightComponents.secondUnitPoint (groupRing_le_of_patchRing_le hR) ψ))).mulVec (S.coefficientMapValues (ι₂.comp ξ₁)) := by
    rw [firstCoefficient_eq_of_t_pow_eq_zero ξ₂ tM₂, firstCoefficient_eq_of_t_pow_eq_zero (ι₂.comp ξ₁) tM₁, hc₁, hc₂]
    funext l
    rw [Function.comp_apply]
    refine (RingHom.map_mulVec ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂) _ _ l).trans ?_
    rw [← representationEval_map_algHom (ι₂.comp ι₁)]
    rfl
  have hx : S.xValues ξ₂ = Matrix.vecMul (S.xValues (ι₂.comp ξ₁)) ↑((Matrix.GeneralLinearGroup.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂) (WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ)))⁻¹ := by
    funext j
    rw [frame_xValue_eq_of_compatible φ₀' _ (ι₂.comp ι₁) ξ₂ hu₂ hφ₀' hl₂' j, hx₁, ← hg]
    refine (congrArg (ι₂.comp ι₁) (apply_translatedPatchMap_coord hR hα ψ (Sum.inr (Sum.inr j)) _)).trans ?_
    simp only [WeightComponents.actionOnPoints, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
      hPt, mul_zero, zero_mul, add_zero]
    exact RingHom.map_vecMul ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂) _ _ j
  exact h63a Λ₂ (ι₂.comp ξ₁) ξ₂ (Matrix.GeneralLinearGroup.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂) (WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ)) (Units.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).toMonoidHom (WeightComponents.firstUnitPoint (groupRing_le_of_patchRing_le hR) ψ)) (Units.map ((ι₂.comp ι₁ : Λ →ₐ[k] Λ₂) : Λ →+* Λ₂).toMonoidHom (WeightComponents.secondUnitPoint (groupRing_le_of_patchRing_le hR) ψ)) ht vt₂ hcmv hx

end ChartPoints

open _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints in
theorem centerVanishing_coaction_invariant (hρ : IsRepresentation S.ρ) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hL : S.LocalPointsLift) (hA0 : S.CoactionPreservesBaseAlgebra hρ) :
    S.CenterVanishingCoactionInvariant hρ := by
  intro D hD hF a a' R hR hp Λ _ _ _ ψ
  have hα := coaction_mem_of_inv_translatedDenominator_mem hA0 hD hF hR hp
  have hN₁ := t_pow_eq_zero_of_center_vanishes hD hR ψ
  have hN₂ := t_pow_eq_zero_of_translated_center_vanishes hD hR hα ψ
  rcases hF a with hT | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hPa⟩
  · exact ⟨fun H => (false_of_isTrivialPatch_of_t_pow_eq_zero hR ψ hT (hN₁ H)).elim,
      fun H => (false_of_isTrivialPatch_of_t_pow_eq_zero hR ψ hT (hN₂ H)).elim⟩
  rcases hF a' with hT' | ⟨h', hh', φ', 𝔞', 𝔟', b', hb', n', jj', nf', hPa'⟩
  · exact ⟨fun H => (false_of_translated_isTrivialPatch hD hR hp hα ψ hT' (hN₁ H)).elim,
      fun H => (false_of_translated_isTrivialPatch hD hR hp hα ψ hT' (hN₂ H)).elim⟩
  constructor
  · intro H
    have key := (inFrameLocus_of_translated_chart h62 h63a hL hD hR hα ψ hPa hPa' (hN₁ H)).1
      (fun s hs => H s hs (patchRingToRing hR ⟨s, centerSet_subset_patchRing hD a hs⟩).2)
    intro s hs hs'
    exact key s hs
  · intro H
    have key := (inFrameLocus_of_translated_chart h62 h63a hL hD hR hα ψ hPa hPa' (hN₂ H)).2
      (fun s hs => H s hs (translatedPatchMap hρ hα ⟨s, centerSet_subset_patchRing hD a' hs⟩).2)
    intro s hs hs'
    exact key s hs

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
