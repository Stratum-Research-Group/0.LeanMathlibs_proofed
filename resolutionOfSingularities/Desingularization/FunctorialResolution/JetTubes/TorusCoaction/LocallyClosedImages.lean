import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.TorusActions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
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
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {hρ : IsRepresentation S.ρ}
  {h : MvPolynomial (Fin S.L) k} {wh : CharacterLattice S.jetData.rank}
  {hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h)}

def MapsToLocallyClosed {Λ : Type u} [CommRing Λ] (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (g : S.DilatationPolynomialRing h →+* Λ) : Prop :=
  𝔞 ≤ RingHom.ker g ∧ Ideal.map g 𝔟 = ⊤

abbrev chartCoord (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (h : MvPolynomial (Fin S.L) k) (l : Fin S.L) : S.DilatationPolynomialRing h :=
  MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.X (Sum.inl l))))

theorem map_eq_top_iff_exists_isUnit {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (g : S.DilatationPolynomialRing h →+* Λ) (𝔟 : Ideal (S.DilatationPolynomialRing h)) :
    Ideal.map g 𝔟 = ⊤ ↔ ∃ b ∈ 𝔟, IsUnit (g b) := by
  constructor
  · intro htop
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hle : Ideal.map g 𝔟 ≤ IsLocalRing.maximalIdeal Λ := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      exact (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hne b hb))
    rw [htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top (top_le_iff.1 hle)
  · rintro ⟨b, hb, hu⟩
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem g hb) hu

theorem MapsToLocallyClosed.comp {Λ Λ' : Type u} [CommRing Λ] [CommRing Λ'] {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} {g : S.DilatationPolynomialRing h →+* Λ}
    (hg : MapsToLocallyClosed 𝔞 𝔟 g) (ι : Λ →+* Λ') : MapsToLocallyClosed 𝔞 𝔟 (ι.comp g) := by
  unfold MapsToLocallyClosed at hg ⊢
  obtain ⟨hker, htop⟩ := hg
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, (RingHom.mem_ker).1 (hker hx), map_zero]
  · rw [← Ideal.map_map, htop, Ideal.map_top]

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ]

theorem lift_comp_T {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) :
    (IsLocalization.Away.lift _ hu).comp φ (S.chartParameter h) = S.tValue ξ := by
  have hc := hφ
  unfold JetSetup.IsCoordinateCompatible at hc
  rw [RingHom.comp_apply]
  unfold JetSetup.chartParameter
  rw [hc.1 S.parameterVariable, IsLocalization.Away.lift_eq]
  simp [JetSetup.parameterSubstitution, JetSetup.parameterVariable, JetSetup.tValue]

theorem lift_comp_chartCoord {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (l : Fin S.L) :
    (IsLocalization.Away.lift _ hu).comp φ (chartCoord S h l) = S.constantValues ξ l := by
  have hc := hφ
  unfold JetSetup.IsCoordinateCompatible at hc
  rw [RingHom.comp_apply, chartCoord, hc.1 (MvPolynomial.X (Sum.inl l)), IsLocalization.Away.lift_eq]
  simp [JetSetup.parameterSubstitution, JetSetup.constantValues, JetSetup.coefficientMapValues,
    JetSetup.tValue, JetSetup.aValues]

theorem lift_comp_X {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (j : Fin S.jetData.rank) :
    (IsLocalization.Away.lift _ hu).comp φ (MvPolynomial.X j) = S.xValues ξ j := by
  have hc := hφ
  unfold JetSetup.IsCoordinateCompatible at hc
  rw [RingHom.comp_apply, hc.2 j, IsLocalization.Away.lift_eq]
  simp [JetSetup.xValues]

theorem tval_eq_of_lift_comp {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) {G : S.DilatationPolynomialRing h →+* Λ}
    (e : (IsLocalization.Away.lift _ hu).comp φ = G) : S.tValue ξ = G (S.chartParameter h) := by
  rw [← e, lift_comp_T hφ ξ hu]

theorem coordVal_eq_of_lift_comp {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) {G : S.DilatationPolynomialRing h →+* Λ}
    (e : (IsLocalization.Away.lift _ hu).comp φ = G) (hM : S.tValue ξ ^ S.M = 0) (l : Fin S.L) :
    S.coefficientMapValues ξ l = G (chartCoord S h l) := by
  rw [← e, lift_comp_chartCoord hφ ξ hu l, JetSetup.constantValues, hM, zero_mul, add_zero]

theorem xval_eq_of_lift_comp {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) {G : S.DilatationPolynomialRing h →+* Λ}
    (e : (IsLocalization.Away.lift _ hu).comp φ = G) (j : Fin S.jetData.rank) : S.xValues ξ j = G (MvPolynomial.X j) := by
  rw [← e, lift_comp_X hφ ξ hu j]

theorem lift_comp_algHom {R L P P' : Type*} [CommRing R] [CommRing L] [Algebra R L] [CommRing P] [CommRing P']
    [Algebra k R] [Algebra k P] [Algebra k P'] (x : R) [IsLocalization.Away x L] (g : R →ₐ[k] P) (f : P →ₐ[k] P')
    (hg : IsUnit (g x)) (hfg : IsUnit ((f.comp g) x)) :
    IsLocalization.Away.lift (S := L) x hfg = (f : P →+* P').comp (IsLocalization.Away.lift (S := L) x hg) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers x) ?_
  ext r
  simp [IsLocalization.Away.lift_eq]

set_option maxHeartbeats 4000000 in
variable (S hρ h hwh) in
theorem exists_extension_mapsToLocallyClosed_torusAction_iff (hLift : S.LocalPointsLift) (h63 : S.FormalFiberInvariance) (hh : h ∈ S.quotientIdealA)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (hφ : S.IsCoordinateCompatible h φ)
    (hsm : φ.Smooth) (hsurj : Function.Surjective (PrimeSpectrum.comap φ)) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    (hchar : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (y : S.DilatationPolynomialRing h →ₐ[k] Λ)
    (s : Fin (S.jetData.rank + 2) → Λˣ) (hT : y (S.chartParameter h) ^ S.innerBound = 0) :
    ∃ (Λ'' : Type u) (_ : CommRing Λ'') (_ : IsLocalRing Λ'') (_ : Algebra k Λ'') (ι : Λ →ₐ[k] Λ''),
      Function.Injective ι ∧
      (MapsToLocallyClosed 𝔞 𝔟 ((ι : Λ →+* Λ'').comp (y : S.DilatationPolynomialRing h →+* Λ)) ↔
        MapsToLocallyClosed 𝔞 𝔟 ((ι : Λ →+* Λ'').comp (torusAction S hρ h hwh s y : S.DilatationPolynomialRing h →+* Λ))) := by
  classical
  obtain ⟨Λ', _, _, _, ι₁, ξ₁, hu₁, hι₁, e₁⟩ := hLift h hh φ hφ hsm hsurj Λ y
  obtain ⟨Λ'', _, _, _, ι₂, ξ₂, hu₂, hι₂, e₂⟩ :=
    hLift h hh φ hφ hsm hsurj Λ' (ι₁.comp (torusAction S hρ h hwh s y))
  refine ⟨Λ'', inferInstance, inferInstance, inferInstance, ι₂.comp ι₁, hι₂.comp hι₁, ?_⟩
  set ι : Λ →ₐ[k] Λ'' := ι₂.comp ι₁ with hιdef
  set G₁ : S.DilatationPolynomialRing h →+* Λ'' := (ι : Λ →+* Λ'').comp (y : S.DilatationPolynomialRing h →+* Λ) with hG₁
  set G₂ : S.DilatationPolynomialRing h →+* Λ'' :=
    (ι : Λ →+* Λ'').comp (torusAction S hρ h hwh s y : S.DilatationPolynomialRing h →+* Λ) with hG₂
  have hu₁' : IsUnit ((ι₂.comp ξ₁) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := hu₁.map ι₂
  have e₁' : (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu₁').comp φ = G₁ := by
    rw [lift_comp_algHom (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) ξ₁ ι₂ hu₁ hu₁', RingHom.comp_assoc, e₁]
    rfl
  have e₂' : (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu₂).comp φ = G₂ := by
    rw [e₂]
    rfl
  have hι_unit : ∀ w : Λˣ, ι (w : Λ) = ((Units.map (ι : Λ →* Λ'') w : Λ''ˣ) : Λ'') := fun w => rfl
  set s'' : Fin (S.jetData.rank + 2) → Λ''ˣ := fun a => Units.map (ι : Λ →* Λ'') (s a) with hs''
  have ht₁ : S.tValue (ι₂.comp ξ₁) = ι (y (S.chartParameter h)) :=
    tval_eq_of_lift_comp hφ (ι₂.comp ξ₁) hu₁' e₁'
  have ht₂ : S.tValue ξ₂ = (s'' (Fin.natAdd S.jetData.rank 0) : Λ'') * S.tValue (ι₂.comp ξ₁) := by
    rw [tval_eq_of_lift_comp hφ ξ₂ hu₂ e₂', ht₁, hG₂, RingHom.comp_apply]
    erw [torusAction_T S hρ h hwh s y, map_mul]
    rfl
  have hN₁ : S.tValue (ι₂.comp ξ₁) ^ S.innerBound = 0 := by
    rw [ht₁, ← map_pow, hT, map_zero]
  have hN₂ : S.tValue ξ₂ ^ S.innerBound = 0 := by
    rw [ht₂, mul_pow, hN₁, mul_zero]
  have hM₁ : S.tValue (ι₂.comp ξ₁) ^ S.M = 0 := pow_eq_zero_of_le S.innerBound_le hN₁
  have hM₂ : S.tValue ξ₂ ^ S.M = 0 := pow_eq_zero_of_le S.innerBound_le hN₂
  have hcoef : S.coefficientMapValues ξ₂ =
      (representationEval S.ρ (CharacterGradings.diagonalUnits s'') (s'' (Fin.natAdd S.jetData.rank 0))
        (s'' (Fin.natAdd S.jetData.rank 1))).mulVec (S.coefficientMapValues (ι₂.comp ξ₁)) := by
    rw [rep_torus_eq_diagonal S hρ s'']
    funext l
    rw [Matrix.mulVec_diagonal, coordVal_eq_of_lift_comp hφ ξ₂ hu₂ e₂' hM₂ l,
      coordVal_eq_of_lift_comp hφ (ι₂.comp ξ₁) hu₁' e₁' hM₁ l, diagonal_entry_eq_prod_pow_coordWeight S hρ s'' l]
    have hTC : torusAction S hρ h hwh s y (chartCoord S h l) =
        ((∏ a, s a ^ coordWeight S hρ l a : Λˣ) : Λ) * y (chartCoord S h l) :=
      torusAction_C_X_inl S hρ h hwh s y l
    have hpr : ι ((∏ a, s a ^ coordWeight S hρ l a : Λˣ) : Λ) = ((∏ a, s'' a ^ coordWeight S hρ l a : Λ''ˣ) : Λ'') := by
      rw [hι_unit, map_prod]
      simp only [map_zpow, hs'']
    show ι (torusAction S hρ h hwh s y (chartCoord S h l)) =
      ((∏ a, s'' a ^ coordWeight S hρ l a : Λ''ˣ) : Λ'') * ι (y (chartCoord S h l))
    rw [hTC, map_mul, hpr]
  have hx : S.xValues ξ₂ = Matrix.vecMul (S.xValues (ι₂.comp ξ₁)) ((CharacterGradings.diagonalUnits s'')⁻¹ : GL (Fin S.jetData.rank) Λ'') := by
    have hinv : (((CharacterGradings.diagonalUnits s'')⁻¹ : GL (Fin S.jetData.rank) Λ'') : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ'') =
        Matrix.diagonal fun a => (((s'' (Fin.castAdd 2 a))⁻¹ : Λ''ˣ) : Λ'') := rfl
    rw [hinv]
    funext j
    rw [Matrix.vecMul_diagonal, xval_eq_of_lift_comp hφ ξ₂ hu₂ e₂' j, xval_eq_of_lift_comp hφ (ι₂.comp ξ₁) hu₁' e₁' j]
    have hTX : torusAction S hρ h hwh s y (MvPolynomial.X j) =
        (((s (Fin.castAdd 2 j))⁻¹ : Λˣ) : Λ) * y (MvPolynomial.X j) :=
      torusAction_X S hρ h hwh s y j
    show ι (torusAction S hρ h hwh s y (MvPolynomial.X j)) =
      ι (y (MvPolynomial.X j)) * (((s'' (Fin.castAdd 2 j))⁻¹ : Λ''ˣ) : Λ'')
    rw [hTX, map_mul, mul_comm]
    rfl
  have hc := hchar
  unfold JetSetup.BlowupChartCharacterizesFrameLocus at hc
  have hf := h63
  unfold JetSetup.FormalFiberInvariance at hf
  have A₁ := hc Λ'' (ι₂.comp ξ₁) hu₁' hN₁
  have A₂ := hc Λ'' ξ₂ hu₂ hN₂
  rw [e₁'] at A₁
  rw [e₂'] at A₂
  have B := hf Λ'' (ι₂.comp ξ₁) ξ₂ (CharacterGradings.diagonalUnits s'') (s'' (Fin.natAdd S.jetData.rank 0))
    (s'' (Fin.natAdd S.jetData.rank 1)) hN₁ ht₂ hcoef hx
  unfold MapsToLocallyClosed
  exact (A₁.symm.trans B).trans A₂

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
