import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.StabilityOfLocallyClosedImages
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

def saturation (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) : Ideal (S.DilatationPolynomialRing h) where
  carrier := {f | ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (y : S.DilatationPolynomialRing h →ₐ[k] Λ),
    MapsToLocallyClosed 𝔞 𝔟 (y : S.DilatationPolynomialRing h →+* Λ) → y f = 0}
  add_mem' := by
    intro a b ha hb Λ _ _ _ y hy
    rw [map_add, ha Λ y hy, hb Λ y hy, add_zero]
  zero_mem' := by
    intro Λ _ _ _ y _
    exact map_zero y
  smul_mem' := by
    intro c f hf Λ _ _ _ y hy
    rw [smul_eq_mul, map_mul, hf Λ y hy, mul_zero]

def boundaryRadical (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) : Ideal (S.DilatationPolynomialRing h) := (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟 ⊔ 𝔟).radical

theorem le_saturation (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) : 𝔞 ≤ _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟 := by
  intro f hf Λ _ _ _ y hy
  exact RingHom.mem_ker.mp (hy.1 hf)

theorem mapsToLocallyClosed_saturation_iff {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ]
    (y : S.DilatationPolynomialRing h →ₐ[k] Λ) : MapsToLocallyClosed 𝔞 𝔟 (y : S.DilatationPolynomialRing h →+* Λ) ↔ MapsToLocallyClosed (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟) (boundaryRadical 𝔞 𝔟) (y : S.DilatationPolynomialRing h →+* Λ) := by
  constructor
  · intro hy
    refine ⟨fun f hf => RingHom.mem_ker.mpr (hf Λ y hy), ?_⟩
    refine top_le_iff.mp (hy.2 ▸ Ideal.map_mono ?_)
    exact le_sup_right.trans (Ideal.le_radical)
  · intro hy
    refine ⟨(le_saturation 𝔞 𝔟).trans hy.1, ?_⟩
    unfold boundaryRadical at hy
    have hrad : (Ideal.map (y : S.DilatationPolynomialRing h →+* Λ)
        (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟 ⊔ 𝔟)).radical = ⊤ :=
      top_le_iff.mp (hy.2 ▸ Ideal.map_radical_le _)
    rw [Ideal.radical_eq_top, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).mpr hy.1, bot_sup_eq] at hrad
    exact hrad

theorem lift_comp_algebraMap {Λ : Type u} [CommRing Λ] [Algebra k Λ]
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (ξ : S.ParameterRing →ₐ[k] Λ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (c : k) :
    (IsLocalization.Away.lift _ hu).comp φ (algebraMap k (S.DilatationPolynomialRing h) c) = algebraMap k Λ c := by
  have hc : algebraMap k (S.DilatationPolynomialRing h) c = MvPolynomial.C
      ((algebraMap (S.LocalizedParameterRing h) ↥(S.chartDilatation h))
        ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) (MvPolynomial.C c))) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [RingHom.comp_apply, hc, hφ.1, IsLocalization.Away.lift_eq]
  have hsub : S.parameterSubstitution (MvPolynomial.C c) = algebraMap k S.ParameterRing c :=
    S.parameterSubstitution.commutes c
  show ξ (S.parameterSubstitution (MvPolynomial.C c)) = _
  rw [hsub, ξ.commutes]

theorem isCharacterization_saturation {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))}
    (hφ : S.IsCoordinateCompatible h φ) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hchar : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) :
    S.BlowupChartCharacterizesFrameLocus h φ (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟) (boundaryRadical 𝔞 𝔟) := by
  intro Λ _ _ _ ξ hu ht
  rw [hchar Λ ξ hu ht]
  let y : S.DilatationPolynomialRing h →ₐ[k] Λ :=
    { (IsLocalization.Away.lift _ hu).comp φ with commutes' := lift_comp_algebraMap hφ ξ hu }
  exact mapsToLocallyClosed_saturation_iff y

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
