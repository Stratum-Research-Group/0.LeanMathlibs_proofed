import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.ShearAndInversion
import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.SmoothLocalizedGroupRings
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.InitialAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.CoactionOnBlowupCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsAdmissible.AdmissibleAtlases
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
set_option maxHeartbeats 800000

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.Functorial.StableCharts

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

namespace ShearAutomorphisms

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def restrictEquiv (τ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K ≃ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {R' R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (h1 : ∀ z ∈ R', τ z ∈ R)
    (h2 : ∀ z ∈ R, τ.symm z ∈ R') : R' ≃+* R where
  toFun z := ⟨τ z, h1 z z.2⟩
  invFun z := ⟨τ.symm z, h2 z z.2⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp

theorem restrictEquiv_coe (τ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K ≃ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {R' R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} (h1 : ∀ z ∈ R', τ z ∈ R)
    (h2 : ∀ z ∈ R, τ.symm z ∈ R') (z : R') : ((restrictEquiv τ h1 h2 z : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = τ z := rfl

theorem integrallyClosed_span_transfer (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (B : Subalgebra k K) [IsNoetherianRing B] {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hh : h ∈ coordinateRing r L B) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (e : localizedCoordinateRing r L B h ≃+* R) (α : K → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    (he : ∀ b : B, ((e (baseToLocalizedGroupRing B h b) : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = α b) (Sg : Set K) (hSg : Sg ⊆ B)
    (hI : Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : B | (x : K) ∈ Sg}) = ((Ideal.span {x : B | (x : K) ∈ Sg} : Ideal B) : Set B)) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : R | ∃ s ∈ Sg, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = α s}) =
      ((Ideal.span {x : R | ∃ s ∈ Sg, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = α s} : Ideal R) : Set R) := by
  set I : Ideal B := Ideal.span {x : B | (x : K) ∈ Sg} with hIdef
  have h1 := integrallyClosed_map_localizedGroupRing hIS B hh I hI
  have hJ : Ideal.span {x : R | ∃ s ∈ Sg, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = α s} = (I.map (baseToLocalizedGroupRing B h)).map (e : localizedCoordinateRing r L B h →+* R) := by
    rw [hIdef, Ideal.map_span, Ideal.map_span, ← Set.image_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨s, hs, hx⟩
      refine ⟨⟨s, hSg hs⟩, hs, ?_⟩
      apply Subtype.ext
      rw [Function.comp_apply, RingHom.coe_coe, he, hx]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, he b⟩
  rw [hJ]
  ext z
  rw [mem_integralClosure_map_equiv_iff e, h1, SetLike.mem_coe, SetLike.mem_coe, Ideal.map_comap_of_equiv, Ideal.mem_comap]

end ShearAutomorphisms

namespace JetSetup

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem polynomialSubalgebra_le_blowupChart (D : S.PatchAtlas) (a : Fin D.numPatches) : WeightComponents.polynomialSubalgebra k S.L S.jetData.rank ≤ D.blowupChart a := fun _ hx =>
  (CoefficientExtension.le_blowupChart (D.patchRing a) (D.centerSet a) (S.tCoordinate ^ S.innerBound))
    (PatchAtlas.base_le_baseChart a (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _ (S.polynomialSubalgebra_le_initialAlgebra hx)))

theorem patchDenominator_inv_mem_blowupChart (D : S.PatchAtlas) (a : Fin D.numPatches) : (D.patchDenominator a)⁻¹ ∈ D.blowupChart a :=
  (CoefficientExtension.le_blowupChart (D.patchRing a) (D.centerSet a) (S.tCoordinate ^ S.innerBound)) (PatchAtlas.patchDenominator_inv_mem_baseChart a)

theorem coaction_preserves_integrallyClosed_spans [Desingularization.PerfectBaseField k] (hρ : IsRepresentation S.ρ) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hSA : S.CenterIdealCoactionStable hρ)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) : S.CoactionPreservesIntegrallyClosedSpans hρ := by
  intro D hD hF a a' Sg hSg _ hI
  haveI : IsNoetherianRing (D.blowupChart a') := ((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).chart (hD.isChart_blowupChart a')).1
  set τ := ShearAutomorphisms.shearAut (k := k) (L1 := S.L) (r := S.jetData.rank) (ρ1 := S.ρ) S.M hρ with hτ
  set ι := ShearAutomorphisms.inversionAut (k := k) (L1 := S.L) (r := S.jetData.rank) (ρ1 := S.ρ) S.M hρ with hι
  have hτα : ∀ f, τ (algebraMap S.AmbientFunctionField S.GroupFunctionField f) = S.coaction hρ f := fun f => ShearAutomorphisms.shearAut_base S.M hρ f
  have hτs : ∀ f, τ.symm (S.coaction hρ f) = algebraMap S.AmbientFunctionField S.GroupFunctionField f := fun f => by
    rw [← hτα]; exact τ.symm_apply_apply _
  set h' := ι (S.coaction hρ (D.patchDenominator a)) with hh'def
  have hτh' : τ h' = algebraMap S.AmbientFunctionField S.GroupFunctionField (D.patchDenominator a) := by
    rw [hh'def, hι, ← ShearAutomorphisms.shearAut_symm_base S.M hρ]; exact τ.apply_symm_apply _
  have hh' : h' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a') :=
    ShearAutomorphisms.inversionAut_mem_groupRing S.M hρ _ (S.polynomialSubalgebra_le_blowupChart D a') _ (PatchAtlas.coaction_normalizedBaseAlgebra_mem_groupRing_blowupChart hρ hA0 hD hF a' _ (PatchAtlas.patchDenominator_mem_base hD a))
  have hX : ∀ (B : Subalgebra k S.AmbientFunctionField) (g : S.GroupFunctionField) (x : Coordinate S.jetData.rank (S.L + S.jetData.rank)),
      toFractionField k S.L S.jetData.rank (X x) ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) B g :=
    fun B g x => Desingularization.Functorial.StableCharts.mem_away_of_mem B g (Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, rfl⟩)))
  have hDi : ∀ (B : Subalgebra k S.AmbientFunctionField) (g : S.GroupFunctionField),
      (toFractionField k S.L S.jetData.rank (detPolyExtended k S.L S.jetData.rank))⁻¹ ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) B g :=
    fun B g => Desingularization.Functorial.StableCharts.mem_away_of_mem B g (Algebra.subset_adjoin (Or.inr (Set.mem_singleton _)))
  have hK : ∀ (B : Subalgebra k S.AmbientFunctionField) (g : S.GroupFunctionField) (b : S.AmbientFunctionField), b ∈ B →
      algebraMap S.AmbientFunctionField S.GroupFunctionField b ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) B g :=
    fun B g b hb => Desingularization.Functorial.StableCharts.mem_away_of_mem B g (CoefficientExtension.algebraMap_mem_extRing B hb)
  have h1 : ∀ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a') h',
      τ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) := by
    refine ShearAutomorphisms.map_mem_localizedGroupRing (τ : S.GroupFunctionField →ₐ[k] S.GroupFunctionField) (D.blowupChart a') h' _ (fun b hb => ?_) (fun x => ?_) ?_ ?_
    · show τ (algebraMap S.AmbientFunctionField S.GroupFunctionField b) ∈ _
      rw [hτα]; exact PatchAtlas.coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF a a' b hb
    · show τ (toFractionField k S.L S.jetData.rank (X x)) ∈ _
      rw [ShearAutomorphisms.shearAut_groupVar]; exact hX _ _ x
    · show τ (toFractionField k S.L S.jetData.rank (detPolyExtended k S.L S.jetData.rank))⁻¹ ∈ _
      rw [ShearAutomorphisms.shearAut_det_inv]; exact hDi _ _
    · show (τ h')⁻¹ ∈ _
      rw [hτh', ← map_inv₀]; exact hK _ _ _ (S.patchDenominator_inv_mem_blowupChart D a)
  have h2 : ∀ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')),
      τ.symm z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a') h' := by
    refine ShearAutomorphisms.map_mem_localizedGroupRing (τ.symm : S.GroupFunctionField →ₐ[k] S.GroupFunctionField) (D.blowupChart a) _ _ (fun b hb => ?_) (fun x => ?_) ?_ ?_
    · show τ.symm (algebraMap S.AmbientFunctionField S.GroupFunctionField b) ∈ _
      rw [hτ, ShearAutomorphisms.shearAut_symm_base]
      exact ShearAutomorphisms.inversionAut_mem_localizedGroupRing S.M hρ (D.blowupChart a') (S.polynomialSubalgebra_le_blowupChart D a') _ _
        (PatchAtlas.coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF a' a b hb)
    · show τ.symm (toFractionField k S.L S.jetData.rank (X x)) ∈ _
      rw [hτ, ShearAutomorphisms.shearAut_symm_groupVar]; exact hX _ _ x
    · show τ.symm (toFractionField k S.L S.jetData.rank (detPolyExtended k S.L S.jetData.rank))⁻¹ ∈ _
      rw [hτ, ShearAutomorphisms.shearAut_symm_det_inv]; exact hDi _ _
    · show (τ.symm (S.coaction hρ (D.patchDenominator a')))⁻¹ ∈ _
      rw [hτs, ← map_inv₀]; exact hK _ _ _ (S.patchDenominator_inv_mem_blowupChart D a')
  exact ShearAutomorphisms.integrallyClosed_span_transfer hIS (D.blowupChart a') hh' _ (ShearAutomorphisms.restrictEquiv τ h1 h2) (S.coaction hρ)
    (fun b => by rw [ShearAutomorphisms.restrictEquiv_coe]; exact hτα b) Sg hSg hI

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
