import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.CoactionStablePatches
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints.StandardPatchRings
import Desingularization.FunctorialResolution.JetTubes.OpenCovers.PartitionsOfUnity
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

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

def CoversByNormalizedPatches (D : S.PatchAtlas) : Prop :=
  (∃ a, D.IsTrivialPatch a) ∧
  ∃ (Hs : Finset (MvPolynomial (Fin S.L) k)) (𝔞f 𝔟f : ∀ h : MvPolynomial (Fin S.L) k, Ideal (S.DilatationPolynomialRing h)),
    S.quotientIdealA ≤ (Ideal.span (Hs : Set (MvPolynomial (Fin S.L) k)) ⊔ S.quotientIdealI).radical ∧
    ∀ h ∈ Hs, ∃ hh : S.baseEmbedding h ≠ 0,
      𝔟f h ≤ (Ideal.span {b | ∃ a φ hb n jj nf, D.IsStandardPatch a h hh φ (𝔞f h) (𝔟f h) b hb n jj nf}).radical ∧
      h ∈ S.quotientIdealA ∧ ∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' (𝔞f h) (𝔟f h)

variable {D : S.PatchAtlas}

theorem patch_le_normalizedPatch (a : Fin D.numPatches) : D.patchRing a ≤ D.blowupChart a := by
  intro x hx
  unfold PatchAtlas.blowupChart SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  exact le_normalize _ (Algebra.subset_adjoin (Set.mem_union_left _ hx))

theorem initialAlgebra_le_normalizedPatch (a : Fin D.numPatches) : S.baseAlgebra ≤ D.blowupChart a := by
  exact le_trans (le_normalize S.baseAlgebra) (le_trans (PatchAtlas.base_le_baseChart a) (patch_le_normalizedPatch a))

theorem polynomialSubalgebra_le_normalizedPatch (a : Fin D.numPatches) : WeightComponents.polynomialSubalgebra k S.L S.jetData.rank ≤ D.blowupChart a := by
  have hX : ∀ w, algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (MvPolynomial.X w) ∈ S.baseAlgebra := by
    intro w
    unfold JetSetup.baseAlgebra
    exact Algebra.subset_adjoin (Or.inl ⟨w, rfl⟩)
  rintro _ ⟨f, rfl⟩
  apply initialAlgebra_le_normalizedPatch a
  show algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField f ∈ S.baseAlgebra
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ c
  | add p p' hp hp' =>
    rw [map_add]
    exact add_mem hp hp'
  | mul_X p w hp =>
    rw [map_mul]
    exact mul_mem hp (hX w)

theorem regularFunctions_polynomial_le_normalizedPatch (a : Fin D.numPatches) :
    coordinateRing S.jetData.rank (S.L + S.jetData.rank) (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
  exact extRing_mono (polynomialSubalgebra_le_normalizedPatch a)

theorem inv_patchDenominator_mem_patch (a : Fin D.numPatches) : (D.firstDenominator a)⁻¹ ∈ D.patchRing a := by
  unfold PatchAtlas.patchRing SemistableReduction.BirationalAlgebra.away
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))))

theorem algebraMap_mem_normalizedPatch (a : Fin D.numPatches) {x : S.AmbientFunctionField} (hx : x ∈ D.patchRing a) :
    algebraMap S.AmbientFunctionField S.GroupFunctionField x ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, patch_le_normalizedPatch a hx, rfl⟩))

theorem polynomial_mem_normalizedPatch (a : Fin D.numPatches) (f : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    algebraMap S.AmbientFunctionField S.GroupFunctionField (algebraMap _ S.AmbientFunctionField f) ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, polynomialSubalgebra_le_normalizedPatch a ⟨f, rfl⟩, rfl⟩))

section

variable (hρ : IsRepresentation S.ρ) (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial)
include hA0 hD hF

theorem coaction_normalizedAlgebra_mem (a : Fin D.numPatches) :
    ∀ f ∈ S.normalizedBaseAlgebra, S.coaction hρ f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
  intro f hf
  exact extRing_mono (patch_le_normalizedPatch a) (coaction_normalizedBaseAlgebra_mem_groupRing_patchRing hρ hA0 hD hF a f hf)

theorem coaction_patchGenerator_mem (a a' : Fin D.numPatches) : S.coaction hρ (D.patchDenominator a') ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
  exact coaction_normalizedAlgebra_mem hρ hA0 hD hF a _ (PatchAtlas.patchDenominator_mem_base hD a')

theorem coaction_mem_away_normalizedPatch (a : Fin D.numPatches) {h' : MvPolynomial (Fin S.L) k} (hh' : S.baseEmbedding h' ≠ 0) :
    ∀ x ∈ localizedChart hh' 1, S.coaction hρ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) (S.coaction hρ (S.baseEmbedding h')) := by
  intro x hx
  have hmap : ∀ (R : Subalgebra k S.AmbientFunctionField) (T : Subalgebra k S.GroupFunctionField) (g : S.AmbientFunctionField),
      (∀ y ∈ R, S.coaction hρ y ∈ T) → ∀ y ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R g,
        S.coaction hρ y ∈ Desingularization.SemistableReduction.BirationalAlgebra.away T (S.coaction hρ g) := by
    intro R T g hRT y hy
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away at hy ⊢
    have hle : Algebra.adjoin k (↑R ∪ {g⁻¹}) ≤ (Algebra.adjoin k (↑T ∪ {(S.coaction hρ g)⁻¹})).comap (S.coaction hρ) := by
      rw [Algebra.adjoin_le_iff]
      rintro z (hz | hz)
      · exact Algebra.subset_adjoin (Or.inl (hRT z hz))
      · rw [Set.mem_singleton_iff.mp hz]
        show S.coaction hρ g⁻¹ ∈ Algebra.adjoin k (↑T ∪ {(S.coaction hρ g)⁻¹})
        rw [map_inv₀]
        exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
    exact hle hy
  have hone : ∀ T : Subalgebra k S.GroupFunctionField, Desingularization.SemistableReduction.BirationalAlgebra.away T 1 ≤ T := by
    intro T
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact hz
    · rw [Set.mem_singleton_iff.mp hz, inv_one]
      exact one_mem T
  have h1 := hmap S.normalizedBaseAlgebra _ (S.baseEmbedding h') (coaction_normalizedAlgebra_mem hρ hA0 hD hF a)
  have h2 := hmap _ _ _ h1 x hx
  rw [map_one, map_one] at h2
  exact hone _ h2

end

section

variable (a : Fin D.numPatches) {Λ : Type u} [CommRing Λ] [Algebra k Λ]
  (ψ : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) →ₐ[k] Λ)

theorem point_polynomial (f : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    ψ ⟨_, polynomial_mem_normalizedPatch a f⟩ = MvPolynomial.aeval (WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ) f := by
  let g : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k →ₐ[k] coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) :=
    ((IsScalarTower.toAlgHom k S.AmbientFunctionField S.GroupFunctionField).comp
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField)).codRestrict _
      (fun f => polynomial_mem_normalizedPatch a f)
  have hg : ψ.comp g = MvPolynomial.aeval (WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ) := by
    apply MvPolynomial.algHom_ext
    intro w
    rw [MvPolynomial.aeval_X, WeightComponents.coordinatePoint_apply]
    rfl
  exact DFunLike.congr_fun hg f

theorem point_coordinate (w : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) (hw : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.ambientCoordinate w) ∈
    coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) : ψ ⟨_, hw⟩ = WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ w := by
  rfl

theorem point_embedding (p : MvPolynomial (Fin S.L) k) (hp : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding p) ∈
    coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) :
    ψ ⟨_, hp⟩ = MvPolynomial.aeval (WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ ∘ Sum.inl) p := by
  have h := point_polynomial a ψ (MvPolynomial.rename Sum.inl p)
  rw [MvPolynomial.aeval_rename] at h
  exact h

theorem point_coaction_eq_aeval (hρ : IsRepresentation S.ρ) (f : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)
    (hf : S.coaction hρ (algebraMap _ S.AmbientFunctionField f) ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) :
    ψ ⟨_, hf⟩ = MvPolynomial.aeval (S.actOnPoint (WeightComponents.groupPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ) (WeightComponents.firstUnitPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ)
      (WeightComponents.secondUnitPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ) (WeightComponents.firstTranslationPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ) (WeightComponents.secondTranslationPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ)
      (WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ)) f := by
  exact S.coaction_eq_actionOnPoints hρ (regularFunctions_polynomial_le_normalizedPatch a) ψ f

end

theorem firstCoordinates_eq_of_parameter_eq_zero {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ) (ht : S.tValue ξ = 0) :
    S.coefficientMapValues ξ = S.constantValues ξ := by
  have hM : S.M ≠ 0 := by
    have h := S.consts
    unfold AdmissibleExponents at h
    omega
  funext l
  show _ = S.coefficientMapValues ξ l + S.tValue ξ ^ S.M * S.aValues ξ l
  rw [ht, zero_pow hM, zero_mul, add_zero]

theorem coaction_patchGenerator_ne_zero_of_parameter_ne_zero (hρ : IsRepresentation S.ρ) (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches)
    {κ : Type u} [Field κ] [Algebra k κ] (ψ : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) →ₐ[k] κ) {a₀ : Fin D.numPatches}
    (hT0 : D.IsTrivialPatch a₀) (hT : WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ (Sum.inr (Sum.inl ())) ≠ 0) :
    ψ ⟨_, coaction_patchGenerator_mem hρ hA0 hD hF a a₀⟩ ≠ 0 := by
  have hR := regularFunctions_polynomial_le_normalizedPatch a
  obtain ⟨h1, h2, -, -, -⟩ := hT0
  have hpd : D.patchDenominator a₀ = algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField
      ((MvPolynomial.X (Sum.inr (Sum.inl ())) : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) ^ (D.denominatorExponent a₀ + 1)) := by
    show D.firstDenominator a₀ ^ (D.denominatorExponent a₀ + 1) * D.secondDenominator a₀ = _
    rw [h1, h2, mul_one, map_pow]
  have hmem := WeightComponents.coaction_mem hR S.ρ hρ S.M
    ((MvPolynomial.X (Sum.inr (Sum.inl ())) : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) ^ (D.denominatorExponent a₀ + 1))
  have key : ψ ⟨_, coaction_patchGenerator_mem hρ hA0 hD hF a a₀⟩ = ψ ⟨_, hmem⟩ := by
    congr 1
    exact Subtype.ext (by show S.coaction hρ (D.patchDenominator a₀) = _; rw [hpd])
  rw [key, point_coaction_eq_aeval a ψ hρ _ hmem, map_pow, MvPolynomial.aeval_X]
  apply pow_ne_zero
  show ((WeightComponents.firstUnitPoint hR ψ : κ) * WeightComponents.coordinatePoint hR ψ (Sum.inr (Sum.inl ()))) ≠ 0
  exact mul_ne_zero (Units.ne_zero _) hT

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
