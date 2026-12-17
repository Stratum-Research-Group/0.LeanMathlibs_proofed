import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.ComparisonRings
import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegrallyClosedSpans
import Desingularization.FunctorialResolution.JetTubes.JetSetup.InitialAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedPatchIsomorphism
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

private theorem div_mul_pow_eq {F : Type*} [Field F] (x y v : F) (n : ℕ) :
    x / (y * v) ^ n = x / y ^ n * (v⁻¹) ^ n := by
  rw [mul_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

private theorem aeval_sub_mem_of_forall_sub_mem {σ B : Type*} [CommRing B] [Algebra k B] (J : Ideal B)
    (w₁ w₂ : σ → B) (hw : ∀ i, w₁ i - w₂ i ∈ J) (f : MvPolynomial σ k) :
    MvPolynomial.aeval w₁ f - MvPolynomial.aeval w₂ f ∈ J := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, sub_self]
    exact J.zero_mem
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have e : MvPolynomial.aeval w₁ f * w₁ i - MvPolynomial.aeval w₂ f * w₂ i =
        (MvPolynomial.aeval w₁ f - MvPolynomial.aeval w₂ f) * w₁ i + MvPolynomial.aeval w₂ f * (w₁ i - w₂ i) := by
      ring
    rw [e]
    exact J.add_mem (J.mul_mem_right _ hf) (J.mul_mem_left _ (hw i))

private theorem blowupRingEmbeds_aux : S.BlowupRingEmbeds := by
  intro h hh 𝔞 b hb
  refine ⟨(ChartNormalization.localizedMap_injective hh b hb).comp Subtype.val_injective, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact blowupRingToField_mem hh 𝔞 b hb z
  · intro hx
    have hle : LogRegularModels.normalization (adjoinedBlowupChart hh 𝔞 b) ≤
        (integralClosure (adjoinedBlowupChart hh 𝔞 b) S.AmbientFunctionField).restrictScalars k := by
      rw [LogRegularModels.normalization, Algebra.adjoin_le_iff]
      intro y hy
      exact hy
    have hx' : x ∈ LogRegularModels.normalization (adjoinedBlowupChart hh 𝔞 b) := by
      unfold adjoinedBlowupChart
      unfold idealBlowupChart SemistableReduction.BirationalAlgebra.normalizedBlowupChart at hx
      exact hx
    have hint : IsIntegral (adjoinedBlowupChart hh 𝔞 b) x := hle hx'
    have hex := ChartNormalization.exists_mem_normalization_of_isIntegral (S := S) (h := h) hh b hb 𝔞 (x := x) hint
    obtain ⟨y, hy, hyx⟩ := hex
    refine ⟨⟨y, hy⟩, ?_⟩
    exact hyx

set_option maxHeartbeats 8000000 in
private theorem coactionPreservesBaseAlgebra_aux (hρ : IsRepresentation S.ρ) :
    S.CoactionPreservesBaseAlgebra hρ := by
  intro D _ _ a
  let R := coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a)
  have hbase : S.baseAlgebra ≤ D.patchRing a := PatchAtlas.initialAlgebra_le_patch D a
  have hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank)
      (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ R := by
    apply Algebra.adjoin_mono
    rintro y ((⟨z, hz, rfl⟩ | hy) | hy)
    · exact Or.inl (Or.inl ⟨z, hbase (polynomialSubalgebra_le_initialAlgebra S hz), rfl⟩)
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
  have hAR : ∀ y ∈ D.patchRing a,
      algebraMap S.AmbientFunctionField S.GroupFunctionField y ∈ R := fun y hy =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, hy, rfl⟩))
  intro f hf
  show f ∈ R.comap (S.coaction hρ)
  revert f
  show S.baseAlgebra ≤ R.comap (S.coaction hρ)
  clear_value R
  apply Algebra.adjoin_le
  rintro y (⟨w, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact WeightComponents.coaction_mem hR S.ρ hρ S.M (MvPolynomial.X w)
  · 
    have hpI : p ∈ S.quotientIdealI := by
      rw [← span_idealGenerators_eq S]
      exact Ideal.subset_span hp
    have hdet := WeightComponents.isUnit_groupCoordinateMap_det hR
    let ψ := WeightComponents.groupCoordinateMap hR
    let X : Fin S.L → R := fun i => WeightComponents.coordinateInRing hR (Sum.inl i)
    let V := valueMatrix S.ρ ψ hdet
    let U : Fin S.L → R := fun i => ∑ i', V i i' * X i'
    let xt : R := WeightComponents.coordinateInRing hR tVar
    let u : R := WeightComponents.firstUnitInRing hR
    let c : R := (xt * u) ^ S.M
    let T : Fin S.L → R := fun i => WeightComponents.translationInRing hR (Fin.castAdd S.jetData.rank i)
    have hcc : ∀ i, WeightComponents.coactionCoordinate hR S.ρ S.M (Sum.inl i) = U i + c * T i := fun i => by
      rw [WeightComponents.coactionCoordinate.eq_1]
    obtain ⟨A₁, hA₁⟩ : ∃ z : R, z = (MvPolynomial.aeval fun i => U i + c * T i) p := ⟨_, rfl⟩
    obtain ⟨B₁, hB₁⟩ : ∃ z : R, z = MvPolynomial.aeval U p := ⟨_, rfl⟩
    have hA : S.coaction hρ (S.baseEmbedding p) = (A₁ : S.GroupFunctionField) := by
      rw [hA₁]
      have h1 := WeightComponents.coe_coactionInRing hR S.ρ hρ S.M (MvPolynomial.rename Sum.inl p)
      rw [WeightComponents.coactionInRing.eq_1, MvPolynomial.aeval_rename] at h1
      rw [← funext hcc]
      exact h1.symm
    have hT : S.coaction hρ S.tCoordinate = ((xt * u : R) : S.GroupFunctionField) := by
      rw [Subalgebra.coe_mul, WeightComponents.coe_firstUnitInRing]
      exact extendedCoaction_tVar S.ρ hρ S.M
    have hcM : ((xt * u : R) : S.GroupFunctionField) ^ S.M = (c : S.GroupFunctionField) := by
      rw [Subalgebra.coe_pow]
    have hC : A₁ - B₁ ∈ Ideal.span {c} := by
      rw [hA₁, hB₁]
      refine aeval_sub_mem_of_forall_sub_mem _ _ _ (fun i => ?_) p
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)
    let E : MvPolynomial (Fin S.L) R →ₐ[k] R := (MvPolynomial.aeval X).restrictScalars k
    have hi : E (MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C
        (representationEval S.ρ (groupElement ψ hdet) (unitU ψ hdet) (unitV ψ hdet) i j) *
          MvPolynomial.X j) p) = B₁ := by
      rw [hB₁, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun w => MvPolynomial.aeval w p) (funext fun i => ?_)
      simp only [E, AlgHom.restrictScalars_apply, map_sum, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, U, V, valueMatrix]
    have hii : ∀ g, E (MvPolynomial.map (algebraMap k R) g) = MvPolynomial.aeval (R := k) X g := fun g => by
      simp only [E, AlgHom.restrictScalars_apply, MvPolynomial.aeval_map_algebraMap]
    have hz : ∀ g, ((MvPolynomial.aeval (R := k) X g : R) : S.GroupFunctionField) =
        algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) := fun g => by
      have e := WeightComponents.coe_coordinateEval hR (MvPolynomial.rename Sum.inl g)
      rw [WeightComponents.coordinateEval.eq_1, MvPolynomial.aeval_rename] at e
      exact e
    let γ : MvPolynomial (Coordinate S.jetData.rank 0) k →ₐ[k] S.GroupFunctionField :=
      genericGroupPoint (L1 := S.L) (r := S.jetData.rank)
    have hψ : R.val.comp ψ = γ := by
      apply MvPolynomial.algHom_ext
      intro i
      show ((ψ (MvPolynomial.X i) : R) : S.GroupFunctionField) = γ (MvPolynomial.X i)
      simp only [ψ, γ, WeightComponents.groupCoordinateMap.eq_1, genericGroupPoint.eq_1, MvPolynomial.aeval_X]
      try rfl
    have hγR : ∀ x, γ x ∈ R := fun x => by
      rw [← hψ]
      exact (ψ x).2
    have hu_coe : (u : S.GroupFunctionField) = γ (MvPolynomial.X Coordinate.firstTorus) :=
      congrArg (fun F : MvPolynomial (Coordinate S.jetData.rank 0) k →ₐ[k] S.GroupFunctionField =>
        F (MvPolynomial.X Coordinate.firstTorus)) hψ
    have hxt : (xt : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate := rfl
    have hc : (c : S.GroupFunctionField) =
        (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate * (u : S.GroupFunctionField)) ^ S.M := by
      rw [Subalgebra.coe_pow, Subalgebra.coe_mul, hxt]
    clear_value E T c u xt U V X
    have hD : B₁ ∈ Ideal.span ((fun g => MvPolynomial.aeval (R := k) X g) ''
        (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k))) := by
      obtain ⟨hI, -⟩ := S.quotientStable R (groupElement ψ hdet) (unitU ψ hdet) (unitV ψ hdet)
      have hsub : MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C
          (representationEval S.ρ (groupElement ψ hdet) (unitU ψ hdet) (unitV ψ hdet) i j) *
            MvPolynomial.X j) p ∈ Ideal.map (MvPolynomial.map (algebraMap k R)) S.quotientIdealI := hI p hpI
      have hmap : Ideal.map (MvPolynomial.map (algebraMap k R)) S.quotientIdealI =
          Ideal.span ((MvPolynomial.map (algebraMap k R)) '' (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k))) := by
        rw [← Ideal.map_span, span_idealGenerators_eq S]
      rw [hmap] at hsub
      have hE := Ideal.mem_map_of_mem E hsub
      rw [Ideal.map_span] at hE
      have hset : ⇑E '' (⇑(MvPolynomial.map (algebraMap k R)) ''
          (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k))) ⊆
          (fun g => MvPolynomial.aeval (R := k) X g) '' (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)) := by
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g, hg, (hii g).symm⟩
      have hE2 := Ideal.span_mono hset hE
      exact hi ▸ hE2
    have hΔ0 : γ (Desingularization.FunctorialResolution.VectorExtensionGroup.determinant S.jetData.rank 0 k) ≠ 0 :=
      (isUnit_genericGroupPoint (L1 := S.L) (r := S.jetData.rank)).ne_zero
    have hΔinv : (γ (Desingularization.FunctorialResolution.VectorExtensionGroup.determinant S.jetData.rank 0 k))⁻¹ ∈ R := by
      have e : γ (Desingularization.FunctorialResolution.VectorExtensionGroup.determinant S.jetData.rank 0 k) =
          toFractionField k S.L S.jetData.rank (detPolyExtended k S.L S.jetData.rank) :=
        genericGroupPoint_determinant
      rw [e]
      exact hR (WeightComponents.inv_det_mem_regularFunctions (k := k) (L1 := S.L) (r := S.jetData.rank))
    have hdec : γ (Desingularization.FunctorialResolution.VectorExtensionGroup.determinant S.jetData.rank 0 k) =
        γ (Matrix.of fun a b => MvPolynomial.X (Coordinate.linear a b)).det * (u : S.GroupFunctionField) *
          γ (MvPolynomial.X Coordinate.secondTorus) := by
      rw [hu_coe, Desingularization.FunctorialResolution.VectorExtensionGroup.determinant, map_mul, map_mul]
    have hd0 := hΔ0
    rw [hdec] at hd0
    have hu0 : (u : S.GroupFunctionField) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd0)
    have hl0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd0)
    have hs0 := right_ne_zero_of_mul hd0
    have hu_inv : ((u : S.GroupFunctionField))⁻¹ ∈ R := by
      have e : ((u : S.GroupFunctionField))⁻¹ =
          (γ (Desingularization.FunctorialResolution.VectorExtensionGroup.determinant S.jetData.rank 0 k))⁻¹ *
            (γ (Matrix.of fun a b => MvPolynomial.X (Coordinate.linear a b)).det *
              γ (MvPolynomial.X Coordinate.secondTorus)) := by
        rw [hdec]
        field_simp
      rw [e]
      exact R.mul_mem hΔinv (R.mul_mem (hγR _) (hγR _))
    have hc0 : (c : S.GroupFunctionField) ≠ 0 := by
      rw [hc]
      exact pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 (functionFieldParameter_ne_zero S)) hu0)
    have hgen : ∀ g ∈ S.baseIdealGenerators,
        ((MvPolynomial.aeval (R := k) X g : R) : S.GroupFunctionField) / (c : S.GroupFunctionField) ∈ R := by
      intro g hg
      have hmem := hAR _ (hbase (div_parameter_pow_mem_initialAlgebra S hg))
      have e1 : ((MvPolynomial.aeval (R := k) X g : R) : S.GroupFunctionField) / (c : S.GroupFunctionField) =
          algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) /
            (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate * (u : S.GroupFunctionField)) ^ S.M :=
        congrArg₂ (fun a b : S.GroupFunctionField => a / b) (hz g) hc
      have e2 : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) /
            (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate * (u : S.GroupFunctionField)) ^ S.M =
          algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) /
            algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate ^ S.M *
              ((u : S.GroupFunctionField)⁻¹) ^ S.M :=
        div_mul_pow_eq (F := S.GroupFunctionField) _ _ _ _
      have e3 : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) /
            algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate ^ S.M =
          algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g / S.tCoordinate ^ S.M) :=
        ((map_div₀ (algebraMap S.AmbientFunctionField S.GroupFunctionField) (S.baseEmbedding g)
          (S.tCoordinate ^ S.M)).trans
          (congrArg (fun z : S.GroupFunctionField => algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) / z)
            (map_pow (algebraMap S.AmbientFunctionField S.GroupFunctionField) S.tCoordinate S.M))).symm
      have heq : ((MvPolynomial.aeval (R := k) X g : R) : S.GroupFunctionField) / (c : S.GroupFunctionField) =
          algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g / S.tCoordinate ^ S.M) *
            ((u : S.GroupFunctionField)⁻¹) ^ S.M := by
        have h12 := e1.trans e2
        have h3 := congrArg (fun z : S.GroupFunctionField => z * ((u : S.GroupFunctionField)⁻¹) ^ S.M) e3
        have h123 := h12.trans h3
        exact h123
      have m1 : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g / S.tCoordinate ^ S.M) ∈ R := hmem
      have m2 : ((u : S.GroupFunctionField)⁻¹) ^ S.M ∈ R := R.pow_mem hu_inv _
      have m3 : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g / S.tCoordinate ^ S.M) *
          ((u : S.GroupFunctionField)⁻¹) ^ S.M ∈ R := R.mul_mem m1 m2
      rw [heq]
      exact m3
    have hspan : ∀ z ∈ Ideal.span ((fun g => MvPolynomial.aeval (R := k) X g) ''
          (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k))),
        ((z : R) : S.GroupFunctionField) / (c : S.GroupFunctionField) ∈ R := by
      intro z hz'
      induction hz' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        exact hgen g hg
      | zero => simp
      | add x y _ _ hx hy =>
        rw [Subalgebra.coe_add, add_div]
        exact R.add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
        exact R.mul_mem a.2 hx
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hC
    have hAB : A₁ = B₁ + w * c := by
      rw [hw]
      ring
    show S.coaction hρ (S.baseEmbedding p / S.tCoordinate ^ S.M) ∈ R
    have hcT : S.coaction hρ S.tCoordinate ^ S.M = (c : S.GroupFunctionField) :=
      (congrArg (fun z : S.GroupFunctionField => z ^ S.M) hT).trans hcM
    have hAB' : (A₁ : S.GroupFunctionField) = (B₁ : S.GroupFunctionField) + (w : S.GroupFunctionField) * (c : S.GroupFunctionField) :=
      congrArg (fun z : R => (z : S.GroupFunctionField)) hAB
    have hfin : S.coaction hρ (S.baseEmbedding p / S.tCoordinate ^ S.M) =
        (B₁ : S.GroupFunctionField) / (c : S.GroupFunctionField) + (w : S.GroupFunctionField) :=
      calc S.coaction hρ (S.baseEmbedding p / S.tCoordinate ^ S.M)
          = S.coaction hρ (S.baseEmbedding p) / S.coaction hρ (S.tCoordinate ^ S.M) :=
            map_div₀ (S.coaction hρ) (S.baseEmbedding p) (S.tCoordinate ^ S.M)
        _ = S.coaction hρ (S.baseEmbedding p) / S.coaction hρ S.tCoordinate ^ S.M :=
            congrArg (fun z : S.GroupFunctionField => S.coaction hρ (S.baseEmbedding p) / z) (map_pow (S.coaction hρ) S.tCoordinate S.M)
        _ = (A₁ : S.GroupFunctionField) / (c : S.GroupFunctionField) :=
            congrArg₂ (fun a b : S.GroupFunctionField => a / b) hA hcT
        _ = ((B₁ : S.GroupFunctionField) + (w : S.GroupFunctionField) * (c : S.GroupFunctionField)) /
              (c : S.GroupFunctionField) :=
            congrArg (fun z : S.GroupFunctionField => z / (c : S.GroupFunctionField)) hAB'
        _ = (B₁ : S.GroupFunctionField) / (c : S.GroupFunctionField) + (w : S.GroupFunctionField) :=
            (add_div (B₁ : S.GroupFunctionField) ((w : S.GroupFunctionField) * (c : S.GroupFunctionField))
              (c : S.GroupFunctionField)).trans
              (congrArg (fun z : S.GroupFunctionField => (B₁ : S.GroupFunctionField) / (c : S.GroupFunctionField) + z)
                (mul_div_cancel_right₀ (w : S.GroupFunctionField) hc0))
    exact (congrArg (fun z : S.GroupFunctionField => z ∈ R) hfin).mpr (R.add_mem (hspan _ hD) w.2)

theorem stable_n_generators_of_compat (hρ : IsRepresentation S.ρ) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hDI : S.BlowupRingEmbeds)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ) (hSh : S.CoactionPreservesIntegrallyClosedSpans hρ)
    (hCmp : ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a a', ¬ D.IsTrivialPatch a → ¬ D.IsTrivialPatch a' → PatchAtlas.NGeneratorsNormCompatible hρ D a a') :
    S.WeightedFittingIdealCoactionStable hρ := by
  intro D hD hST
  refine ⟨fun a a' => ?_, fun a a' => ?_⟩
  · by_cases ha' : D.IsTrivialPatch a'
    · exact PatchAtlas.stable_n_generators_of_isTPatch_right hρ hST ha'
    by_cases ha : D.IsTrivialPatch a
    · exact PatchAtlas.stable_n_generators_of_isTPatch_left hρ hD ha
        (PatchAtlas.coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hST a a')
    · exact PatchAtlas.stable_n_generators_of_compat hNF hIS hDI hA0 hSA hD hST (hCmp D hD hST a a' ha ha')
  · by_cases ha' : D.IsTrivialPatch a'
    · exact PatchAtlas.cover_n_generators_of_isTPatch_right hρ hD ha'
    by_cases ha : D.IsTrivialPatch a
    · exact PatchAtlas.cover_n_generators_of_isTPatch_left hρ hST ha
        (PatchAtlas.coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hST a a')
    · exact PatchAtlas.cover_n_generators_of_compat hNF hDI hA0 hSA hSh hD hST (hCmp D hD hST a a' ha ha')

theorem stable_n_generators_of_compat_of_perfect [Desingularization.PerfectBaseField k] (hρ : IsRepresentation S.ρ) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u})
    (hSA : S.CenterIdealCoactionStable hρ)
    (hCmp : ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a a', ¬ D.IsTrivialPatch a → ¬ D.IsTrivialPatch a' → PatchAtlas.NGeneratorsNormCompatible hρ D a a') :
    S.WeightedFittingIdealCoactionStable hρ := by
  exact stable_n_generators_of_compat S hρ
    (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k) hIS
    (blowupRingEmbeds_aux S) (coactionPreservesBaseAlgebra_aux S hρ) hSA
    (coaction_preserves_integrallyClosed_spans S hρ hIS hSA (coactionPreservesBaseAlgebra_aux S hρ)) hCmp

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
