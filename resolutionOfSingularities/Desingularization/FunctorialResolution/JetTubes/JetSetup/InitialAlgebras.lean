import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.JetTubes.WeightComponents.MembershipTests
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

open MvPolynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace WeightComponents

variable {k : Type u} [Field k] {r L1 : ℕ} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))}
  (hR : coordinateRing r (L1 + r) (polynomialSubalgebra k L1 r) ≤ R)

def coordinateEval : MvPolynomial (ExtendedVariables L1 r) k →ₐ[k] R := aeval (coordinateInRing hR)

theorem coe_coordinateEval (f : MvPolynomial (ExtendedVariables L1 r) k) :
    ((coordinateEval hR f : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) = constantsToFractionField k L1 r (algebraMap _ (ExtendedFunctionField k L1 r) f) := by
  have h := congrArg (fun φ : MvPolynomial (ExtendedVariables L1 r) k →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) => φ f)
    (show R.val.comp (coordinateEval hR) =
        (IsScalarTower.toAlgHom k (ExtendedFunctionField k L1 r) _).comp
          (IsScalarTower.toAlgHom k (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r)) from
      MvPolynomial.algHom_ext fun w => by
        simp only [AlgHom.comp_apply, coordinateEval, aeval_X, Subalgebra.coe_val,
          IsScalarTower.coe_toAlgHom']
        rfl)
  exact h

theorem map_coordinateEval {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ψ : R →ₐ[k] Λ) (f : MvPolynomial (ExtendedVariables L1 r) k) :
    ψ (coordinateEval hR f) = aeval (coordinatePoint hR ψ) f := by
  exact congrArg (fun φ : MvPolynomial (ExtendedVariables L1 r) k →ₐ[k] Λ => φ f) (MvPolynomial.comp_aeval (coordinateInRing hR) ψ)

end WeightComponents

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem functionFieldParameter_ne_zero : S.tCoordinate ≠ 0 := by
  rw [tCoordinate, ambientCoordinate, Ne, IsFractionRing.to_map_eq_zero_iff]
  exact X_ne_zero _

theorem span_idealGenerators_eq : Ideal.span (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)) = S.quotientIdealI := by
  unfold baseIdealGenerators
  generalize_proofs h
  exact Classical.choose_spec h

theorem div_parameter_pow_mem_initialAlgebra {p : MvPolynomial (Fin S.L) k} (hp : p ∈ S.baseIdealGenerators) : S.baseEmbedding p / S.tCoordinate ^ S.M ∈ S.baseAlgebra := by
  exact Algebra.subset_adjoin (Or.inr ⟨p, hp, rfl⟩)

theorem coordinate_mem_initialAlgebra (w : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.ambientCoordinate w ∈ S.baseAlgebra := by
  exact Algebra.subset_adjoin (Or.inl ⟨w, rfl⟩)

theorem polynomialSubalgebra_le_initialAlgebra : WeightComponents.polynomialSubalgebra k S.L S.jetData.rank ≤ S.baseAlgebra := by
  rintro _ ⟨p, rfl⟩
  exact S.algebraMap_mem_ambient p

namespace PatchAtlas

variable {S} (D : S.PatchAtlas)

theorem initialAlgebra_le_patch (a : Fin D.numPatches) : S.baseAlgebra ≤ D.patchRing a := by
  intro x hx
  rw [PatchAtlas.patchRing, away, away]
  refine Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ?_)))
  rw [normalizedBaseAlgebra, LogRegularModels.normalization]
  exact Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : S.baseAlgebra)))

theorem normalizedAlgebra_le_patch (a : Fin D.numPatches) : S.normalizedBaseAlgebra ≤ D.patchRing a := by
  intro x hx
  rw [PatchAtlas.patchRing, away, away]
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))

theorem inv_patchDenominator_mem_patch' (a : Fin D.numPatches) : (D.firstDenominator a)⁻¹ ∈ D.patchRing a := by
  rw [PatchAtlas.patchRing, away, away]
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))

end PatchAtlas

private theorem coordinateRing_mono_of_le {K' : Type u} [Field K'] [Algebra k K'] (r n : ℕ)
    {B B' : Subalgebra k K'} (h : B ≤ B') : coordinateRing r n B ≤ coordinateRing r n B' := by
  rw [coordinateRing, coordinateRing]
  exact Algebra.adjoin_mono (Set.union_subset_union_left _
    (Set.union_subset_union_left _ (Set.image_mono (fun x hx => h hx))))

private theorem aeval_add_mul_sub_mem_span {R : Type u} [CommRing R] [Algebra k R] {σ : Type*}
    (y z : σ → R) (c : R) (p : MvPolynomial σ k) :
    aeval (fun i => y i + c * z i) p - aeval y p ∈ Ideal.span {c} := by
  rw [← Ideal.Quotient.eq]
  have h1 := congrArg (fun φ : MvPolynomial σ k →ₐ[k] R ⧸ Ideal.span {c} => φ p)
    (MvPolynomial.comp_aeval (fun i => y i + c * z i) (Ideal.Quotient.mkₐ k (Ideal.span {c})))
  have h2 := congrArg (fun φ : MvPolynomial σ k →ₐ[k] R ⧸ Ideal.span {c} => φ p)
    (MvPolynomial.comp_aeval y (Ideal.Quotient.mkₐ k (Ideal.span {c})))
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1 h2
  rw [h1, h2]
  refine congrArg (fun g : σ → R ⧸ Ideal.span {c} => aeval g p) (funext fun i => ?_)
  rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c),
    zero_mul, add_zero]

private theorem coe_add_mul_pow_div {F' : Type u} [Field F'] [Algebra k F'] (B : Subalgebra k F')
    (a d c : B) (n : ℕ) (hc : (c : F') ≠ 0) :
    ((a + d * c ^ n : B) : F') / (c : F') ^ n = (a : F') / (c : F') ^ n + d := by
  rw [Subalgebra.coe_add, add_div, Subalgebra.coe_mul, Subalgebra.coe_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hc)]

private theorem coaction_mem_coordinateRing_of_mem (hρ : IsRepresentation S.ρ)
    {f : S.AmbientFunctionField} (hf : f ∈ S.baseAlgebra) :
    S.coaction hρ f ∈ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) := by
  have hC : coordinateRing S.jetData.rank (S.L + S.jetData.rank)
      (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) :=
    coordinateRing_mono_of_le _ _ S.polynomialSubalgebra_le_initialAlgebra
  have hbase : ∀ g ∈ S.baseAlgebra, algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) g ∈ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) := by
    intro g hg
    rw [coordinateRing]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨g, hg, rfl⟩))
  have hpoly : ∀ g : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k,
      S.coaction hρ (algebraMap _ S.AmbientFunctionField g) ∈ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) := by
    intro g
    convert (WeightComponents.coactionInRing hC S.ρ S.M g).2 using 1
    exact (WeightComponents.coe_coactionInRing hC S.ρ hρ S.M g).symm
  have hgen : ∀ p ∈ S.baseIdealGenerators,
      S.coaction hρ (S.baseEmbedding p / S.tCoordinate ^ S.M) ∈ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) := by
    intro p hp
    
    have F1 : S.coaction hρ S.tCoordinate = (((WeightComponents.coordinateInRing hC tVar * WeightComponents.firstUnitInRing hC) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) :=
      (WeightComponents.coe_coactionCoordinate hC S.ρ hρ S.M tVar).symm
    
    have F2 : S.coaction hρ (S.baseEmbedding p) =
        ((aeval (fun i => (fun i : Fin S.L => ∑ j, valueMatrix S.ρ (WeightComponents.groupCoordinateMap hC) (WeightComponents.isUnit_groupCoordinateMap_det hC) i j * WeightComponents.coordinateInRing hC (Sum.inl j)) i + (WeightComponents.coordinateInRing hC tVar * WeightComponents.firstUnitInRing hC) ^ S.M * (fun i : Fin S.L => WeightComponents.translationInRing hC (Fin.castAdd S.jetData.rank i)) i) p : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) := by
      have h := WeightComponents.coe_coactionInRing hC S.ρ hρ S.M (rename Sum.inl p)
      rw [WeightComponents.coactionInRing, MvPolynomial.aeval_rename] at h
      exact h.symm
    
    have hU : ((WeightComponents.firstUnitPoint hC (AlgHom.id k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) =
        WeightComponents.firstUnitInRing hC :=
      (WeightComponents.map_firstUnitInRing hC (AlgHom.id k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra))).symm
    have hUinv : (((WeightComponents.firstUnitInRing hC : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)))⁻¹ ∈ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) := by
      have h1 : (((WeightComponents.firstUnitPoint hC (AlgHom.id k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)))⁻¹ : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)ˣ) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) *
          (WeightComponents.firstUnitPoint hC (AlgHom.id k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) = 1 := Units.inv_mul _
      rw [hU] at h1
      have h2 := congrArg (fun z : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) => (z : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField))) h1
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h2
      rw [← eq_inv_of_mul_eq_one_left h2]
      exact Subtype.prop _
    have hU0 : ((WeightComponents.firstUnitInRing hC : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) ≠ 0 := by
      intro h0
      rw [h0, inv_zero] at hUinv
      have h1 : (((WeightComponents.firstUnitPoint hC (AlgHom.id k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)))⁻¹ : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)ˣ) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) *
          (WeightComponents.firstUnitPoint hC (AlgHom.id k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) = 1 := Units.inv_mul _
      rw [hU] at h1
      have h2 := congrArg (fun z : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) => (z : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField))) h1
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, h0, mul_zero] at h2
      exact zero_ne_one h2
    have hx : ∀ i, ((WeightComponents.coordinateInRing hC i : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) =
        algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (S.ambientCoordinate i) := fun i => rfl
    have ht0 : ((WeightComponents.coordinateInRing hC tVar : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) ≠ 0 := by
      rw [hx]
      exact (map_ne_zero _).mpr S.functionFieldParameter_ne_zero
    have hT0 : (((WeightComponents.coordinateInRing hC tVar * WeightComponents.firstUnitInRing hC) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) ≠ 0 := by
      rw [Subalgebra.coe_mul]
      exact mul_ne_zero ht0 hU0
    
    have F6 : ∀ q : MvPolynomial (Fin S.L) k, ((aeval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i)) q : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) =
        algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (S.baseEmbedding q) := by
      intro q
      have h := congrArg (fun φ : MvPolynomial (Fin S.L) k →ₐ[k] (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) => φ q)
        (show ((coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)).val.comp (aeval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i))) =
            (IsScalarTower.toAlgHom k S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)).comp S.baseEmbedding from
          MvPolynomial.algHom_ext fun i => by
            simp only [AlgHom.comp_apply, aeval_X, Subalgebra.coe_val, IsScalarTower.coe_toAlgHom',
              baseEmbedding, rename_X]
            rfl)
      exact h
    
    have hpI : p ∈ S.quotientIdealI := S.span_idealGenerators_eq ▸ Ideal.subset_span hp
    have hB : (aeval (fun i : Fin S.L => ∑ j, valueMatrix S.ρ (WeightComponents.groupCoordinateMap hC) (WeightComponents.isUnit_groupCoordinateMap_det hC) i j * WeightComponents.coordinateInRing hC (Sum.inl j)) p : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) ∈ Ideal.span
        ((fun q : MvPolynomial (Fin S.L) k => (aeval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i)) q : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra))) '' ↑S.baseIdealGenerators) := by
      have hu := WeightComponents.isUnit_groupCoordinateMap_det hC
      have hst : (aeval fun i => ∑ j, MvPolynomial.C (GroupoidQuotient.representationEval S.ρ
            (groupElement (WeightComponents.groupCoordinateMap hC) hu)
            (unitU (WeightComponents.groupCoordinateMap hC) hu)
            (unitV (WeightComponents.groupCoordinateMap hC) hu) i j) * X j) p ∈
          Ideal.map (map (algebraMap k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra))) S.quotientIdealI :=
        (S.quotientStable ((coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) (groupElement (WeightComponents.groupCoordinateMap hC) hu)
          (unitU (WeightComponents.groupCoordinateMap hC) hu)
          (unitV (WeightComponents.groupCoordinateMap hC) hu)).1 p hpI
      have hle : Ideal.map (map (algebraMap k (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra))) S.quotientIdealI ≤
          (Ideal.span ((fun q : MvPolynomial (Fin S.L) k => (aeval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i)) q : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra))) ''
            ↑S.baseIdealGenerators)).comap (MvPolynomial.eval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i))) := by
        rw [Ideal.map_le_iff_le_comap, ← S.span_idealGenerators_eq, Ideal.span_le]
        intro q hq
        rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, MvPolynomial.eval_map,
          ← MvPolynomial.aeval_def]
        exact Ideal.subset_span ⟨q, hq, rfl⟩
      have hmem := hle hst
      rw [Ideal.mem_comap] at hmem
      have e2 : ((MvPolynomial.aeval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i)) : MvPolynomial (Fin S.L) (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) →ₐ[(coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)] (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)).restrictScalars k).comp
          (aeval fun i => ∑ j, MvPolynomial.C (GroupoidQuotient.representationEval S.ρ
            (groupElement (WeightComponents.groupCoordinateMap hC) hu)
            (unitU (WeightComponents.groupCoordinateMap hC) hu)
            (unitV (WeightComponents.groupCoordinateMap hC) hu) i j) * X j) = aeval (fun i : Fin S.L => ∑ j, valueMatrix S.ρ (WeightComponents.groupCoordinateMap hC) (WeightComponents.isUnit_groupCoordinateMap_det hC) i j * WeightComponents.coordinateInRing hC (Sum.inl j)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [valueMatrix]
      have e3 := congrArg (fun φ : MvPolynomial (Fin S.L) k →ₐ[k] (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) => φ p) e2
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.coe_aeval_eq_eval] at e3
      rw [← e3]
      exact hmem
    
    have hT : (((WeightComponents.coordinateInRing hC tVar * WeightComponents.firstUnitInRing hC) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) ^ S.M =
        algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (S.tCoordinate ^ S.M) *
          ((WeightComponents.firstUnitInRing hC : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) ^ S.M := by
      rw [Subalgebra.coe_mul, mul_pow, map_pow, hx]
      rfl
    have hC5 : ∀ z ∈ Ideal.span
        ((fun q : MvPolynomial (Fin S.L) k => (aeval (fun i : Fin S.L => WeightComponents.coordinateInRing hC (Sum.inl i)) q : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra))) '' ↑S.baseIdealGenerators),
        ((z : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) / (((WeightComponents.coordinateInRing hC tVar * WeightComponents.firstUnitInRing hC) : (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)) ^ S.M ∈ (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨q, hq, rfl⟩ := hz
        rw [F6, hT, div_mul_eq_div_div, ← map_div₀, div_eq_mul_inv _ (_ ^ S.M), ← inv_pow]
        exact Subalgebra.mul_mem _ (hbase _ (S.div_parameter_pow_mem_initialAlgebra hq))
          (Subalgebra.pow_mem _ hUinv _)
      | zero => simp
      | add z w _ _ hz hw =>
        rw [Subalgebra.coe_add, add_div]
        exact Subalgebra.add_mem _ hz hw
      | smul c z _ hz =>
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
        exact Subalgebra.mul_mem _ c.2 hz
    
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
      (aeval_add_mul_sub_mem_span (fun i : Fin S.L => ∑ j, valueMatrix S.ρ (WeightComponents.groupCoordinateMap hC) (WeightComponents.isUnit_groupCoordinateMap_det hC) i j * WeightComponents.coordinateInRing hC (Sum.inl j)) (fun i : Fin S.L => WeightComponents.translationInRing hC (Fin.castAdd S.jetData.rank i)) ((WeightComponents.coordinateInRing hC tVar * WeightComponents.firstUnitInRing hC) ^ S.M) p)
    have hsum := eq_add_of_sub_eq' hd.symm
    rw [map_div₀, map_pow, F1, F2, hsum, coe_add_mul_pow_div _ _ d _ _ hT0]
    exact Subalgebra.add_mem _ (hC5 _ hB) d.2
  rw [baseAlgebra] at hf
  have key : Algebra.adjoin k (Set.range S.ambientCoordinate ∪
      (fun p => S.baseEmbedding p / S.tCoordinate ^ S.M) '' ↑S.baseIdealGenerators) ≤
      ((coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra)).comap (S.coaction hρ) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨v, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hpoly (X v)
    · exact hgen p hp
  exact key hf

theorem initialAlgebra_invariant (hρ : IsRepresentation S.ρ) : S.CoactionPreservesBaseAlgebra hρ := by
  intro D _ _ a f hf
  exact coordinateRing_mono_of_le _ _ (D.initialAlgebra_le_patch a)
    (coaction_mem_coordinateRing_of_mem S hρ hf)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
