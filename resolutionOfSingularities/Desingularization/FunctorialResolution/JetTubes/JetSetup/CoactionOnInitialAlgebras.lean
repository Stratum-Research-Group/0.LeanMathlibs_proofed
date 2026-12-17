import Desingularization.FunctorialResolution.JetTubes.JetSetup.InitialAlgebras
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

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

private theorem aeval_add_mul_sub_mem_span {σ k' R : Type*} [CommRing k'] [CommRing R] [Algebra k' R]
    (p : MvPolynomial σ k') (a τ : σ → R) (c : R) :
    aeval (fun i => a i + c * τ i) p - aeval a p ∈ Ideal.span {c} := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ x : σ → R, Ideal.Quotient.mk (Ideal.span {c}) (aeval x p) =
      aeval (fun i => Ideal.Quotient.mkₐ k' (Ideal.span {c}) (x i)) p := fun x => by
    rw [← Ideal.Quotient.mkₐ_eq_mk k', ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [key, key]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  have hc : Ideal.Quotient.mkₐ k' (Ideal.span {c}) c = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self c
  simp only [map_add, map_mul, hc, zero_mul, add_zero]

theorem coaction_mem_regularFunctions_of_mem_initialAlgebra (hρ : IsRepresentation S.ρ) : ∀ f ∈ S.baseAlgebra, S.coaction hρ f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra := by
  set R0 := coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra with hR0def
  have hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ R0 := by
    apply Algebra.adjoin_mono
    exact Set.union_subset_union_left _ (Set.union_subset_union_left _ (Set.image_mono S.polynomialSubalgebra_le_initialAlgebra))
  have hT : S.coaction hρ S.tCoordinate ≠ 0 := (map_ne_zero (S.coaction hρ)).mpr S.functionFieldParameter_ne_zero
  have key : ∀ p ∈ (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)),
      S.coaction hρ (S.baseEmbedding p / S.tCoordinate ^ S.M) ∈ R0 := by
    intro p hp
    have hpI : p ∈ S.quotientIdealI := S.span_idealGenerators_eq ▸ Ideal.subset_span hp
    let W : R0 := WeightComponents.coactionCoordinate hR S.ρ S.M (Sum.inr (Sum.inl ()))
    have hW : ((W : R0) : S.GroupFunctionField) = S.coaction hρ S.tCoordinate :=
      WeightComponents.coe_coactionCoordinate hR S.ρ hρ S.M _
    have hE : S.coaction hρ (S.baseEmbedding p) =
        ((WeightComponents.coactionInRing hR S.ρ S.M (rename Sum.inl p) : R0) : S.GroupFunctionField) := by
      rw [WeightComponents.coe_coactionInRing hR S.ρ hρ S.M]
      rfl
    let u0 := WeightComponents.firstUnitPoint hR (AlgHom.id k R0)
    let v0 := WeightComponents.secondUnitPoint hR (AlgHom.id k R0)
    let g0 := WeightComponents.groupPoint hR (AlgHom.id k R0)
    let yR : Fin S.L → R0 := fun i => WeightComponents.coordinateInRing hR (Sum.inl i)
    let Ty : R0 := WeightComponents.coordinateInRing hR tVar
    let aR : Fin S.L → R0 := fun i => ∑ i', valueMatrix S.ρ (WeightComponents.groupCoordinateMap hR)
      (WeightComponents.isUnit_groupCoordinateMap_det hR) i i' * yR i'
    let τ : Fin S.L → R0 := fun i => WeightComponents.translationInRing hR (Fin.castAdd S.jetData.rank i)
    have hWdef : W = Ty * (u0 : R0) := by
      show Ty * WeightComponents.firstUnitInRing hR = _
      rw [← WeightComponents.map_firstUnitInRing hR (AlgHom.id k R0)]
      rfl
    have hcoact : WeightComponents.coactionInRing hR S.ρ S.M (rename Sum.inl p) =
        aeval (fun i => aR i + W ^ S.M * τ i) p := by
      show aeval _ (rename Sum.inl p) = _
      rw [MvPolynomial.aeval_rename]
      rfl
    have hV : ∀ i i', valueMatrix S.ρ (WeightComponents.groupCoordinateMap hR)
        (WeightComponents.isUnit_groupCoordinateMap_det hR) i i' = representationEval S.ρ g0 u0 v0 i i' :=
      fun i i' => WeightComponents.map_representationValue (hR := hR) (ρ1 := S.ρ) (ψ := AlgHom.id k R0) i i'
    have hgen : ∀ g ∈ (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)),
        aeval yR g ∈ Ideal.span {Ty ^ S.M} := by
      intro g hg
      rw [Ideal.mem_span_singleton']
      have hmem : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g / S.tCoordinate ^ S.M) ∈ R0 := by
        show _ ∈ Algebra.adjoin k _
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, S.div_parameter_pow_mem_initialAlgebra hg, rfl⟩))
      refine ⟨⟨_, hmem⟩, ?_⟩
      apply Subtype.ext
      have hyR : ((aeval yR g : R0) : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g) := by
        have h : R0.val.comp (aeval yR) = (IsScalarTower.toAlgHom k S.AmbientFunctionField S.GroupFunctionField).comp S.baseEmbedding :=
          MvPolynomial.algHom_ext fun i => by
          rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
          show _ = algebraMap S.AmbientFunctionField S.GroupFunctionField (algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (rename Sum.inl (X i)))
          rw [rename_X]
          rfl
        exact congrArg (fun φ : MvPolynomial (Fin S.L) k →ₐ[k] S.GroupFunctionField => φ g) h
      rw [hyR]
      show algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding g / S.tCoordinate ^ S.M) *
        (algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate) ^ S.M = _
      rw [map_div₀, map_pow, div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr S.functionFieldParameter_ne_zero))]
    have hstab : aeval aR p ∈ Ideal.span {Ty ^ S.M} := by
      have h1 := (S.quotientStable R0 g0 u0 v0).1 p hpI
      let ev : MvPolynomial (Fin S.L) R0 →ₐ[R0] R0 := aeval yR
      have hle : Ideal.map (MvPolynomial.map (algebraMap k R0)) S.quotientIdealI ≤ (Ideal.span {Ty ^ S.M}).comap ev := by
        rw [Ideal.map_le_iff_le_comap, ← S.span_idealGenerators_eq, Ideal.span_le]
        intro g hg
        rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap]
        show (aeval yR) (MvPolynomial.map (algebraMap k R0) g) ∈ _
        rw [MvPolynomial.aeval_map_algebraMap]
        exact hgen g hg
      have h2 := hle h1
      have hcomp : (ev.restrictScalars k).comp (aeval fun i => ∑ j, C (representationEval S.ρ g0 u0 v0 i j) * X j) = aeval aR := by
        refine MvPolynomial.algHom_ext fun i => ?_
        simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, AlgHom.coe_restrictScalars', aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, aR, hV, ev]
      have h3 : ev ((aeval fun i => ∑ j, C (representationEval S.ρ g0 u0 v0 i j) * X j) p) = aeval aR p :=
        congrArg (fun φ : MvPolynomial (Fin S.L) k →ₐ[k] R0 => φ p) hcomp
      rw [← h3]
      exact h2
    have hdvd : Ideal.span {Ty ^ S.M} ≤ Ideal.span {W ^ S.M} := by
      rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨((u0⁻¹ : R0ˣ) : R0) ^ S.M, ?_⟩
      rw [hWdef, ← mul_pow, mul_assoc, Units.mul_inv, mul_one]
    have htot : WeightComponents.coactionInRing hR S.ρ S.M (rename Sum.inl p) ∈ Ideal.span {W ^ S.M} := by
      rw [hcoact, ← sub_add_cancel (aeval (fun i => aR i + W ^ S.M * τ i) p) (aeval aR p)]
      exact Ideal.add_mem _ (aeval_add_mul_sub_mem_span p aR τ (W ^ S.M)) (hdvd hstab)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp htot
    rw [map_div₀, map_pow, hE, ← hz, ← hW, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_div_assoc,
      div_self (pow_ne_zero _ (hW ▸ hT)), mul_one]
    exact z.2
  intro f hf
  have hle : S.baseAlgebra ≤ Subalgebra.comap (S.coaction hρ) R0 := by
    show Algebra.adjoin k _ ≤ _
    refine Algebra.adjoin_le ?_
    rintro x (⟨w, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact WeightComponents.coaction_mem hR S.ρ hρ S.M (X w)
    · exact key p hp
  exact hle hf

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
