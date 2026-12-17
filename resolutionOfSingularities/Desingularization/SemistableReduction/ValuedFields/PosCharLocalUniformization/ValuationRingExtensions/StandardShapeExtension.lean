import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ShapeIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.SeparableSpan
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.PBasis
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.MonomialSubfield
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

noncomputable def ramifiedUniformizer (x : Fin r → Ω) (W : Fin s → Ω) : Fin (r + s) → Ω :=
  Sum.elim x W ∘ finSumFinEquiv.symm

theorem transcendentalElement_mem (j : Fin (r + s)) : ramifiedUniformizer x W j ∈ grothendieckGroup C x W θ := by
  unfold ramifiedUniformizer
  rw [Function.comp_apply]
  generalize finSumFinEquiv.symm j = k
  rcases k with i | l
  · exact subset_adjoin C _ (Or.inl (Or.inl ⟨i, rfl⟩))
  · exact subset_adjoin C _ (Or.inl (Or.inr ⟨l, rfl⟩))

theorem primitiveElement_mem : θ ∈ grothendieckGroup C x W θ := subset_adjoin C _ (Or.inr rfl)

noncomputable def uniformizer (C : Subfield Ω) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) :
    Fin (r + s) → grothendieckGroup C x W θ := fun j => ⟨ramifiedUniformizer x W j, transcendentalElement_mem j⟩

noncomputable abbrev BaseChangeField (C : Subfield Ω) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) :
    IntermediateField C (grothendieckGroup C x W θ) := adjoin C (Set.range (uniformizer C x W θ))

theorem coordinate_mem (i : Fin r) : x i ∈ grothendieckGroup C x W θ := subset_adjoin C _ (Or.inl (Or.inl ⟨i, rfl⟩))

theorem generator_mem_valuationRing (l : Fin s) : W l ∈ grothendieckGroup C x W θ := subset_adjoin C _ (Or.inl (Or.inr ⟨l, rfl⟩))

theorem mem_extension (k : Fin r ⊕ Fin s) (z : grothendieckGroup C x W θ) (hz : z.1 = Sum.elim x W k) :
    z ∈ BaseChangeField C x W θ := by
  refine subset_adjoin C _ ⟨finSumFinEquiv k, ?_⟩
  apply Subtype.ext
  rw [hz]
  simp [uniformizer, ramifiedUniformizer]

noncomputable def ExtensionValuationRing (C : Subfield Ω) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (l : Fin s) :
    BaseChangeField C x W θ := ⟨⟨W l, generator_mem_valuationRing l⟩, mem_extension (Sum.inr l) _ rfl⟩

noncomputable def extensionEmbedding (C : Subfield Ω) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) :
    MvPolynomial (Fin s) C →+* BaseChangeField C x W θ :=
  MvPolynomial.eval₂Hom (algebraMap C (BaseChangeField C x W θ)) (ExtensionValuationRing C x W θ)

theorem extensionMap_comp : ((grothendieckGroup C x W θ).val.toRingHom.comp (algebraMap (BaseChangeField C x W θ) (grothendieckGroup C x W θ))).comp
    (extensionEmbedding C x W θ) = evalWeight C W := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [extensionEmbedding, evalWeight]
  · intro l; simp [extensionEmbedding, evalWeight, ExtensionValuationRing]

theorem aeval_generators_eq (Q : Polynomial (MvPolynomial (Fin s) C)) :
    ((Polynomial.aeval (⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ) (Q.map (extensionEmbedding C x W θ)) : grothendieckGroup C x W θ) : Ω) =
      (Q.map (evalWeight C W)).eval θ := by
  rw [Polynomial.aeval_def]
  have h := Polynomial.hom_eval₂ (Q.map (extensionEmbedding C x W θ)) (algebraMap (BaseChangeField C x W θ) (grothendieckGroup C x W θ))
    (grothendieckGroup C x W θ).val.toRingHom ⟨θ, primitiveElement_mem⟩
  refine h.trans ?_
  rw [Polynomial.eval₂_map, extensionMap_comp, Polynomial.eval_map]
  rfl

set_option maxHeartbeats 400000 in
theorem valuedSetup_of_shape {p : ℕ} (hp : p.Prime) (hS : LocalUniformizationSetting p w C) (hsh : IsSemistableShape w C x W θ) :
    Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.ReductionData p C (grothendieckGroup C x W θ) (r + s) (uniformizer C x W θ) := by
  have : CharP Ω p := hS.1
  have hCp : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  obtain ⟨-, P, -, -, hroot, hder⟩ := hsh.2.2.1
  have hsep : IsSeparable (BaseChangeField C x W θ) (⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ) := by
    refine Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.isSeparable_of_isRoot (BaseChangeField C x W θ) (P.map (extensionEmbedding C x W θ)) _ ?_ ?_
    · have h := (aeval_generators_eq (x := x) P).trans hroot
      exact_mod_cast h
    · intro hz
      rw [Polynomial.derivative_map] at hz
      have h := aeval_generators_eq (x := x) (W := W) (θ := θ) (Polynomial.derivative P)
      rw [hz, ← Polynomial.derivative_map] at h
      have h0 : (Polynomial.derivative (P.map (evalWeight C W))).eval θ = 0 := by
        rw [← h]; rfl
      rw [h0, map_zero] at hder
      exact zero_ne_one hder
  have htop : (adjoin (BaseChangeField C x W θ) {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}) = ⊤ := by
    have hF : (adjoin C (Set.range (uniformizer C x W θ) ∪ {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}) :
        IntermediateField C (grothendieckGroup C x W θ)) = ⊤ := by
      have hle : grothendieckGroup C x W θ ≤
          lift (adjoin C (Set.range (uniformizer C x W θ) ∪ {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)})) := by
        show adjoin C _ ≤ _
        rw [adjoin_le_iff]
        rintro z ((⟨i, rfl⟩ | ⟨l, rfl⟩) | hz)
        · refine (mem_lift (⟨x i, coordinate_mem i⟩ : grothendieckGroup C x W θ)).2 (subset_adjoin C _ (Or.inl
            ⟨finSumFinEquiv (Sum.inl i), Subtype.ext (by simp [uniformizer, ramifiedUniformizer])⟩))
        · refine (mem_lift (⟨W l, generator_mem_valuationRing l⟩ : grothendieckGroup C x W θ)).2 (subset_adjoin C _ (Or.inl
            ⟨finSumFinEquiv (Sum.inr l), Subtype.ext (by simp [uniformizer, ramifiedUniformizer])⟩))
        · rw [Set.mem_singleton_iff.1 hz]
          exact (mem_lift (⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)).2 (subset_adjoin C _ (Or.inr rfl))
      rw [eq_top_iff]
      intro z _
      exact (mem_lift z).1 (hle z.2)
    have hle2 : (adjoin C (Set.range (uniformizer C x W θ) ∪ {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}) :
        IntermediateField C (grothendieckGroup C x W θ)) ≤
          (adjoin (BaseChangeField C x W θ) {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}).restrictScalars C := by
      rw [adjoin_le_iff]
      rintro z (⟨j, rfl⟩ | hz)
      · exact (mem_restrictScalars C).2
          ((adjoin (BaseChangeField C x W θ) _).algebraMap_mem ⟨uniformizer C x W θ j, subset_adjoin C _ ⟨j, rfl⟩⟩)
      · rw [Set.mem_singleton_iff.1 hz]
        exact (mem_restrictScalars C).2 (mem_adjoin_simple_self _ _)
    rw [hF, top_le_iff, restrictScalars_eq_top_iff] at hle2
    exact hle2
  have e : (adjoin (BaseChangeField C x W θ) {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}) ≃ₐ[BaseChangeField C x W θ] grothendieckGroup C x W θ :=
    (equivOfEq htop).trans topEquiv
  have : FiniteDimensional (BaseChangeField C x W θ) (adjoin (BaseChangeField C x W θ) {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}) :=
    adjoin.finiteDimensional hsep.isIntegral
  have : Algebra.IsSeparable (BaseChangeField C x W θ) (adjoin (BaseChangeField C x W θ) {(⟨θ, primitiveElement_mem⟩ : grothendieckGroup C x W θ)}) :=
    (isSeparable_adjoin_simple_iff_isSeparable _ _).2 hsep
  have hind : AlgebraicIndependent C (uniformizer C x W θ) :=
    AlgebraicIndependent.of_comp (grothendieckGroup C x W θ).val
      ((algebraicIndependent_of_shape hsh).comp _ finSumFinEquiv.symm.injective)
  have hfd : FiniteDimensional (BaseChangeField C x W θ) (grothendieckGroup C x W θ) :=
    LinearEquiv.finiteDimensional e.toLinearEquiv
  have hse : Algebra.IsSeparable (BaseChangeField C x W θ) (grothendieckGroup C x W θ) := AlgEquiv.Algebra.isSeparable e
  exact ⟨hp, hCp, hS.2.2.2.1, hind, hfd, hse⟩

end

theorem extension_of_standardShape (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkOfVertexNormalForm p w C := by
  intro hp hS r s x W θ hsh a ha
  have hS1 := valuedSetup_of_shape hp hS hsh
  obtain ⟨φ, hφ⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.exists_ringHom p C (grothendieckGroup C x W θ) (r + s) (uniformizer C x W θ) hS1
  obtain ⟨h, hh⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.isSeparable_of_span_monomials p C (grothendieckGroup C x W θ) (r + s) (uniformizer C x W θ) hS1 φ hφ ⟨a, ha⟩
  obtain ⟨c, hc⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.span_monomials_eq_top p C (grothendieckGroup C x W θ) (r + s) (uniformizer C x W θ) hS1
    (⟨a, ha⟩ - (h ^ p - h))
  have hc0 : c (fun _ => ⟨0, hp.pos⟩) = 0 := by rw [← hφ _ c hc]; exact hh
  let σ : (Fin r ⊕ Fin s → Fin p) ≃ (Fin (r + s) → Fin p) :=
    Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)
  have hmon : ∀ I, ((Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.monomial p (r + s) (uniformizer C x W θ) (σ I) : grothendieckGroup C x W θ) : Ω) =
      uniformizerMonomial (Sum.elim x W) I := by
    intro I
    unfold Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning.monomial uniformizerMonomial
    push_cast
    exact Equiv.prod_comp finSumFinEquiv.symm (fun k => Sum.elim x W k ^ (I k : ℕ))
  refine ⟨h, h.2, fun I => (c (σ I) : Ω), fun I => (c (σ I)).2, fun I hI => ?_, ?_⟩
  · have : σ I = fun _ => ⟨0, hp.pos⟩ := by
      funext j; apply Fin.ext; simp [σ, Equiv.arrowCongr_apply, hI]
    simp only [this, hc0]; rfl
  · have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [hc']
    refine ((Equiv.sum_comp σ _).symm).trans (Finset.sum_congr rfl fun I _ => ?_)
    rw [hmon I]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
