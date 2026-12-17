import Foliation.AllRanks.Global.InvariantIdeals.ReesCriterionStability

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Up

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegralClosureStable_of_le_of_eq_span [CharZero k] [Desingularization.PerfectBaseField k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (C₁ C₂ : Subalgebra k E) (P c : Set E) (h12 : C₁ ≤ C₂) (hfg₂ : C₂.FG)
    (hnorm₂ : ∀ x ∈ fractionFieldIn C₂, IsIntegral C₂ x → x ∈ C₂) (hc : c ⊆ C₁)
    (hT : foliationLogDerivationExtensions K F C₂ P = derivationSpan (C₂ : Set E) (foliationLogDerivationExtensions K F C₁ P)) (hS₁ : IsIntegralClosureStable K F C₁ P c) :
    IsIntegralClosureStable K F C₂ P c := by
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hc_icl : ∀ (R : Subalgebra k E), c ⊆ Desingularization.LogRegularModels.integralClosureIdeal R c := fun R x hx =>
    hIcl.span.2.2.1 (Submodule.subset_span hx)
  intro θ hθ x hx hxi
  rw [hT] at hθ
  obtain ⟨n, b, δ, hb, hδ, rfl⟩ := hθ
  have key : ∀ i, δ i x ∈ Desingularization.LogRegularModels.integralClosureIdeal C₂ c := by
    intro i
    have hδ₂ : δ i ∈ foliationLogDerivationExtensions K F C₂ P := by
      rw [hT]
      exact ⟨1, fun _ => 1, fun _ => δ i, fun _ => C₂.one_mem, fun _ => hδ i, by simp⟩
    have hδC₂ : ∀ z ∈ C₂, δ i z ∈ C₂ := ((mem_foliationLogDerivationExtensions_iff K F C₂ P (δ i)).1 hδ₂).2.1
    have hδC₁ : ∀ z ∈ C₁, δ i z ∈ C₁ := ((mem_foliationLogDerivationExtensions_iff K F C₁ P (δ i)).1 (hδ i)).2.1
    have hJ₀ : integralClosureIdeal C₁ c ⊆ C₂ := fun y hy => h12 hy.1
    have hstab : ∀ z ∈ spanIn C₂ (integralClosureIdeal C₁ c), δ i z ∈ spanIn C₂ (integralClosureIdeal C₁ c) :=
      derivation_mem_spanIn C₂ (integralClosureIdeal C₁ c) (δ i) hδC₂ (fun y hy =>
        Submodule.subset_span (show δ i y ∈ integralClosureIdeal C₁ c from ⟨hδC₁ y hy.1, hS₁ (δ i) (hδ i) y hy.1 hy.2⟩))
    have heq : Desingularization.LogRegularModels.integralClosureIdeal C₂ (integralClosureIdeal C₁ c) = Desingularization.LogRegularModels.integralClosureIdeal C₂ c := by
      apply le_antisymm
      · apply hIcl.mono le_rfl
        intro y hy
        exact hIcl.mono h12 (hc_icl C₂) hy.2
      · apply hIcl.mono le_rfl
        intro y hy
        exact hIcl.span.2.2.1 (Submodule.subset_span (show y ∈ integralClosureIdeal C₁ c from ⟨hc hy, hc_icl C₁ hy⟩))
    have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal C₂ (integralClosureIdeal C₁ c) := by rw [heq]; exact hxi
    have := icl_derivation_stable C₂ hfg₂ hnorm₂ (δ i) hδC₂ hJ₀ hstab hx hx'
    rwa [heq] at this
  rw [derivation_finsetSum_apply]
  have hspan : ∀ z ∈ spanIn C₂ (Desingularization.LogRegularModels.integralClosureIdeal C₂ c), z ∈ Desingularization.LogRegularModels.integralClosureIdeal C₂ c := fun z hz => by
    rw [← hIcl.span.1]; exact hz
  apply hspan
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [Derivation.smul_apply, smul_eq_mul]
  have := Submodule.smul_mem (Submodule.span C₂ (Desingularization.LogRegularModels.integralClosureIdeal C₂ c)) (⟨b i, hb i⟩ : C₂) (Submodule.subset_span (key i))
  simpa [Subalgebra.smul_def] using this

theorem fg_of_isEtaleOver {C C' : Subalgebra k E} (hC : C.FG) (h : IsEtaleOver C C') : C'.FG := by
  obtain ⟨hle, hE⟩ := h
  letI : Algebra C C' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.Etale C C' := hE
  haveI : IsScalarTower k C C' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hC
  haveI : Algebra.FiniteType C C' := inferInstance
  haveI : Algebra.FiniteType k C' := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  exact (Subalgebra.fg_iff_finiteType C').2 inferInstance

end Up

section L6d

def EtaleBaseChangeGoodCover : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ A' : Subalgebra k E, IsEtaleOver A A' → IsIntegrallyClosed A' →
    IsEtaleOver A₁ (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) ∧ IsGoodAdmissibleCover K F A' (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P ∧
    foliationLogDerivationExtensions K F (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P =
      derivationSpan (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁) : Set E) (foliationLogDerivationExtensions K F A₁ P)

theorem etaleBaseChangeGoodCoverStable_of_etaleBaseChangeGoodCover (h3 : EtaleBaseChangeGoodCover.{u}) : EtaleBaseChangeGoodCoverStable.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood c hc hcos A' hA' hA'n
  obtain ⟨h1, h2, h3'⟩ := h3 k E K hK F A A₁ P hA hKA hPA hP0 hgood A' hA' hA'n
  refine ⟨h1, h2, h3', fun hS => ?_⟩
  obtain ⟨hfg₁, -⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hfg₂ := fg_of_isEtaleOver hfg₁ h1
  have hc₁ : c ⊆ A₁ := fun x hx => le_admissibleCover hgood.1 (hc hx)
  exact isIntegralClosureStable_of_le_of_eq_span K F A₁ _ P c h1.1 hfg₂ (normalizationIn_integrallyClosed A' _) hc₁ h3' hS

end L6d

end Foliation.AllRanks.Global.InvariantIdeals
