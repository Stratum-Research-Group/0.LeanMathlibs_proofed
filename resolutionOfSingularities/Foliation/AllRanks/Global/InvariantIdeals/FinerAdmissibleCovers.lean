import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals
import Foliation.Compat.Algebra.ValuationSubalgebras

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Fin

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem admissibleCover_le_of_fractionFieldIn_le {A A₁ A₂ : Subalgebra k E} {P : Set E} (h₁ : IsAdmissibleCover A A₁ P)
    (h₂ : IsAdmissibleCover A A₂ P) (hfr : fractionFieldIn A₁ ≤ fractionFieldIn A₂) : A₁ ≤ A₂ := by
  obtain ⟨-, L₁, hL₁, -, rfl, -⟩ := h₁
  obtain ⟨-, L₂, hL₂, -, rfl, -⟩ := h₂
  intro x hx
  refine Algebra.mem_inf.2 ⟨isIntegral_of_mem_normalizationIn hx, ?_⟩
  exact fractionFieldIn_normalizationIn_le A L₂ (hfr (mem_fractionFieldIn_of_mem _ hx))

theorem le_admissibleCover {A A₁ : Subalgebra k E} {P : Set E} (h₁ : IsAdmissibleCover A A₁ P) : A ≤ A₁ := by
  obtain ⟨-, L₁, hL₁, -, rfl, -⟩ := h₁
  exact le_normalizationIn A L₁ hL₁

theorem isIntegral_mono_subalgebra {A O : Subalgebra k E} (h : A ≤ O) {x : E} (hx : IsIntegral A x) : IsIntegral O x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id E) rfl hx

theorem icl_descend [Desingularization.PerfectBaseField k] {A A₁ A₂ : Subalgebra k E} {P : Set E} (h₂ : IsAdmissibleCover A A₂ P)
    (hAA₁ : A ≤ A₁) (c : Set E) {y : E} (hy : y ∈ Desingularization.LogRegularModels.integralClosureIdeal A₂ c) : y ∈ Desingularization.LogRegularModels.integralClosureIdeal A₁ c := by
  obtain ⟨-, L₂, hL₂, -, rfl, -⟩ := h₂
  rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).val] at hy ⊢
  intro O hO hA₁O
  apply hy O hO
  intro x hx
  have hAO : A ≤ O := hAA₁.trans hA₁O
  exact Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isNormal_of_isValuationSubalgebra hO x (isIntegral_mono_subalgebra hAO (isIntegral_of_mem_normalizationIn hx))

theorem isIntegralClosureStable_finerCover_iff_of_finerCovers (h5 : FinerCoverGood.{u}) : IntegralClosureStableIffFinerCover.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood c hc hcos A₂ hadm₂ hfr
  obtain ⟨hθA₂, hT, -⟩ := h5 k E K hK F A A₁ P hA hKA hPA hP0 hgood A₂ hadm₂ hfr
  obtain ⟨hfg₂, hnorm₂⟩ := admissibleCover_fg_integrallyClosed hA hadm₂
  have hA₁A₂ : A₁ ≤ A₂ := admissibleCover_le_of_fractionFieldIn_le hgood.1 hadm₂ hfr
  have hAA₁ : A ≤ A₁ := le_admissibleCover hgood.1
  have hcA₁ : c ⊆ A₁ := fun x hx => hAA₁ (hc hx)
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hc_icl : ∀ (R : Subalgebra k E), c ⊆ Desingularization.LogRegularModels.integralClosureIdeal R c := fun R x hx =>
    hIcl.span.2.2.1 (Submodule.subset_span hx)
  constructor
  · intro hS₁ θ hθ x hx hxi
    rw [hT] at hθ
    obtain ⟨n, b, δ, hb, hδ, rfl⟩ := hθ

    have key : ∀ i, δ i x ∈ Desingularization.LogRegularModels.integralClosureIdeal A₂ c := by
      intro i
      have hδA₂ : ∀ z ∈ A₂, δ i z ∈ A₂ := hθA₂ (δ i) (hδ i)
      set J₀ : Set E := {y | y ∈ A₁ ∧ y ∈ Desingularization.LogRegularModels.integralClosureIdeal A₁ c} with hJ₀
      have hJ₀A₂ : J₀ ⊆ A₂ := fun y hy => hA₁A₂ hy.1
      have hδA₁ : ∀ z ∈ A₁, δ i z ∈ A₁ := ((mem_foliationLogDerivationExtensions_iff K F A₁ P (δ i)).1 (hδ i)).2.1
      have hstab : ∀ z ∈ spanIn A₂ J₀, δ i z ∈ spanIn A₂ J₀ :=
        derivation_mem_spanIn A₂ J₀ (δ i) hδA₂ (fun y hy =>
          Submodule.subset_span ⟨hδA₁ y hy.1, hS₁ (δ i) (hδ i) y hy.1 hy.2⟩)
      have heq : Desingularization.LogRegularModels.integralClosureIdeal A₂ J₀ = Desingularization.LogRegularModels.integralClosureIdeal A₂ c := by
        apply le_antisymm
        · apply hIcl.mono le_rfl
          intro y hy
          exact hIcl.mono hA₁A₂ (hc_icl A₂) hy.2
        · apply hIcl.mono le_rfl
          intro y hy
          exact hIcl.span.2.2.1 (Submodule.subset_span ⟨hcA₁ hy, hc_icl A₁ hy⟩)
      have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal A₂ J₀ := by rw [heq]; exact hxi
      have := icl_derivation_stable A₂ hfg₂ hnorm₂ (δ i) hδA₂ hJ₀A₂ hstab hx hx'
      rwa [heq] at this
    rw [derivation_finsetSum_apply]
    have hspan : ∀ z ∈ spanIn A₂ (Desingularization.LogRegularModels.integralClosureIdeal A₂ c), z ∈ Desingularization.LogRegularModels.integralClosureIdeal A₂ c := fun z hz => by
      rw [← hIcl.span.1]; exact hz
    apply hspan
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [Derivation.smul_apply, smul_eq_mul]
    have := Submodule.smul_mem (Submodule.span A₂ (Desingularization.LogRegularModels.integralClosureIdeal A₂ c)) (⟨b i, hb i⟩ : A₂)
      (Submodule.subset_span (key i))
    simpa [Subalgebra.smul_def] using this
  · intro hS₂ θ hθ x hx hxi
    have hθ₂ : θ ∈ foliationLogDerivationExtensions K F A₂ P := by
      rw [hT]
      exact ⟨1, fun _ => 1, fun _ => θ, fun _ => A₂.one_mem, fun _ => hθ, by simp⟩
    have hxi₂ : x ∈ Desingularization.LogRegularModels.integralClosureIdeal A₂ c := hIcl.mono hA₁A₂ (hc_icl A₂) hxi
    have h1 := hS₂ θ hθ₂ x (hA₁A₂ hx) hxi₂
    exact icl_descend hadm₂ hAA₁ c h1

end Fin

end Foliation.AllRanks.Global.InvariantIdeals
