import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoherenceOfExtendedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {V : ModelSpace vk K} {J : IdealSheaf vk K}

theorem mem_radical_extendFrom_of_mem_span (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {R : Subalgebra vk.integer K} {Sπ : Set K}
    (hS : Sπ ⊆ R) (hg : ∀ g ∈ Sπ, ∃ N : ℕ, g ^ N ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R) :
    ∀ h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R Sπ, h ∈ radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R) := by
  let N : Ideal R :=
    { carrier := {x | (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R}
      add_mem' := fun {a b} ha hb => extendFrom_add_mem hVr hV hJ ha hb
      zero_mem' := extendFrom_zero_mem hVr hV hJ R
      smul_mem' := fun c x hx => by
        show ((c * x : R) : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R
        rw [Subalgebra.coe_mul]; exact extendFrom_mul_mem hVr hV hJ c.2 hx }
  have claim : ∀ h ∈ Submodule.span R Sπ, ∃ hh : h ∈ R, (⟨h, hh⟩ : R) ∈ N.radical := by
    intro h hh
    induction hh using span_induction with
    | mem x hx =>
      obtain ⟨n, hn⟩ := hg x hx
      refine ⟨hS hx, n, ?_⟩
      show ((⟨x, hS hx⟩ ^ n : R) : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R
      rw [SubmonoidClass.coe_pow]; exact hn
    | zero => exact ⟨zero_mem _, N.radical.zero_mem⟩
    | add x y _ _ a b =>
      obtain ⟨hx, ax⟩ := a; obtain ⟨hy, ay⟩ := b
      exact ⟨add_mem hx hy, N.radical.add_mem ax ay⟩
    | smul r x _ a =>
      obtain ⟨hx, ax⟩ := a
      exact ⟨mul_mem r.2 hx, N.radical.mul_mem_left r ax⟩
  intro h hh
  obtain ⟨hhR, n, hn⟩ := claim h hh
  refine ⟨hhR, n, subset_span ?_⟩
  have : ((⟨h, hhR⟩ ^ n : R) : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R := hn
  rwa [SubmonoidClass.coe_pow] at this

theorem isCosupportedIn_extendFrom (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {W : ModelSpace vk K} {π : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hπ : IsCoherentIdealSheaf W π) (hcos : IsCosupportedIn V J (pullback W π)) : IsCosupportedIn W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) π := by
  intro R hR h hh
  obtain ⟨A, hA, hRA, hAW⟩ := hVr.pt hW hR
  obtain ⟨Sπ, -, hSA, -, hSπ⟩ := hπ A hA hAW
  rw [hSπ R hRA] at hh
  refine mem_radical_extendFrom_of_mem_span hVr hV hJ (fun x hx => le_of_mem_spec hRA (hSA hx)) (fun g hg => ?_) h hh
  obtain ⟨N, hN⟩ := exists_pow_mem_extendFrom_of_isCosupportedIn hB hVr hV hJ hcos hA hAW hSπ hg (hSA hg)
  exact ⟨N, extendFrom_mono (le_of_mem_spec hRA) hN⟩

theorem isHomogeneousIdeal_extendFrom (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) (W : ModelSpace vk K)
    {j} {G : TorusGrading vk K j} (hGV : G.IsCoveredByHomogeneousCharts V) (hGJ : G.IsHomogeneousIdeal V J) : G.IsHomogeneousIdeal W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) := by
  intro A hA hGA _
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_homogeneous_affineChart_cover hB hVr hV hGV hA hGA
  refine ⟨{f | f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A ∧ IsHomogeneous G f}, fun f hf => hf.1.1, fun f hf => hf.2, fun R hR =>
    extendFrom_eq_span hVr hV hJ (le_of_mem_spec hR) (fun f hf => hf.1) (extendFrom_subset_span_of_mem_spec hB hVr hV hJ hA hR) (fun f hf => ?_)⟩
  obtain ⟨t, c, hc, hfe⟩ := hG.decomp hGA hf.1
  have hcl : ∀ l ∈ t, c l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A := by
    intro l hl
    refine ⟨(hc l).2, fun R' hR' hle => ?_⟩
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    obtain ⟨hBc, hGB, hAB, hBV⟩ := hsB B hBs
    obtain ⟨S, -, hShom, hS⟩ := hGJ B hBc hGB hBV
    have hsum : (∑ l ∈ t, c l) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B S := hB.span_local.2 fun R'' hR'' => by
      rw [← hS R'' hR'', ← hfe]
      exact hf.2 R'' (hBV hR'') (hAB.trans (le_of_mem_spec hR''))
    have := hG.comp t c hGB hShom (fun l => (hc l).1) hsum l hl
    rw [hS R' hR'B]; exact span_mono_of_le (le_of_mem_spec hR'B) S this
  rw [hfe]
  exact (Submodule.span R _).sum_mem fun l hl => subset_span ⟨hcl l hl, l, (hc l).1⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
