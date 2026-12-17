import Desingularization.SemistableReduction.LogChartAlgebra.ClosureIdealSheaf
namespace Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section

variable {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}

theorem mem_radical_closure_of_mem_spanIn (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {R : Subalgebra k K} {Sπ : Set K}
    (hS : Sπ ⊆ R) (hg : ∀ g ∈ Sπ, ∃ N : ℕ, g ^ N ∈ Desingularization.LogRegularModels.extendByClosure V J R) :
    ∀ h ∈ Desingularization.LogRegularModels.spanIn R Sπ, h ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.extendByClosure V J R) := by
  let N : Ideal R :=
    { carrier := {x | (x : K) ∈ Desingularization.LogRegularModels.extendByClosure V J R}
      add_mem' := fun {a b} ha hb => add_mem_closeUp hVr hV hJ ha hb
      zero_mem' := zero_mem_closeUp hVr hV hJ R
      smul_mem' := fun c x hx => by
        show ((c * x : R) : K) ∈ Desingularization.LogRegularModels.extendByClosure V J R
        rw [Subalgebra.coe_mul]
        exact mul_mem_extendByClosure hVr hV hJ c.2 hx }
  have claim : ∀ h ∈ span R Sπ, ∃ hh : h ∈ R, (⟨h, hh⟩ : R) ∈ N.radical := by
    intro h hh
    induction hh using span_induction with
    | mem x hx =>
      obtain ⟨n, hn⟩ := hg x hx
      refine ⟨hS hx, n, ?_⟩
      show ((⟨x, hS hx⟩ ^ n : R) : K) ∈ Desingularization.LogRegularModels.extendByClosure V J R
      rw [SubmonoidClass.coe_pow]
      exact hn
    | zero => exact ⟨zero_mem _, N.radical.zero_mem⟩
    | add x y _ _ a b =>
      obtain ⟨hx, ax⟩ := a
      obtain ⟨hy, ay⟩ := b
      exact ⟨add_mem hx hy, N.radical.add_mem ax ay⟩
    | smul r x _ a =>
      obtain ⟨hx, ax⟩ := a
      exact ⟨mul_mem r.2 hx, N.radical.mul_mem_left r ax⟩
  intro h hh
  obtain ⟨hhR, n, hn⟩ := claim h hh
  refine ⟨hhR, n, subset_span ?_⟩
  have hpow : ((⟨h, hhR⟩ ^ n : R) : K) ∈ Desingularization.LogRegularModels.extendByClosure V J R := hn
  rwa [SubmonoidClass.coe_pow] at hpow

theorem isCosupportedIn_extendByClosure (hB : SubalgebraSpectrumProperties k) (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {W : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}
    (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal W π) (hcos : Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback W π)) : Desingularization.LogRegularModels.IsCosupportedIn W (Desingularization.LogRegularModels.extendByClosure V J) π := by
  intro R hR h hh
  obtain ⟨A, hA, hRA, hAW⟩ := hVr.pt hW hR
  obtain ⟨Sπ, -, hSA, -, hSπ⟩ := hπ A hA hAW
  rw [hSπ R hRA] at hh
  refine mem_radical_closure_of_mem_spanIn hVr hV hJ (fun x hx => le_of_mem_spec hRA (hSA hx)) (fun g hg => ?_) h hh
  obtain ⟨N, hN⟩ := exists_pow_mem_closure hB hVr hV hJ hcos hA hAW hSπ hg (hSA hg)
  exact ⟨N, closeUp_mono (le_of_mem_spec hRA) hN⟩

theorem isInvariantIdeal_extendByClosure (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (W : Desingularization.LogRegularModels.Model k K)
    {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} (hGV : G.IsCoveredByInvariantCharts V) (hGJ : G.IsInvariantIdeal V J) : G.IsInvariantIdeal W (Desingularization.LogRegularModels.extendByClosure V J) := by
  intro A hA hGA _
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_invariant_chart_cover hB hVr hV hGV hA hGA
  refine ⟨{f | f ∈ Desingularization.LogRegularModels.extendByClosure V J A ∧ IsHomogeneous G f}, fun f hf => hf.1.1, fun f hf => hf.2, fun R hR =>
    closeUp_eq_spanIn hVr hV hJ (le_of_mem_spec hR) (fun f hf => hf.1) (closure_subset_spanIn_closure_of_mem_spec hB hVr hV hJ hA hR) (fun f hf => ?_)⟩
  obtain ⟨t, c, hc, hfe⟩ := hG.decomp hGA hf.1
  have hcl : ∀ l ∈ t, c l ∈ Desingularization.LogRegularModels.extendByClosure V J A := by
    intro l hl
    refine ⟨(hc l).2, fun R' hR' hle => ?_⟩
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    obtain ⟨hBc, hGB, hAB, hBV⟩ := hsB B hBs
    obtain ⟨S, -, hShom, hS⟩ := hGJ B hBc hGB hBV
    have hsum : (∑ l ∈ t, c l) ∈ Desingularization.LogRegularModels.spanIn B S := hB.span_local.2 fun R'' hR'' => by
      rw [← hS R'' hR'', ← hfe]
      exact hf.2 R'' (hBV hR'') (hAB.trans (le_of_mem_spec hR''))
    have hmem := hG.comp t c hGB hShom (fun l => (hc l).1) hsum l hl
    rw [hS R' hR'B]
    exact spanIn_mono (le_of_mem_spec hR'B) S hmem
  rw [hfe]
  exact (span R _).sum_mem fun l hl => subset_span ⟨hcl l hl, l, (hc l).1⟩

end

end Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
