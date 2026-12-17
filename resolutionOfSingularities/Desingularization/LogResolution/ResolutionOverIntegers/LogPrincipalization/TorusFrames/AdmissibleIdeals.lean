import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MixedCharacteristicBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem liesOver_trans {W₁ W₂ W₃ : PointSpace Λ K} (h₁ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W₁ W₂) (h₂ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W₂ W₃) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W₁ W₃ := by
  intro R hR
  obtain ⟨R₂, hR₂, hd₂⟩ := h₁ R hR
  obtain ⟨R₃, hR₃, hd₃⟩ := h₂ R₂ hR₂
  exact ⟨R₃, hR₃, dominates_trans hd₂ hd₃⟩

theorem liesOver_of_subset {V W : PointSpace Λ K} (h : V ⊆ W) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V W := fun R hR => ⟨R, h hR, dominates_refl R⟩

theorem exists_isCentredAt_normalizedBlowup (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {W V : PointSpace Λ K} {J : IdealSheaf Λ K}
    {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hinv : F.G.IsCoveredByHomogeneousCharts V)
    (hJ : F.IsAdmissibleIdeal V J) (hw : w ∈ F.tube F.X) (hR : R ∈ V) (hc : w.IsCentredAt R) : ∃ R' ∈ normalizedBlowup V J, w.IsCentredAt R' := by
  have hcu := hM.closeUp K j F W V J hW hVW ⟨R, hR⟩ hinv hJ
  have hW' := hM.isModel_blowup hW hcu.1
  obtain ⟨R', ⟨hR'm, hc'⟩, -⟩ := hM.centre hW' hw
  obtain ⟨R₁, hR₁, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR'm
  have hc1 := isCentredAt_of_dominates hc' hd
  have heq : R₁ = R := (hM.centre hW hw).unique ⟨hR₁, hc1⟩ ⟨hVW.1 hR, hc⟩
  have hres := hN.res (hM.var hW).1 hcu.1.1 hVW
  have hcg : normalizedBlowup V (extendByClosure V J) = normalizedBlowup V J := hN.congr (fun R hR => hcu.2 R hR)
  refine ⟨R', ?_, hc'⟩
  rw [← hcg, hres.1]
  exact ⟨hR'm, R, hR, heq ▸ hd⟩

theorem isAdmissibleIdeal_congr {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {V : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : F.IsAdmissibleIdeal V J)
    (he : ∀ R ∈ V, J R = J' R) : F.IsAdmissibleIdeal V J' := by
  refine ⟨fun A hA hAV => ?_, fun A hA hAi hAV => ?_, fun R hR => ?_⟩
  · obtain ⟨S, h1, h2, h3, h4⟩ := h.1 A hA hAV
    exact ⟨S, h1, h2, h3, fun R hR => (he R (hAV hR)).symm.trans (h4 R hR)⟩
  · obtain ⟨S, h1, h2, h4⟩ := h.2.1 A hA hAi hAV
    exact ⟨S, h1, h2, fun R hR => (he R (hAV hR)).symm.trans (h4 R hR)⟩
  · rw [← he R hR]; exact h.2.2 R hR

theorem stableOfEqOn_isHomogeneousCosupported {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) : StableOfEqOn (IsHomogeneousCosupported F) := fun _ _ _ he h => isAdmissibleIdeal_congr h he

theorem isAdmissibleIdeal_of_isMonomialIdealAt (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {V : PointSpace Λ K} {m : IdealSheaf Λ K}
    (hVv : IsNormalVariety V) (h1 : IsCoherentIdeal V m) (h2 : F.G.IsHomogeneousIdeal V m) (h3 : ∀ R ∈ V, IsMonomialIdealAt (frameBoundaryIdeal F) m R) :
    F.IsAdmissibleIdeal V m := by
  refine ⟨h1, h2, fun R hR => ?_⟩
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self hV hVv) h1 hR
  have hf : f ∈ m R := hT ▸ Submodule.subset_span hfT
  have hne : (m R ∩ boundaryMonoid (frameBoundaryIdeal F) R).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have h4 := h3 R hR
    unfold IsMonomialIdealAt at h4
    rw [hE] at h4
    rw [h4] at hf
    have : f ∈ (Submodule.span R (∅ : Set K)) := hf
    rw [Submodule.span_empty] at this
    exact hf0 ((Submodule.mem_bot R).1 this)
  obtain ⟨g, hgm, hgM⟩ := hne
  intro x hx
  obtain ⟨hxR, n, hn⟩ := hgM.2.2 hx
  exact ⟨hxR, n, spanIn_subset_spanIn (fun y hy => by
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact Submodule.subset_span hgm) hn⟩

theorem isAdmissibleIdeal_pullback (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {W V : PointSpace Λ K}
    {J : IdealSheaf Λ K} (hWv : IsNormalVariety W) (hVv : IsNormalVariety V) (hVW : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V W) (hWX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W F.X)
    (hWi : F.G.IsCoveredByHomogeneousCharts W) (hVi : F.G.IsCoveredByHomogeneousCharts V) (hJ : F.IsAdmissibleIdeal W J) : F.IsAdmissibleIdeal V (pullback W J) := by
  have hp := hI.pull_idl hWv (isOpenSubspace_self hV hVv) hVW hJ.1
  refine ⟨hp.1, hp.2.2 F.G hWi hVi hJ.2.1, fun R hR => ?_⟩
  have h := hp.2.1 (pullback F.X F.π) hJ.2.2 R hR
  obtain ⟨R₀, hR₀, hd⟩ := hVW R hR
  rwa [hI.pull_pull F.var hWv hWX (PullbackUnderDomination.isLocalSubalgebra_of_mem hB hV hVv hR) ⟨R₀, hR₀, hd⟩] at h

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
