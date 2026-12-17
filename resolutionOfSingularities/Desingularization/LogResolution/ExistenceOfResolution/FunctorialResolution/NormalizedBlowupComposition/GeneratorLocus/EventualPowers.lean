import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.EventualEffectiveCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSectionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.EventualPowers
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.pullback_eventually_pow_mul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.PullbackEventuallyPowMul.{u} := by
  intro X W _ _ π _ I J hI hnorm hsupp hN
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have hloc : ∀ w : W, ∃ (V : W.affineOpens) (d₀ : ℕ), w ∈ V.1 ∧ ∀ d ≥ d₀,
      ((I.comap π) ^ d * J).ideal V ≤ ((((I.comap π) ^ d * J).map π).comap π).ideal V := by
    intro w
    obtain ⟨U, hU⟩ := X.exists_affineOpens_mem (π w)
    obtain ⟨G, O, C⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_principal_chart_cover π I hN U
    obtain ⟨a, ha, hwa⟩ := C.hcov w hU
    have hfg : ∀ a (ha : a ∈ G), (J.ideal ⟨O a, C.hO a ha⟩).FG := fun a ha => by
      have := IsLocallyNoetherian.component_noetherian (X := W) ⟨O a, C.hO a ha⟩
      exact IsNoetherian.noetherian _
    obtain ⟨d₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_ideal_pow_mul_le_comap_map π I J U C hfg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_pow_mul_mem_range_app_of_isNormalizedBlowup π I hN hI hnorm U) ha
    exact ⟨⟨O a, C.hO a ha⟩, d₀, hwa, hd⟩
  choose V d₀ hwV hd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun w => ((V w).1 : Set W))
    (fun w => (V w).1.2) (fun w _ => Set.mem_iUnion.2 ⟨w, hwV w⟩)
  refine ⟨t.sup d₀, fun d hd' => le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : t => V i.1) ?_
    (fun i => hd i.1 d ((Finset.le_sup (f := d₀) i.2).trans hd'))
  rw [eq_top_iff]
  intro w _
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, hwi⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.EventualPowers
