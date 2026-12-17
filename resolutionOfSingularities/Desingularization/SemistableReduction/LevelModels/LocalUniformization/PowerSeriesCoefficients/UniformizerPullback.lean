import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationWords
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem algebraMap_uniformizer_mem_pullback (hMod : ModelProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V W : ModelSpace vk K} (hWm : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W)
    {R : Subalgebra vk.integer K} (hR : R ∈ V) : algebraMap k K F.ϖ ∈ pullback F.X F.π R := by
  obtain ⟨-, -, hMW, -, -⟩ := hMod.var hWm
  obtain ⟨R₀, hR₀, hd⟩ := hMW.1 R (hVW.1 hR)
  exact Submodule.subset_span ⟨R₀, hR₀, hd, by rw [F.const R₀ hR₀]; exact Submodule.subset_span rfl⟩

theorem uniformizer_ne_zero {j} (F : EquivariantVarietyWithBoundary vk K j) : F.ϖ ≠ 0 := fun h =>
  (Real.exp_pos (-1)).ne' (by rw [← F.nrm, h, map_zero]; rfl)

theorem hasCoeffsIn_radical_and_scalesByUnit_of_stabilizesIdeal (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) (hIdealSheafProperties : IdealSheafProperties vk)
    {j} {F : EquivariantVarietyWithBoundary vk K j} {V W : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : IsOpenSubspace V W) (c : PresentationChain F V)
    (hInv : F.G.IsCoveredByHomogeneousCharts V) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf V J) (hJinv : F.G.IsHomogeneousIdeal V J)
    (hst : ∀ m ∈ c.M, m.StabilizesIdeal V J) {R : Subalgebra vk.integer K} (hR : R ∈ V) {p : LocalPresentation vk K} (hp : IsMember c R p)
    {c₀ : k} (hc₀ : c₀ ≠ 0) (hcJ : algebraMap k K c₀ ∈ J R) :
    (∀ f ∈ J R, HasCoeffsIn (radical R (J R)) (p.τ f)) ∧ ∀ m ∈ monomials J R, ScalesByUnit R p.τ m := by
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hIdealSheafProperties.at_pt ⟨subset_rfl, hVW.2⟩ hJ hR
  have hpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 R hR
    exact ⟨A, hA, hRA⟩
  have hnorm : IsNormal R := (hB.pt hpt).2.1
  have hf0J : f0 ∈ J R := by rw [hJT]; exact Submodule.subset_span hf0T
  have h1 : ∀ f ∈ J R, HasCoeffsIn (radical R (J R)) (p.τ f) := by
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · have hk := (hT.invIdl_iff c.isTor hInv hJ).mp hJinv R hR
      intro f hf d
      exact subset_radical hJR (hk f hf d)
    · intro f hf d
      exact hIcl.sub hnorm hJR (hst m hm R hR p hpm f hf d)
  refine ⟨h1, fun m hm => ?_⟩
  have hkp := (mapsCoeffsInto_and_radius_mem_of_mem_chain hB hVar hK hT hW hVW.1 c hInv hR hp).1
  exact ScalesByUnit.scalesByUnit_of_subset_radical hK p.τ p.id0 p.lev hpt hkp hm.1 hc₀ (ChainLiftsToEquivariant.subset_radical hJR hcJ) hm.2.2

theorem isStable_pullback_and_hasCoeffsIn_radical (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) (hIdealSheafProperties : IdealSheafProperties vk)
    (hMod : ModelProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V W : ModelSpace vk K} (c : PresentationChain F V) (hWm : F.IsAdmissibleBlowup W)
    (hVW : IsOpenSubspace V W) (hInv : F.G.IsCoveredByHomogeneousCharts V) :
    IsStable c V (pullback F.X F.π) ∧ ∀ R ∈ V, ∀ p, IsMember c R p →
      (∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radical R (pullback F.X F.π R)) (p.τ f)) ∧
      ∀ m ∈ monomials (pullback F.X F.π) R, ScalesByUnit R p.τ m := by
  obtain ⟨hW, -, -, hQ, -⟩ := hMod.var hWm
  have hJ : IsCoherentIdealSheaf V (pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  have hJinv : F.G.IsHomogeneousIdeal V (pullback F.X F.π) := fun A hA hAi hAV => hQ.2.1 A hA hAi (hAV.trans hVW.1)
  exact ⟨⟨hJ, hJinv, c.πst⟩, fun R hR p hp => hasCoeffsIn_radical_and_scalesByUnit_of_stabilizesIdeal hB hVar hK hT hIcl hIdealSheafProperties hW hVW c hInv hJ hJinv c.πst hR hp
    (uniformizer_ne_zero F) (algebraMap_uniformizer_mem_pullback hMod hWm hVW hR)⟩

theorem eqv_self_and_normalizedBlowup (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j}
    {V : ModelSpace vk K} (c : PresentationChain F V) {J : IdealSheaf vk K} (hV : IsSeparatedVariety V) (hInv : F.G.IsCoveredByHomogeneousCharts V) (hI : IsStable c V J) :
    IsEquivariant c V ∧ IsEquivariant c (normalizedBlowup V J) := by
  obtain ⟨hJ, hJinv, hst⟩ := hI
  refine ⟨fun R hR p hp => (mapsCoeffsInto_and_radius_mem_of_mem_chain hB hVar hK hT hV subset_rfl c hInv hR hp).1, ?_⟩
  intro R' hR' p hp
  rcases hp with rfl | ⟨m, hm, i, rfl, R₀, hR₀, hd⟩
  · exact hT.keeps_sp c.isTor ((hNormalizedBlowupProperties.var hV hJ).2.2.2 F.G hInv hJinv) R' hR'
  · obtain ⟨hA, hAV, halg, -⟩ := m.chart i
    obtain ⟨S, hSfin, hSA, -, hSJ⟩ := hJ (m.A i) hA hAV
    have hAR' : m.A i ≤ R' := le_trans (hB.spec_iff.mp hR₀).2.1 hd.1
    obtain ⟨s, hs, hs0, hR'b⟩ := (hNormalizedBlowupProperties.charts hV hAV ⟨hSA, hSJ⟩).mp ⟨hR', hAR'⟩
    obtain ⟨hkA, -⟩ := hK.kalg halg
    have hcond : ∀ R ∈ spec (m.A i), ∀ f ∈ S, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R S)) ((m.p i).τ f) := by
      intro R hR f hf
      have h := hst m hm R (hAV hR) (m.p i) ⟨i, rfl, R, hR, dominates_refl R⟩ f
        (by rw [hSJ R hR]; exact Submodule.subset_span hf)
      rw [hSJ R hR] at h
      exact h
    have hkb := (hK.preserves_normalizedBlowupChart (m.p i).τ (m.p i).id0 hA hkA hSfin hSA hs hs0 hcond).1
    exact hK.kloc (m.p i).τ (m.p i).id0 hkb (hB.spec_iff.mp hR'b).2

theorem hasCoeffsIn_radical_and_unitMultiple_of_isMember (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hT : TorusPresentationProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) (hIdealSheafProperties : IdealSheafProperties vk)
    (hMod : ModelProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V W : ModelSpace vk K} (c : PresentationChain F V) (hWm : F.IsAdmissibleBlowup W)
    (hVW : IsOpenSubspace V W) (hInv : F.G.IsCoveredByHomogeneousCharts V) (S : Subalgebra vk.integer K) (hS : IsPoint S)
    (hRd : ∃ R ∈ V, Dominates S R) (p : LocalPresentation vk K) (hp : IsMember c S p) (hkS : MapsCoeffsInto p.τ S) :
    (∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radical S (pullback F.X F.π S)) (p.τ f)) ∧
      ∀ m ∈ monomials (pullback F.X F.π) S, ScalesByUnit S p.τ m := by
  obtain ⟨R, hR, hd⟩ := hRd
  obtain ⟨hW, -, hMW, -, -⟩ := hMod.var hWm
  have hSloc : IsLocalSubalgebra S := (hB.pt hS).1
  have hpR : IsMember c R p := by
    rcases hp with h | ⟨m, hm, hpm⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, by rw [← presentationsAt_eq_of_dominates hVar hW hVW.1 m (hVW.1 hR) hSloc hd]; exact hpm⟩
  have hpi := isStable_pullback_and_hasCoeffsIn_radical hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv
  obtain ⟨h1, -⟩ := hpi.2 R hR p hpR
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hIdealSheafProperties.at_pt ⟨subset_rfl, hVW.2⟩ hpi.1.1 hR
  have hJS : pullback F.X F.π S = span S (pullback F.X F.π R) := by
    rw [← hIdealSheafProperties.pull_pull F.var hW hMW.1 hSloc ⟨R, hVW.1 hR, hd⟩]
    exact hIdealSheafProperties.pull_at hW (hVW.1 hR) hSloc hd
  have hsub : span S (pullback F.X F.π R) ⊆ span S (pullback F.X F.π S) := fun x hx => by
    rw [hJS]; exact Submodule.subset_span hx
  have h2 : ∀ f ∈ pullback F.X F.π R, HasCoeffsIn (span S (radical S (pullback F.X F.π S))) (p.τ f) := fun f hf d =>
    Submodule.subset_span (radical_subset_radical_of_le hd.1 hsub (h1 f hf d))
  have h3 : ∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radical S (pullback F.X F.π S)) (p.τ f) := by
    intro f hf d
    rw [hJS] at hf
    exact span_radical_subset (hK.kspan p.τ hkS h2 f hf d)
  refine ⟨h3, fun m hm => ?_⟩
  have hJSS : pullback F.X F.π S ⊆ S := by
    rw [hJS]; exact span_subset_of_subset (fun x hx => hd.1 (hJR hx))
  have hf0S : f0 ∈ pullback F.X F.π S := by
    rw [hJS]; exact Submodule.subset_span (by rw [hJT]; exact Submodule.subset_span hf0T)
  have hcS : algebraMap k K F.ϖ ∈ pullback F.X F.π S := by
    rw [hJS]; exact Submodule.subset_span (algebraMap_uniformizer_mem_pullback hMod hWm hVW hR)
  exact ScalesByUnit.scalesByUnit_of_subset_radical hK p.τ p.id0 p.lev hS hkS hm.1 (uniformizer_ne_zero F) (ChainLiftsToEquivariant.subset_radical hJSS hcS) hm.2.2

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties
