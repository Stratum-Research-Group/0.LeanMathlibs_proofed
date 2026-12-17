import Desingularization.SemistableReduction.SeriesFamilies.StableNormalizedBlowup
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationWords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.hasCoeffsIn_radical_and_mapsToUnitMultiple_of_isStable (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hIcl : IntegralClosureProperties k) (hCoherentIdealProperties : CoherentIdealProperties k)
    {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (hInv : F.G.IsCoveredByInvariantCharts V) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (hJinv : F.G.IsInvariantIdeal V J)
    (hst : ∀ m ∈ c.M, m.IsStable V J) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K} (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p) :
    (∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (J R)) (p.τ f)) ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials J R, MapsToUnitMultiple R p.τ m := by
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hCoherentIdealProperties.at_pt ⟨subset_rfl, hVW.2⟩ hJ hR
  have hpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 R hR
    exact ⟨A, hA, hRA⟩
  have hnorm : IsNormal R := (hB.pt hpt).2.1
  have hf0J : f0 ∈ J R := by rw [hJT]; exact Submodule.subset_span hf0T
  have h1 : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (J R)) (p.τ f) := by
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · have hk := (hT.invIdl_iff c.isTor hInv hJ).mp hJinv R hR
      intro f hf d
      exact subset_radical hJR (hk f hf d)
    · intro f hf d
      exact hIcl.sub hnorm hJR (hst m hm R hR p hpm f hf d)
  refine ⟨h1, fun m hm => ?_⟩
  have hkp := (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.preservesCoeffs_of_isMember hB hVar hK hT hW hVW.1 c hInv hR hp).1
  exact hK.kmono p.τ p.id0 hpt hkp hJR ⟨f0, hf0J, hf0⟩ h1 hm.1 hm.2.1 hm.2.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isStable_pullback_and_mapsToUnitMultiple (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hIcl : IntegralClosureProperties k) (hCoherentIdealProperties : CoherentIdealProperties k)
    (hMod : NormalizedBlowupModelProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hWm : F.IsNormalizedBlowupModel W)
    (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hInv : F.G.IsCoveredByInvariantCharts V) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V (Desingularization.LogRegularModels.pullback F.X F.π) ∧ ∀ R ∈ V, ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p →
      (∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R)) (p.τ f)) ∧
      ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, MapsToUnitMultiple R p.τ m := by
  obtain ⟨hW, -, -, hQ, -⟩ := hMod.var hWm
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  have hJinv : F.G.IsInvariantIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := fun A hA hAi hAV => hQ.2.1 A hA hAi (hAV.trans hVW.1)
  exact ⟨⟨hJ, hJinv, c.πst⟩, fun R hR p hp =>
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.hasCoeffsIn_radical_and_mapsToUnitMultiple_of_isStable hB hVar hK hT hIcl hCoherentIdealProperties hW hVW c hInv hJ hJinv c.πst hR hp⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isEquivariant_normalizedBlowup_of_isStable (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hNormalizedBlowupCharts : NormalizedBlowupChartDescription k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hInv : F.G.IsCoveredByInvariantCharts V) (hI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c (Desingularization.LogRegularModels.normalizedBlowup V J) := by
  obtain ⟨hJ, hJinv, hst⟩ := hI
  refine ⟨fun R hR p hp => (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.preservesCoeffs_of_isMember hB hVar hK hT hV subset_rfl c hInv hR hp).1, ?_⟩
  intro R' hR' p hp
  rcases hp with rfl | ⟨m, hm, i, rfl, R₀, hR₀, hd⟩
  · exact hT.keeps_sp c.isTor ((hNormalizedBlowupCharts.var hV hJ).2.2.2 F.G hInv hJinv) R' hR'
  · obtain ⟨hA, hAV, halg, -⟩ := m.chart i
    obtain ⟨S, hSfin, hSA, -, hSJ⟩ := hJ (m.A i) hA hAV
    have hAR' : m.A i ≤ R' := le_trans (hB.spec_iff.mp hR₀).2.1 hd.1
    obtain ⟨s, hs, hs0, hR'b⟩ := (hNormalizedBlowupCharts.charts hV hAV ⟨hSA, hSJ⟩).mp ⟨hR', hAR'⟩
    obtain ⟨hkA, -⟩ := hK.kalg halg
    have hcond : ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), ∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R S)) ((m.p i).τ f) := by
      intro R hR f hf
      have h := hst m hm R (hAV hR) (m.p i) ⟨i, rfl, R, hR, dominates_refl R⟩ f
        (by rw [hSJ R hR]; exact Submodule.subset_span hf)
      rw [hSJ R hR] at h
      exact h
    have hkb := (hK.preserves_normalizedBlowupChart (m.p i).τ (m.p i).id0 hA hkA hSfin hSA hs hs0 hcond).1
    exact hK.kloc (m.p i).τ (m.p i).id0 hkb (hB.spec_iff.mp hR'b).2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.hasCoeffsIn_radical_and_mapsToUnitMultiple_of_dominates (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hIcl : IntegralClosureProperties k) (hCoherentIdealProperties : CoherentIdealProperties k)
    (hMod : NormalizedBlowupModelProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hWm : F.IsNormalizedBlowupModel W)
    (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hInv : F.G.IsCoveredByInvariantCharts V) (S : Subalgebra k K) (hS : IsPoint S)
    (hRd : ∃ R ∈ V, Desingularization.LogRegularModels.Dominates S R) (p : LocalPresentation k K) (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c S p) (hkS : PreservesCoeffs p.τ S) :
    (∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π S, HasCoeffsIn (Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.pullback F.X F.π S)) (p.τ f)) ∧
      ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) S, MapsToUnitMultiple S p.τ m := by
  obtain ⟨R, hR, hd⟩ := hRd
  obtain ⟨hW, -, hMW, -, -⟩ := hMod.var hWm
  have hSloc : IsLocalSubalgebra S := (hB.pt hS).1
  have hpR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := by
    rcases hp with h | ⟨m, hm, hpm⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, by rw [← presentationsAt_eq_of_dominates hVar hW hVW.1 m (hVW.1 hR) hSloc hd]; exact hpm⟩
  have hpi := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties.isStable_pullback_and_mapsToUnitMultiple hB hVar hK hT hIcl hCoherentIdealProperties hMod c hWm hVW hInv
  obtain ⟨h1, -⟩ := hpi.2 R hR p hpR
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hCoherentIdealProperties.at_pt ⟨subset_rfl, hVW.2⟩ hpi.1.1 hR
  have hJS : Desingularization.LogRegularModels.pullback F.X F.π S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X F.π R) := by
    rw [← hCoherentIdealProperties.pull_pull F.var hW hMW.1 hSloc ⟨R, hVW.1 hR, hd⟩]
    exact hCoherentIdealProperties.pull_at hW (hVW.1 hR) hSloc hd
  have hsub : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X F.π R) ⊆ Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X F.π S) := fun x hx => by
    rw [hJS]; exact Submodule.subset_span hx
  have h2 : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, HasCoeffsIn (Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.pullback F.X F.π S))) (p.τ f) := fun f hf d =>
    Submodule.subset_span (radical_subset_radical_of_le hd.1 hsub (h1 f hf d))
  have h3 : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π S, HasCoeffsIn (Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.pullback F.X F.π S)) (p.τ f) := by
    intro f hf d
    rw [hJS] at hf
    exact span_radical_subset_radical (hK.kspan p.τ hkS h2 f hf d)
  refine ⟨h3, fun m hm => ?_⟩
  have hJSS : Desingularization.LogRegularModels.pullback F.X F.π S ⊆ S := by
    rw [hJS]; exact span_subset_of_subset (fun x hx => hd.1 (hJR hx))
  have hf0S : f0 ∈ Desingularization.LogRegularModels.pullback F.X F.π S := by
    rw [hJS]; exact Submodule.subset_span (by rw [hJT]; exact Submodule.subset_span hf0T)
  exact hK.kmono p.τ p.id0 hS hkS hJSS ⟨f0, hf0S, hf0⟩ h3 hm.1 hm.2.1 hm.2.2

end
end Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
