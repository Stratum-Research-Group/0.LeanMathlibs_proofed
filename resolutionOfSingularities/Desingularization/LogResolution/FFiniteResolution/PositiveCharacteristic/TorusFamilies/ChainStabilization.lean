import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainWords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCoeffsIn_radicalIn_and_isUnitMultiple_of_stabilizes (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : IsOpenIn V W) (c : PresentationChain F V)
    (hInv : F.G.IsCoveredByGradedCharts V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) (hJinv : F.G.IsHomogeneousIdeal V J)
    (hst : ∀ m ∈ c.M, m.StabilizesIdeal V J) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K} (hp : IsMember c R p) :
    (∀ f ∈ J R, HasCoeffsIn (radicalIn R (J R)) (p.τ f)) ∧ ∀ m ∈ monomials J R, IsUnitMultiple R p.τ m := by
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hIdealSheafProperties.at_pt ⟨subset_rfl, hVW.2⟩ hJ hR
  have hpt : IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 R hR
    exact ⟨A, hA, hRA⟩
  have hnorm : IsNormal R := (hB.pt hpt).2.1
  have hf0J : f0 ∈ J R := by rw [hJT]; exact Submodule.subset_span hf0T
  have h1 : ∀ f ∈ J R, HasCoeffsIn (radicalIn R (J R)) (p.τ f) := by
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · have hk := (hT.invIdl_iff c.isTor hInv hJ).mp hJinv R hR
      intro f hf d
      exact subset_radical hJR (hk f hf d)
    · intro f hf d
      exact hIcl.sub hnorm hJR (hst m hm R hR p hpm f hf d)
  refine ⟨h1, fun m hm => ?_⟩
  have hkp := (preserves_and_radius_mem_of_mem hB hVar hK hT hW hVW.1 c hInv hR hp).1
  exact hK.kmono p.τ p.id0 hpt hkp hJR ⟨f0, hf0J, hf0⟩ h1 hm.1 hm.2.1 hm.2.2

theorem inv_pullback_and_coefIn_radical (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    (hMod : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (c : PresentationChain F V) (hWm : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hInv : F.G.IsCoveredByGradedCharts V) :
    IsStable c V (pullback F.X F.π) ∧ ∀ R ∈ V, ∀ p, IsMember c R p →
      (∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radicalIn R (pullback F.X F.π R)) (p.τ f)) ∧
      ∀ m ∈ monomials (pullback F.X F.π) R, IsUnitMultiple R p.τ m := by
  obtain ⟨hW, -, -, hQ, -⟩ := hMod.var hWm
  have hJ : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  have hJinv : F.G.IsHomogeneousIdeal V (pullback F.X F.π) := fun A hA hAi hAV => hQ.2.1 A hA hAi (hAV.trans hVW.1)
  exact ⟨⟨hJ, hJinv, c.πst⟩, fun R hR p hp =>
    hasCoeffsIn_radicalIn_and_isUnitMultiple_of_stabilizes hB hVar hK hT hIcl hIdealSheafProperties hW hVW c hInv hJ hJinv c.πst hR hp⟩

theorem eqv_and_eqv_normalizedBlowup (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {V : BirationalSpace k K} (c : PresentationChain F V) {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hI : IsStable c V J) :
    IsEquivariant c V ∧ IsEquivariant c (normalizedBlowup V J) := by
  obtain ⟨hJ, hJinv, hst⟩ := hI
  refine ⟨fun R hR p hp => (preserves_and_radius_mem_of_mem hB hVar hK hT hV subset_rfl c hInv hR hp).1, ?_⟩
  intro R' hR' p hp
  rcases hp with rfl | ⟨m, hm, i, rfl, R₀, hR₀, hd⟩
  · exact hT.keeps_sp c.isTor ((hNormalizedBlowupProperties.var hV hJ).2.2.2 F.G hInv hJinv) R' hR'
  · obtain ⟨hA, hAV, halg, -⟩ := m.chart i
    obtain ⟨S, hSfin, hSA, -, hSJ⟩ := hJ (m.A i) hA hAV
    have hAR' : m.A i ≤ R' := le_trans (hB.spec_iff.mp hR₀).2.1 hd.1
    obtain ⟨s, hs, hs0, hR'b⟩ := (hNormalizedBlowupProperties.charts hV hAV ⟨hSA, hSJ⟩).mp ⟨hR', hAR'⟩
    obtain ⟨hkA, -⟩ := hK.kalg halg
    have hcond : ∀ R ∈ spec (m.A i), ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R S)) ((m.p i).τ f) := by
      intro R hR f hf
      have h := hst m hm R (hAV hR) (m.p i) ⟨i, rfl, R, hR, dominates_refl R⟩ f
        (by rw [hSJ R hR]; exact Submodule.subset_span hf)
      rw [hSJ R hR] at h
      exact h
    have hkb := (hK.preserves_normalizedBlowupChart (m.p i).τ (m.p i).id0 hA hkA hSfin hSA hs hs0 hcond).1
    exact hK.kloc (m.p i).τ (m.p i).id0 hkb (hB.spec_iff.mp hR'b).2

theorem hasCoeffsIn_radicalIn_and_isUnitMultiple_of_dominates (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hIcl : IntegralClosureProperties k) (hIdealSheafProperties : IdealSheafProperties k)
    (hMod : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (c : PresentationChain F V) (hWm : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hInv : F.G.IsCoveredByGradedCharts V) (S : Subalgebra k K) (hS : IsPoint S)
    (hRd : ∃ R ∈ V, Dominates S R) (p : LocalPresentation k K) (hp : IsMember c S p) (hkS : Preserves p.τ S) :
    (∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radicalIn S (pullback F.X F.π S)) (p.τ f)) ∧
      ∀ m ∈ monomials (pullback F.X F.π) S, IsUnitMultiple S p.τ m := by
  obtain ⟨R, hR, hd⟩ := hRd
  obtain ⟨hW, -, hMW, -, -⟩ := hMod.var hWm
  have hSloc : IsLocalSubalgebra S := (hB.pt hS).1
  have hpR : IsMember c R p := by
    rcases hp with h | ⟨m, hm, hpm⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, by rw [← at_eq_of_dominates_of_subset_variety hVar hW hVW.1 m (hVW.1 hR) hSloc hd]; exact hpm⟩
  have hpi := inv_pullback_and_coefIn_radical hB hVar hK hT hIcl hIdealSheafProperties hMod c hWm hVW hInv
  obtain ⟨h1, -⟩ := hpi.2 R hR p hpR
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hJT⟩ := hIdealSheafProperties.at_pt ⟨subset_rfl, hVW.2⟩ hpi.1.1 hR
  have hJS : pullback F.X F.π S = spanIn S (pullback F.X F.π R) := by
    rw [← hIdealSheafProperties.pull_pull F.var hW hMW.1 hSloc ⟨R, hVW.1 hR, hd⟩]
    exact hIdealSheafProperties.pull_at hW (hVW.1 hR) hSloc hd
  have hsub : spanIn S (pullback F.X F.π R) ⊆ spanIn S (pullback F.X F.π S) := fun x hx => by
    rw [hJS]; exact Submodule.subset_span hx
  have h2 : ∀ f ∈ pullback F.X F.π R, HasCoeffsIn (spanIn S (radicalIn S (pullback F.X F.π S))) (p.τ f) := fun f hf d =>
    Submodule.subset_span (radical_mono hd.1 hsub (h1 f hf d))
  have h3 : ∀ f ∈ pullback F.X F.π S, HasCoeffsIn (radicalIn S (pullback F.X F.π S)) (p.τ f) := by
    intro f hf d
    rw [hJS] at hf
    exact spanIn_radical_subset (hK.kspan p.τ hkS h2 f hf d)
  refine ⟨h3, fun m hm => ?_⟩
  have hJSS : pullback F.X F.π S ⊆ S := by
    rw [hJS]; exact spanIn_subset (fun x hx => hd.1 (hJR hx))
  have hf0S : f0 ∈ pullback F.X F.π S := by
    rw [hJS]; exact Submodule.subset_span (by rw [hJT]; exact Submodule.subset_span hf0T)
  exact hK.kmono p.τ p.id0 hS hkS hJSS ⟨f0, hf0S, hf0⟩ h3 hm.1 hm.2.1 hm.2.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties
