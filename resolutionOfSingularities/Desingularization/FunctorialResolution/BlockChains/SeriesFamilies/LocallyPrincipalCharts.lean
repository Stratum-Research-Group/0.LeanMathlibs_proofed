import Desingularization.SemistableReduction.SeriesFamilies.LocallyPrincipalCharts
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PrincipalPullSpanIn
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.exists_chart_isGeneratedOn_singletons (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (ha : Desingularization.LogRegularModels.IsCoherentIdeal A.space a) (hb : Desingularization.LogRegularModels.IsCoherentIdeal A.space b) (hs : Desingularization.LogRegularModels.IsCoherentIdeal A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b))
    (hU : Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b))) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) :
    ∃ C₁ : Subalgebra k A.K, Desingularization.LogRegularModels.IsAffineChart C₁ ∧ R₀ ∈ Desingularization.LogRegularModels.spec C₁ ∧ Desingularization.LogRegularModels.spec C₁ ⊆ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b ∧
      ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ IsGeneratedOn C₁ (Desingularization.LogRegularModels.pullback A.space a) {f₀} ∧ IsGeneratedOn C₁ (Desingularization.LogRegularModels.pullback A.space b) {g₀} := by
  obtain ⟨f', g', hf', hg', hpa, hpb⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.exists_pull_eq_spanIn_singleton_of_mem_wallQuotientOpen hB hI hN hs hR₀
  obtain ⟨C₀, hC₀, hR₀C, hC₀U⟩ := hU.2 R₀ hR₀
  have hvar := (hN.var A.F.var hs).1
  have hidl : ∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (Desingularization.LogRegularModels.pullback A.space J) := fun J hJ =>
    (hI.pull_idl A.F.var (isOpenIn_self hV hvar) (normalizedBlowup_liesOver hB _ _) hJ).1
  have hsub : Desingularization.LogRegularModels.spec C₀ ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b) := hC₀U.trans hU.1
  obtain ⟨Sa, hSaf, hSaC, -, hSa⟩ := hidl a ha C₀ hC₀ hsub
  obtain ⟨Sb, hSbf, hSbC, -, hSb⟩ := hidl b hb C₀ hC₀ hsub
  obtain ⟨f₀, hfS, hf0, hfq, hfC⟩ := exists_mem_generates_near hB hR₀C hSaC hSa hf' hpa
  obtain ⟨g₀, hgS, hg0, hgq, hgC⟩ := exists_mem_generates_near hB hR₀C hSbC hSb hg' hpb
  let T : Set A.K := (fun t => t / f₀) '' Sa ∪ (fun t => t / g₀) '' Sb
  have hTf : T.Finite := (hSaf.image _).union (hSbf.image _)
  have hTR : T ⊆ R₀ := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hfq t ht
    · exact hgq t ht
  obtain ⟨h, hh, hhU, hTh⟩ := hB.spread hR₀C hTf hTR
  have hh0 : h ≠ 0 := hhU.2.1
  obtain ⟨hC₁, hspec⟩ := hB.away_chart hC₀ hh hh0
  have hle : C₀ ≤ away C₀ h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hsp : ∀ R ∈ Desingularization.LogRegularModels.spec (away C₀ h), R ∈ Desingularization.LogRegularModels.spec C₀ := fun R hR => by
    rw [hspec] at hR
    exact hR.1
  refine ⟨away C₀ h, hC₁, by rw [hspec]; exact ⟨hR₀C, hhU⟩, fun R hR => hC₀U (hsp R hR), f₀, g₀, hf0, hg0,
    ⟨Set.singleton_subset_iff.mpr (hle (hSaC hfS)), fun R hR => hfC _ hle (fun t ht => hTh (Or.inl ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩,
    ⟨Set.singleton_subset_iff.mpr (hle (hSbC hgS)), fun R hR => hgC _ hle (fun t ht => hTh (Or.inr ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩⟩
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
