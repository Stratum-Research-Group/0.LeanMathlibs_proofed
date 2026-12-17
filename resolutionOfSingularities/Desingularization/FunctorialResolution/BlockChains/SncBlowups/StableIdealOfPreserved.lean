import Desingularization.SemistableReduction.SncBlowups.StableIdealOfPreserved
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ModelPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stableIdealOfPreservedIdeal {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hM : NormalizedBlowupModelProperties k)
    (hN : NormalizedBlowupChartDescription k) (hI : CoherentIdealProperties k) (hCG : ClosureExtensionProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hCL : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k)
    (hEU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealOfPreservedIdeal k := by
  intro A s R₀ z l T j p hs hR₀ hl hTf hTR hπ hpn hK hj hj0 hz _hzR
  obtain ⟨n, hn⟩ := hpn
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hmodW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hM.isModel_blowup (hM.self A.F).1 hs.1
  obtain ⟨hWv, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) := isOpenSubspace_self hV hWv
  obtain ⟨-, c', hc'tor, hsame⟩ := hCL A.c (hM.self A.F).1 (isOpenSubspace_self hV hXv) A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.space s) hs hWo
  have hR₀loc : BirationalAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem hB hV hWv hR₀
  obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := id hR₀
  have hkeep : ∀ q, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R₀ q → PreservesCoeffs q.τ (Desingularization.LogRegularModels.spanIn R₀ T) := by
    obtain ⟨l', rfl, hl'⟩ := hl
    rintro q (rfl | ⟨m, hm, hq⟩)
    · exact hK _ (by simp)
    · obtain ⟨q', hq'l, hq'm⟩ := forall₂_exists_of_mem_left hl' m hm
      rw [hCh.at_dom m hXv hRX hR₀loc hdom] at hq hq'm
      exact (hCh.keeps_rep m hXv hRX hdom.1 hq'm hq).1 (hK q' (List.mem_cons_of_mem _ hq'l))
  obtain ⟨O₁, hO₁, hR₀O₁, -⟩ := hV.pt hWv hR₀
  obtain ⟨f, hfO, hfU, hTO⟩ := hB.spread hR₀O₁ hTf hTR
  obtain ⟨hOc, hOspec⟩ := hB.away_chart hO₁ hfO hfU.2.1
  have hR₀O : R₀ ∈ Desingularization.LogRegularModels.spec (away O₁ f) := by rw [hOspec]; exact ⟨hR₀O₁, hfU⟩
  let J₀ : Desingularization.LogRegularModels.IdealSheaf k A.K := fun R => Desingularization.LogRegularModels.spanIn R T
  have hJ₀ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.spec (away O₁ f)) J₀ :=
    hI.loc fun R hR => ⟨away O₁ f, T, hOc, hR, ⟨hTO, fun _ _ => rfl⟩, j, hj, hj0⟩
  obtain ⟨hJc, hJc_eq, -, -⟩ := hCG hWv (hV.spec_var hOc) hJ₀
  have hpowI : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) (powIdeal A.uniformizerIdeal n) := (hI.ops hWπ.1 hWπ.1).2.2.1 n
  let J₁ : Desingularization.LogRegularModels.IdealSheaf k A.K := addIdeal (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.spec (away O₁ f)) J₀) (powIdeal A.uniformizerIdeal n)
  have hJ₁ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) J₁ := (hI.ops hJc hpowI).2.1
  have hpowcos : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup A.space s) (powIdeal A.uniformizerIdeal n) A.uniformizerIdeal :=
    (hI.ops_cos hWo hWπ.1 hWπ.1 hWπ.2.2).2.2.2.1 n
  have hJ₁cos : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup A.space s) J₁ A.uniformizerIdeal := (hI.ops_cos hWo hpowI hJc hpowcos).2.2.1
  have hJ₁R₀ : J₁ R₀ ⊆ Desingularization.LogRegularModels.spanIn R₀ T := by
    show Desingularization.LogRegularModels.spanIn R₀ (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.spec (away O₁ f)) J₀ R₀ ∪ powIdeal A.uniformizerIdeal n R₀) ⊆ Desingularization.LogRegularModels.spanIn R₀ T
    rw [hJc_eq R₀ hR₀O]
    have h2 : powIdeal A.uniformizerIdeal n R₀ ⊆ Desingularization.LogRegularModels.spanIn R₀ T := by
      show (((Submodule.span R₀ (A.uniformizerIdeal R₀)) ^ n : Submodule R₀ A.K) : Set A.K) ⊆ Desingularization.LogRegularModels.spanIn R₀ T
      rw [hπ]
      unfold Desingularization.LogRegularModels.spanIn
      rw [Submodule.span_eq, span_singleton_pow]
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hn)
    exact Submodule.span_le.2 (Set.union_subset (fun x hx => hx) h2)
  have hTJ₁ : T ⊆ J₁ R₀ := by
    intro t ht
    show t ∈ Desingularization.LogRegularModels.spanIn R₀ (Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.spec (away O₁ f)) J₀ R₀ ∪ powIdeal A.uniformizerIdeal n R₀)
    rw [hJc_eq R₀ hR₀O]
    exact Submodule.subset_span (Or.inl (Submodule.subset_span ht))
  obtain ⟨Jst, hJst, hJJ, hlast⟩ := hSt.stab c' hWv hWinv hJ₁
  have hJstR₀ : Jst R₀ = Desingularization.LogRegularModels.spanIn R₀ T := by
    apply Set.Subset.antisymm
    · exact hlast R₀ hR₀ R₀ T hR₀loc (dominates_refl R₀)
        (fun q hq => hkeep q ((_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelDomination.isMember_iff_of_samePresentations hc'tor hsame hR₀).1 hq)) hJ₁R₀
    · obtain ⟨-, hsp, -⟩ := hI.at_pt hWo hJst.1 hR₀
      rw [← hsp]
      exact Submodule.span_mono ((hTJ₁).trans (hJJ R₀ hR₀).1)
  have hSInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) Jst :=
    ⟨hJst.1, fun R hR q hq => hJst.2 R hR q ((_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelDomination.isMember_iff_of_samePresentations hc'tor hsame hR).2 hq)⟩
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup A.space s) Jst A.uniformizerIdeal := fun R hR =>
    (hJ₁cos R hR).trans (radical_mono (hJJ R hR).1)
  obtain ⟨I, d, hIst, hIeq, -⟩ := hEU A s (Desingularization.LogRegularModels.normalizedBlowup A.space s) Jst hs hWo ⟨R₀, hR₀⟩ hSInv hcos
  refine ⟨I, hIst, ?_⟩
  rw [hIeq, hN.congr (fun R hR => (hCG hWv hWv hJst.1).2.1 R hR)]
  exact ((hN.at_pt hWv hJst.1 hR₀ hJstR₀).2 ⟨j, hj, hj0, hz⟩).1

end Desingularization.SemistableReduction.SingularLocusIdeals
