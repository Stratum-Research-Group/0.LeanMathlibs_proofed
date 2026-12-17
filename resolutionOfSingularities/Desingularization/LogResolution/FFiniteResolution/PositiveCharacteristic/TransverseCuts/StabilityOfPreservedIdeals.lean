import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.FamiliesAtPoint
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ModelsAtPoints

universe u

theorem preservedIdealIsStable_of_chainLiftsToBlowup {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hM : ModelProperties k)
    (hN : NormalizedBlowupProperties k) (hI : IdealSheafProperties k) (hCG : ClosureExtensionOfIdeal k) (hCh : ChainProperties k) (hSt : StabilityProperties k) (hCL : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToBlowup k)
    (hEU : StrictStableIdealExtends k) : LocalCubeCharts.ExistsStableIdealOfDominatedBlowupChartPoint k := by
  intro A s R₀ z l T j p hs hR₀ hl hTf hTR hπ hpn hK hj hj0 hz _hzR
  obtain ⟨n, hn⟩ := hpn
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hmodW : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := hM.isModel_normalizedBlowup (hM.self A.F).1 hs.1
  obtain ⟨hWv, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  have hWo : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := isOpenIn_self hV hWv
  obtain ⟨-, c', hc'tor, hsame⟩ :=
    hCL A.c (hM.self A.F).1 (isOpenIn_self hV hXv) A.F.inv s (normalizedBlowup A.space s) hs hWo
  have hR₀loc : BirationalSubalgebras.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem hB hV hWv hR₀
  obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := id hR₀
  have hkeep : ∀ q, IsMember A.c R₀ q → Preserves q.τ (spanIn R₀ T) := by
    obtain ⟨l', rfl, hl'⟩ := hl
    rintro q (rfl | ⟨m, hm, hq⟩)
    · exact hK _ (by simp)
    · obtain ⟨q', hq'l, hq'm⟩ := forall₂_exists_of_mem_left hl' m hm
      rw [hCh.at_dom m hXv hRX hR₀loc hdom] at hq hq'm
      exact (hCh.keeps_rep m hXv hRX hdom.1 hq'm hq).1 (hK q' (List.mem_cons_of_mem _ hq'l))
  obtain ⟨O₁, hO₁, hR₀O₁, -⟩ := hV.pt hWv hR₀
  obtain ⟨f, hfO, hfU, hTO⟩ := hB.spread hR₀O₁ hTf hTR
  obtain ⟨hOc, hOspec⟩ := hB.away_chart hO₁ hfO hfU.2.1
  have hR₀O : R₀ ∈ spec (localizationAway O₁ f) := by rw [hOspec]; exact ⟨hR₀O₁, hfU⟩
  let J₀ : IdealSheaf k A.K := fun R => spanIn R T
  have hJ₀ : IsCoherentIdeal (spec (localizationAway O₁ f)) J₀ :=
    hI.loc fun R hR => ⟨localizationAway O₁ f, T, hOc, hR, ⟨hTO, fun _ _ => rfl⟩, j, hj, hj0⟩
  obtain ⟨hJc, hJc_eq, -, -⟩ := hCG hWv (hV.spec_var hOc) hJ₀
  have hpowI : IsCoherentIdeal (normalizedBlowup A.space s) (powIdeal A.boundaryIdeal n) := (hI.ops hWπ.1 hWπ.1).2.2.1 n
  let J₁ : IdealSheaf k A.K := addIdeal (extendFromOpen (spec (localizationAway O₁ f)) J₀) (powIdeal A.boundaryIdeal n)
  have hJ₁ : IsCoherentIdeal (normalizedBlowup A.space s) J₁ := (hI.ops hJc hpowI).2.1
  have hpowcos : IsCosupportedIn (normalizedBlowup A.space s) (powIdeal A.boundaryIdeal n) A.boundaryIdeal :=
    (hI.ops_cos hWo hWπ.1 hWπ.1 hWπ.2.2).2.2.2.1 n
  have hJ₁cos : IsCosupportedIn (normalizedBlowup A.space s) J₁ A.boundaryIdeal := (hI.ops_cos hWo hpowI hJc hpowcos).2.2.1
  have hJ₁R₀ : J₁ R₀ ⊆ spanIn R₀ T := by
    show spanIn R₀ (extendFromOpen (spec (localizationAway O₁ f)) J₀ R₀ ∪ powIdeal A.boundaryIdeal n R₀) ⊆ spanIn R₀ T
    rw [hJc_eq R₀ hR₀O]
    have h2 : powIdeal A.boundaryIdeal n R₀ ⊆ spanIn R₀ T := by
      show (((Submodule.span R₀ (A.boundaryIdeal R₀)) ^ n : Submodule R₀ A.K) : Set A.K) ⊆ spanIn R₀ T
      rw [hπ]
      unfold spanIn
      rw [Submodule.span_eq, span_singleton_pow]
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hn)
    exact Submodule.span_le.2 (Set.union_subset (fun x hx => hx) h2)
  have hTJ₁ : T ⊆ J₁ R₀ := by
    intro t ht
    show t ∈ spanIn R₀ (extendFromOpen (spec (localizationAway O₁ f)) J₀ R₀ ∪ powIdeal A.boundaryIdeal n R₀)
    rw [hJc_eq R₀ hR₀O]
    exact Submodule.subset_span (Or.inl (Submodule.subset_span ht))
  obtain ⟨Jst, hJst, hJJ, hlast⟩ := hSt.stab c' hWv hWinv hJ₁
  have hJstR₀ : Jst R₀ = spanIn R₀ T := by
    apply Set.Subset.antisymm
    · exact hlast R₀ hR₀ R₀ T hR₀loc (dominates_refl R₀)
        (fun q hq => hkeep q ((isMember_iff_of_sameFamiliesAt hc'tor hsame hR₀).1 hq)) hJ₁R₀
    · obtain ⟨-, hsp, -⟩ := hI.at_pt hWo hJst.1 hR₀
      rw [← hsp]
      exact Submodule.span_mono ((hTJ₁).trans (hJJ R₀ hR₀).1)
  have hSInv : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IsStrictlyStable A.c (normalizedBlowup A.space s) Jst :=
    ⟨hJst.1, fun R hR q hq => hJst.2 R hR q ((isMember_iff_of_sameFamiliesAt hc'tor hsame hR).2 hq)⟩
  have hcos : IsCosupportedIn (normalizedBlowup A.space s) Jst A.boundaryIdeal := fun R hR =>
    (hJ₁cos R hR).trans (radicalIn_mono (hJJ R hR).1)
  obtain ⟨I, d, hIst, hIeq, -⟩ := hEU A s (normalizedBlowup A.space s) Jst hs hWo ⟨R₀, hR₀⟩ hSInv hcos
  refine ⟨I, hIst, ?_⟩
  rw [hIeq, hN.congr (fun R hR => (hCG hWv hWv hJst.1).2.1 R hR)]
  exact ((hN.at_pt hWv hJst.1 hR₀ hJstR₀).2 ⟨j, hj, hj0, hz⟩).1

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
