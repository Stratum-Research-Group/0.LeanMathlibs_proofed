import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.LocalModelRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ModelAtPoint
universe u

theorem existsLocalModel {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hM : ModelProperties vk)
    (hN : NormalizedBlowupProperties vk) (hI : IdealSheafProperties vk) (hCG : ExtendByClosureProperties vk) (hCh : ChainProperties vk) (hSt : StabilityProperties vk) (hCL : ChainLiftsToBlowup vk)
    (hEU : StrictlyStableIdealExtends vk) : CoordinateShiftsOnBalls.PreservedIdealFromStableIdeal vk := by
  intro A s R₀ z l T j p hs hR₀ hl hTf hTR hπ hpn hK hj hj0 hz _hzR
  obtain ⟨n, hn⟩ := hpn
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hmodW : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := hM.isModel_normalizedBlowup (hM.self A.F).1 hs.1
  obtain ⟨hWv, hWinv, -, hWπ, -, -⟩ := hM.var hmodW
  have hWo : IsOpenSubspace (normalizedBlowup A.variety s) (normalizedBlowup A.variety s) := isOpenSubspace_self hV hWv
  obtain ⟨-, c', hc'tor, hsame⟩ := hCL A.c (hM.self A.F).1 (isOpenSubspace_self hV hXv) A.F.inv s (normalizedBlowup A.variety s) hs hWo
  have hR₀loc : CommutativeAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_variety hB hV hWv hR₀
  obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := id hR₀
  have hkeep : ∀ q, IsMember A.c R₀ q → MapsCoeffsInto q.τ (span R₀ T) := by
    obtain ⟨l', rfl, hl'⟩ := hl
    rintro q (rfl | ⟨m, hm, hq⟩)
    · exact hK _ (by simp)
    · obtain ⟨q', hq'l, hq'm⟩ := forall₂_exists_of_mem_left hl' m hm
      rw [hCh.at_dom m hXv hRX hR₀loc hdom] at hq hq'm
      exact (hCh.keeps_rep m hXv hRX hdom.1 hq'm hq).1 (hK q' (List.mem_cons_of_mem _ hq'l))
  obtain ⟨O₁, hO₁, hR₀O₁, -⟩ := hV.pt hWv hR₀
  obtain ⟨f, hfO, hfU, hTO⟩ := hB.spread hR₀O₁ hTf hTR
  obtain ⟨hOc, hOspec⟩ := hB.away_chart hO₁ hfO hfU.2.1
  have hR₀O : R₀ ∈ spec (away O₁ f) := by rw [hOspec]; exact ⟨hR₀O₁, hfU⟩
  let J₀ : IdealSheaf vk A.K := fun R => span R T
  have hJ₀ : IsCoherentIdealSheaf (spec (away O₁ f)) J₀ :=
    hI.loc fun R hR => ⟨away O₁ f, T, hOc, hR, hTf, ⟨hTO, fun _ _ => rfl⟩, j, hj, hj0⟩
  obtain ⟨hJc, hJc_eq, -, -⟩ := hCG hWv (hV.spec_var hOc) hJ₀
  have hpowI : IsCoherentIdealSheaf (normalizedBlowup A.variety s) (idealPow A.boundaryIdeal n) := (hI.ops hWπ.1 hWπ.1).2.2.1 n
  let J₁ : IdealSheaf vk A.K := idealAdd (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (spec (away O₁ f)) J₀) (idealPow A.boundaryIdeal n)
  have hJ₁ : IsCoherentIdealSheaf (normalizedBlowup A.variety s) J₁ := (hI.ops hJc hpowI).2.1
  have hpowcos : IsCosupportedIn (normalizedBlowup A.variety s) (idealPow A.boundaryIdeal n) A.boundaryIdeal :=
    (hI.ops_cos hWo hWπ.1 hWπ.1 hWπ.2.2).2.2.2.1 n
  have hJ₁cos : IsCosupportedIn (normalizedBlowup A.variety s) J₁ A.boundaryIdeal := (hI.ops_cos hWo hpowI hJc hpowcos).2.2.1
  have hJ₁R₀ : J₁ R₀ ⊆ span R₀ T := by
    show span R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (spec (away O₁ f)) J₀ R₀ ∪ idealPow A.boundaryIdeal n R₀) ⊆ span R₀ T
    rw [hJc_eq R₀ hR₀O]
    have h2 : idealPow A.boundaryIdeal n R₀ ⊆ span R₀ T := by
      show (((Submodule.span R₀ (A.boundaryIdeal R₀)) ^ n : Submodule R₀ A.K) : Set A.K) ⊆ span R₀ T
      rw [hπ]
      unfold span
      rw [Submodule.span_eq, span_singleton_pow]
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hn)
    exact Submodule.span_le.2 (Set.union_subset (fun x hx => hx) h2)
  have hTJ₁ : T ⊆ J₁ R₀ := by
    intro t ht
    show t ∈ span R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (spec (away O₁ f)) J₀ R₀ ∪ idealPow A.boundaryIdeal n R₀)
    rw [hJc_eq R₀ hR₀O]
    exact Submodule.subset_span (Or.inl (Submodule.subset_span ht))
  obtain ⟨Jst, hJst, hJJ, hlast⟩ := hSt.stab c' hWv hWinv hJ₁
  have hJstR₀ : Jst R₀ = span R₀ T := by
    apply Set.Subset.antisymm
    · exact hlast R₀ hR₀ R₀ T hR₀loc (dominates_refl R₀)
        (fun q hq => hkeep q ((mem_iff_of_same_torus hc'tor hsame hR₀).1 hq)) hJ₁R₀
    · obtain ⟨-, hsp, -⟩ := hI.at_pt hWo hJst.1 hR₀
      rw [← hsp]
      exact Submodule.span_mono ((hTJ₁).trans (hJJ R₀ hR₀).1)
  have hSInv : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsStrictlyStable A.c (normalizedBlowup A.variety s) Jst :=
    ⟨hJst.1, fun R hR q hq => hJst.2 R hR q ((mem_iff_of_same_torus hc'tor hsame hR).2 hq)⟩
  have hcos : IsCosupportedIn (normalizedBlowup A.variety s) Jst A.boundaryIdeal := fun R hR =>
    (hJ₁cos R hR).trans (radical_mono (hJJ R hR).1)
  obtain ⟨I, d, hIst, hIeq, -⟩ := hEU A s (normalizedBlowup A.variety s) Jst hs hWo ⟨R₀, hR₀⟩ hSInv hcos
  refine ⟨I, hIst, ?_⟩
  rw [hIeq, hN.congr (fun R hR => (hCG hWv hWv hJst.1).2.1 R hR)]
  exact ((hN.at_pt hWv hJst.1 hR₀ hJstR₀).2 ⟨j, hj, hj0, hz⟩).1

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
