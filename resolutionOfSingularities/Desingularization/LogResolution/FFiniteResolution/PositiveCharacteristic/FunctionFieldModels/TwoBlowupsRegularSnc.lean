import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TwoBlowupsToRegular
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SimpleNormalCrossingsResolution
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem existsTwoBlowupsRegularSnc_of_toricResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hNV : NormalizedBlowupIsVariety k) (hTR : ToricResolution k)
    (hSR : IsRegularLocalRingOfSnc k) : ExistsTwoBlowupsRegularSnc k := by
  intro K _ _ F _ hE
  have hQπ : F.IsAdmissibleIdeal F.X F.π := ⟨F.idl, F.πinv, fun R hR f hf => by
    rw [pullback_eq_of_mem F.var F.idl hR] at hf
    exact ⟨idealSheaf_subset_of_mem F.var F.idl hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩⟩
  have hst : (trivialChain F).IsStableIdeal F.X F.π := ⟨hQπ, fun m hm => by simp [trivialChain] at hm⟩
  obtain ⟨I, hIst, hsee, -⟩ := hE F.π F.π F.π F.π (1 / 3) (1 / 2) hst hst hst hst
    (by norm_num) (by norm_num)
    (fun w hw hle => by
      exfalso
      rw [hw.2] at hle
      linarith [Real.exp_pos (-1)])
  have hQI := hIst.1
  obtain ⟨hWvar, hWinv, -, hWunit, -⟩ := hNV K 0 F F.X I F.var F.inv hQI.1 hQI.2.1
  have hover : ∀ R ∈ normalizedBlowup F.X I, ∃ R₀ ∈ F.X, Dominates R R₀ :=
    fun R ⟨R₀, hR₀, _, _, _, _, _, _, hd⟩ => ⟨R₀, hR₀, hd⟩
  have hunitI : ∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R := by
    intro R hR h1
    have h2 : (1 : K) ∈ pullback F.X F.π R := by rw [pullback_eq_of_mem F.var F.idl hR]; exact h1
    have := one_mem_spanIn_of_one_mem_radicalIn (hQI.2.2 R hR h2)
    rwa [spanIn_idealSheaf_eq F.var hQI.1 hR] at this
  have hgood : ∀ R ∈ normalizedBlowup F.X I, IsLogRegular (pullback F.X F.π) R := by
    intro R hR
    by_cases hZ : (1 : K) ∈ pullback F.X F.π R
    · obtain ⟨R₀, hR₀, hd⟩ := hover R hR
      have hloc := isLocalSubalgebra_of_mem hWvar hR
      have h1 := one_mem_of_one_mem_pullback F.var F.idl hloc hR₀ hd hZ
      have hR₀W : R₀ ∈ normalizedBlowup F.X I := hWunit R₀ hR₀ (hunitI R₀ hR₀ h1)
      have e : R = R₀ := eq_of_dominates_of_dominates hWvar hloc hR hR₀W (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.dominates_refl R) hd
      subst e
      have hg := F.reg R hR₀ h1
      unfold IsLogRegular at hg ⊢
      rwa [pullback_eq_of_mem F.var F.idl hR₀]
    · obtain ⟨w, hwL, hwR, hc⟩ := exists_mem_normalizedTube_support_eq_top_hasCenter F hWvar hover hR hZ
      obtain ⟨R', hR', hc', C, -⟩ := hsee w hwL
      rw [eq_of_hasCenter_of_support_eq_top hWvar hwR hR hR' hc hc']
      exact ⟨C⟩
  obtain ⟨V', ⟨m, hmI, hmono, rfl⟩, hsnc, -⟩ := hTR K 0 F (normalizedBlowup F.X I) (normalizedBlowup F.X I) ⟨I, hQI, rfl⟩
    ⟨subset_rfl, fun R hR => exists_isAffineChart_mem_spec hWvar hR⟩ hgood
  have hV'var := (hNV K 0 F (normalizedBlowup F.X I) m hWvar hWinv hmI (isHomogeneousIdeal_of_rank_zero F.G hmI)).1
  refine ⟨I, m, hQI.1, hmI, hWvar, hV'var, hunitI, ?_,
    fun R hR => hSR K _ (pullback F.X F.π) hV'var R hR (hsnc R hR), hsnc⟩
  intro R hR h1
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := exists_finite_spanIn_eq hWvar hmI hR
  have hfm : f ∈ m R := by rw [hS]; exact Submodule.subset_span hfS
  have hne : (m R ∩ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.monomials (pullback F.X F.π) R).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have := hfm
    rw [hmono R hR, hE] at this
    change f ∈ Submodule.span R (∅ : Set K) at this
    rw [Submodule.span_empty, Submodule.mem_bot] at this
    exact hf0 this
  obtain ⟨g, hgm, hgM⟩ := hne
  have h2 : (1 : K) ∈ spanIn R {g} := one_mem_spanIn_of_one_mem_radicalIn (hgM.2.2 h1)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
  rw [← ha, hmono R hR]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨hgm, hgM⟩)
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u
theorem existsTwoBlowupsRegularSnc_of_valuationCentred (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hNV : GlobalPresentations.NormalizedBlowupIsVariety k) (hTR : GlobalPresentations.ToricResolution k)
    (_hC : ExistsValuationCentredOfDominatesFrame k) (hSR : IsRegularLocalRingOfSnc k) : ExistsTwoBlowupsRegularSnc k :=
  ValuationCenters.existsTwoBlowupsRegularSnc_of_toricResolution k hNV hTR hSR
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
