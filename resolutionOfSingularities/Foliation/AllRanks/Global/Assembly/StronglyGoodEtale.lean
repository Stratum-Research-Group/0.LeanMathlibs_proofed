import Foliation.AllRanks.Global.Assembly.StronglyGoodEtaleChartStep
import Foliation.AllRanks.Global.Assembly.IntegralClosureSmoothOffDivisorProof

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem stronglyGoodOffBoundaryOnKummerChart_holds : StronglyGoodOffBoundaryOnKummerChart.{u} := by
  intro k E _ _ _ _ _ _ K hK F sX s1 AX π A1 hTop hDom hIso A f L hTC hf p hp hfp
  haveI := perfectBaseField_of_charZero' k
  haveI : p.IsPrime := hp.isPrime
  obtain ⟨hchA, hspec, hfA, _hf0, hpull, hKL, -, -, -, -, hCfg, hEt, -⟩ := hTC
  have hTC' : Statement.mapToExtension K A ≤ integralClosureInField K A L := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
    exact coe_mem_integralClosureInField K A L hKL ⟨a, ha⟩
  let φA : A →+* integralClosureInField K A L := integralClosureInclusion K A L hKL
  haveI hPA : (p.comap φA).IsPrime := Ideal.comap_isPrime φA p
  have hRA : Desingularization.LogRegularModels.localizationAt A (p.comap φA) ∈ spec A := ⟨_, hPA, rfl⟩
  have hfPA : (⟨f, hfA⟩ : A) ∉ p.comap φA := fun h => hfp h
  have hRAloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hPA
  have hfU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) f := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hPA ⟨f, hfA⟩).2 hfPA
  obtain ⟨R₁, hR₁X, hR₁dom⟩ := hDom _ (hspec hRA)
  rw [ringDominates_iff_dominates] at hR₁dom
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hTop.2.1 hTop.2.2.1
  have hXo : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := isOpenIn_spaceOfAffineCharts_of_smooth hTop.2.1 hTop.2.2.1
  have hπ : IsCoherentIdeal (spaceOfAffineCharts AX) π := hTop.2.2.2.2.1
  have h1s : (1 : K) ∈ spanIn (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) {(f : K)} := one_mem_spanIn_of_isUnitIn hfU
  rw [← hpull _ hRA, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at hXv hR₁X hRAloc hR₁dom] at h1s
  have h1 : (1 : K) ∈ π R₁ := by
    by_contra h1'
    obtain ⟨hsub, hspan, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).at_pt hXo hπ hR₁X
    have hnon : π R₁ ⊆ nonUnits (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) := by
      intro x hx
      refine hR₁dom.2 ⟨hsub hx, fun hxu => h1' ?_⟩
      rw [← hspan]
      show (1 : K) ∈ (Submodule.span R₁ (π R₁) : Set K)
      rw [SetLike.mem_coe]
      have e : (1 : K) = (⟨x⁻¹, hxu.2.2⟩ : R₁) • x := by
        rw [Subalgebra.smul_def]
        exact (inv_mul_cancel₀ hxu.2.1).symm
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have hsp : spanIn (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) (π R₁) ⊆ nonUnits (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) := by
      intro y hy
      rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hRAloc]
      exact (Submodule.span_mono hnon) hy
    exact (hsp h1s).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _)
  have hEq : Desingularization.LogRegularModels.localizationAt A (p.comap φA) = R₁ :=
    hIso.2 _ R₁ (hspec hRA) hR₁X h1 (ringDominates_iff_dominates.2 hR₁dom)
  have hGG : IsFreeStronglyGoodAtSubring F (Desingularization.LogRegularModels.localizationAt A (p.comap φA)) := by
    rw [hEq]; exact hTop.2.2.2.2.2 R₁ hR₁X h1
  haveI hP' : (p.comap (Subalgebra.inclusion hTC').toRingHom).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hgP, hle, hgEt⟩ := hEt _ hP' (fun x hx hmem => hfp (by
    have e : (Subalgebra.inclusion hTC').toRingHom x = ⟨_, hf⟩ := Subtype.ext hx
    rw [← e]; exact hmem))
  exact isStronglyGood_integralClosure_chart K hK F A hchA L hKL hCfg p hle g hgP hgEt hGG

end Foliation.AllRanks.Global.Assembly
