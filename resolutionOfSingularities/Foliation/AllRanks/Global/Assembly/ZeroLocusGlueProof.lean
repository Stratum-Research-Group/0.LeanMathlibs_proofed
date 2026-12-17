import Foliation.AllRanks.Global.Assembly.ChartGlueStatements
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem mem_integralClosureInField_of_mem {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}
    {A : Subalgebra k K} {L : IntermediateField k E} (hKL : K ≤ L) {a : K} (ha : a ∈ A) :
    ((a : K) : E) ∈ integralClosureInField K A L := by
  rw [integralClosureInField, Algebra.mem_inf]
  refine ⟨?_, hKL a.2⟩
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  have : ((a : K) : E) = algebraMap (Statement.mapToExtension K A) E ⟨((a : K) : E), Subalgebra.mem_map.2 ⟨a, ha, rfl⟩⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem isOpenIn_spaceOfAffineCharts_of_smooth {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {s : ℕ}
    {AX : Fin s → Subalgebra k K} (hX : IsCompleteModel k AX) (hs : IsSmoothModel k AX) :
    IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨j, hj⟩ := (mem_spaceOfAffineCharts_iff AX R).1 hR
  exact ⟨AX j, isChart_of_isSmoothModel hX.1 hs j, hj, fun R' hR' => (mem_spaceOfAffineCharts_iff AX R').2 ⟨j, hR'⟩⟩

theorem one_mem_spanIn_of_isUnitIn {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {f : K}
    (hu : IsUnitIn R f) : (1 : K) ∈ spanIn R {f} := by
  show (1 : K) ∈ (Submodule.span R {f} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨f⁻¹, hu.2.2⟩, ?_⟩
  rw [Subalgebra.smul_def]
  exact inv_mul_cancel₀ hu.2.1

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem dominatesVanishingLocusIffEquationMemPrime : DominatesVanishingLocusIffEquationMemPrime.{u} := by
  intro k E _ _ _ _ _ _ K _hK F sX s1 AX π A1 hTop _hX1 hDom A f L hTC Bq hAB _hBL _hst _hfr q hq
  haveI := perfectBaseField_of_charZero' k
  obtain ⟨_hch, hspec, hfA, _hf0, hpull, hKL, -, -, -⟩ := hTC
  have hQp : (q.comap (intersectionInclusion K Bq)).IsPrime := Ideal.comap_isPrime _ _
  rw [localizationSet_eq_localizationAt hQp]
  have hO'loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt (interSubfield K Bq) (q.comap (intersectionInclusion K Bq))) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hQp
  have hAB' : A ≤ interSubfield K Bq := fun a ha => hAB (mem_integralClosureInField_of_mem hKL ha)
  have hAO : A ≤ Desingularization.LogRegularModels.localizationAt (interSubfield K Bq) (q.comap (intersectionInclusion K Bq)) := hAB'.trans (le_localizationAt _ _)
  obtain ⟨RA, ⟨hRA, hORA⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hO'loc hAO
  have hfB : (f : K) ∈ interSubfield K Bq := hAB' hfA
  have hfRA : (f : K) ∈ RA := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA hfA
  have hRAloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra RA := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hRA).1
  have hUf : IsUnitIn (Desingularization.LogRegularModels.localizationAt (interSubfield K Bq) (q.comap (intersectionInclusion K Bq))) f ↔ IsUnitIn RA f := by
    constructor
    · intro hu
      by_contra hn
      exact (hORA.2 ⟨hfRA, hn⟩).2 hu
    · intro hu
      exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hORA.1 hu
  have hfq : (∃ a ∈ q, (a : E) = ((f : K) : E)) ↔ ¬ IsUnitIn RA f := by
    refine Iff.trans ?_ ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hQp ⟨f, hfB⟩).trans (not_congr hUf))
    constructor
    · rintro ⟨a, ha, hae⟩
      show intersectionInclusion K Bq ⟨f, hfB⟩ ∈ q
      have : intersectionInclusion K Bq ⟨f, hfB⟩ = a := Subtype.ext hae.symm
      rw [this]
      exact ha
    · intro h
      exact ⟨_, h, rfl⟩
  rw [hfq]
  have hRAW : RA ∈ spaceOfAffineCharts A1 := hspec hRA
  obtain ⟨R₁, hR₁X, hR₁dom⟩ := hDom RA hRAW
  rw [ringDominates_iff_dominates] at hR₁dom
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hTop.2.1 hTop.2.2.1
  have hXo : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := isOpenIn_spaceOfAffineCharts_of_smooth hTop.2.1 hTop.2.2.1
  have hπ : IsCoherentIdeal (spaceOfAffineCharts AX) π := hTop.2.2.2.2.1
  have hpullRA : pullback (spaceOfAffineCharts AX) π RA = spanIn RA {(f : K)} := hpull RA hRA
  constructor
  · rintro ⟨R₀, hR₀X, h1, hR₀dom⟩ hu
    rw [ringDominates_iff_dominates] at hR₀dom
    obtain ⟨V, hV, hVO⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hO'loc
    have hR01 : R₀ = R₁ := hXv.2 R₀ hR₀X R₁ hR₁X V hV (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hVO hR₀dom)
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hVO (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hORA hR₁dom))
    subst hR01
    have hpullat : pullback (spaceOfAffineCharts AX) π RA = spanIn RA (π R₀) :=
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at hXv hR₀X hRAloc hR₁dom
    have h1s : (1 : K) ∈ spanIn RA {(f : K)} := one_mem_spanIn_of_isUnitIn hu
    rw [← hpullRA, hpullat] at h1s
    obtain ⟨hsub, hspan, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).at_pt hXo hπ hR₀X
    have hnon : π R₀ ⊆ nonUnits RA := by
      intro x hx
      refine hR₁dom.2 ⟨hsub hx, fun hxu => h1 ?_⟩
      rw [← hspan]
      show (1 : K) ∈ (Submodule.span R₀ (π R₀) : Set K)
      rw [SetLike.mem_coe]
      have e : (1 : K) = (⟨x⁻¹, hxu.2.2⟩ : R₀) • x := by
        rw [Subalgebra.smul_def]
        exact (inv_mul_cancel₀ hxu.2.1).symm
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have hsp : spanIn RA (π R₀) ⊆ nonUnits RA := by
      intro y hy
      rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hRAloc]
      exact (Submodule.span_mono hnon) hy
    exact (hsp h1s).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one RA)
  · intro hnu
    refine ⟨R₁, hR₁X, ?_, ringDominates_iff_dominates.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hORA hR₁dom)⟩
    intro h1
    have h1p : (1 : K) ∈ pullback (spaceOfAffineCharts AX) π RA := Submodule.subset_span ⟨R₁, hR₁X, hR₁dom, h1⟩
    rw [hpullRA] at h1p
    have hfN : (f : K) ∈ nonUnits RA := ⟨hfRA, hnu⟩
    have h1N : (1 : K) ∈ nonUnits RA := by
      rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hRAloc]
      exact (Submodule.span_mono (Set.singleton_subset_iff.2 hfN)) h1p
    exact h1N.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one RA)

end Foliation.AllRanks.Global.Assembly
