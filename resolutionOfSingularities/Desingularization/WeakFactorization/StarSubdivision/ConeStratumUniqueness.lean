import Desingularization.WeakFactorization.StarSubdivision.ConeStratumClosure
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem pairing_sum_dualVectorOf {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} {σ T : Finset (Fin m → ℤ)}
    (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) (hT : T ⊆ σ) {v : Fin m → ℤ} (hv : v ∈ σ) :
    pairing (∑ ρ ∈ T, dualVectorOf b ρ) v = if v ∈ T then 1 else 0 := by
  classical
  rw [pairing_sum_left, Finset.sum_congr rfl fun ρ hρ => pairing_dualVectorOf b (hb (hT hρ)) (hb hv)]
  simp

open Desingularization.SemistableReduction.BirationalAlgebra in
private theorem hProps (k : Type*) [Field k] [Desingularization.PerfectBaseField k] :
    SubalgebraSpectrumProperties k ∧ NormalVarietyProperties k ∧ CoherentIdealProperties k ∧
    LogCharts.ExistsLogChartNearPoint k ∧ LogCharts.LogChartPointHasLogCoord k ∧
    LogCharts.MonomialDivisorUnitTimesMonomial k ∧ LogCharts.MonoidMonomialsAreMonomial k ∧
    LogCharts.LogChartFaceGeneralization k ∧ ToricResolution.RadicalOfFaceComplementIsPrime k ∧
    LogCharts.NoFreeParametersOnStratum k ∧ KrullProperty k :=
  ⟨ChartProperties.subalgebraSpectrumProperties k, ChartProperties.normalVarietyProperties k,
    ChartProperties.idealSheafAxioms k, LogCharts.LogChartProperties.existsLogChartNearPoint k,
    Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k,
    LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k,
    LogCharts.LogChartProperties.monoidMonomialsAreMonomial k,
    LogCharts.logChartFaceGeneralization k (ChartProperties.subalgebraSpectrumProperties k),
    LogCharts.radicalOfFaceComplementIsPrime_of_logChartFace k (ChartProperties.subalgebraSpectrumProperties k)
      (LogCharts.LogChartProperties.existsLogChartNearPoint k)
      (LogCharts.logChartFaceGeneralization k (ChartProperties.subalgebraSpectrumProperties k)),
    LogCharts.LogChartProperties.noFreeParametersOnStratum k, ChartProperties.krullProperty k⟩

private theorem mem_components_iff' {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R ζ : Subalgebra k K} :
    ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R ↔
      ζ ∈ V ∧ R ≤ ζ ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ζ :=
  Iff.rfl

private theorem le_of_ne_zero_of_mem_cone {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ}
    {ξ : Fin m → Subalgebra k K} {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)}
    (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀))
    {g : Fin m → ℤ} (hg : g ∈ σ) (i : Fin m) (hi : g i ≠ 0) : R₀ ≤ ξ i := by
  classical
  by_contra hne
  have hmem : (fun j => ((g j : ℤ) : ℚ)) ∈ rationalCone σ := by
    refine ⟨fun v => if v = g then 1 else 0, fun v => by beta_reduce; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single g]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h
      exact absurd hg h
  obtain ⟨c, -, hc⟩ := hσ hmem
  have hci := congrFun hc i
  rw [Finset.sum_apply, Finset.sum_eq_zero] at hci
  · exact hi (by exact_mod_cast hci)
  · intro v hv
    simp only [_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hji : j ≠ i := fun h => hne (h ▸ hj)
    simp [Pi.single_apply, Ne.symm hji]

theorem exists_coneStratum (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
    (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ))
    {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R')
    {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)}
    (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) {τ : Finset (Fin m → ℤ)} (hτσ : τ ⊆ σ)
    (hnu : ∀ ρ ∈ τ, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b ρ) ∈ _root_.Desingularization.LogRegularModels.nonUnits R') :
    ∃ η, IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η ∧ R' ≤ η := by
  classical
  obtain ⟨hB, hVP, hI, hGC, hCG, hMD, hMM, hCF, hFP, -, -⟩ := hProps k
  have hR' := w.mem_toricModel
  have hχ : ∀ v ∈ σ, pairing (∑ ρ ∈ σ \ τ, dualVectorOf b ρ) v = if v ∈ σ \ τ then 1 else 0 :=
    fun v hv => pairing_sum_dualVectorOf hb Finset.sdiff_subset hv
  have hμ : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (∑ ρ ∈ σ \ τ, dualVectorOf b ρ) ∈
      _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
    apply laurent_monomial_mem_pullback_monomials hS w.mem w.isLocal w.dominates hx
    · exact w.laurent_monomial_mem hS hx _ fun v hv => by
        rw [hχ v hv]
        split_ifs <;> norm_num
    · apply w.laurent_monomial_mem hS hx
      intro v hv
      rw [pairing_sub_left, hχ v hv]
      have hv0 : v ≠ 0 := by
        obtain ⟨j, rfl⟩ := hb hv
        exact b.ne_zero j
      have := one_le_pairing_supportIndicator w.cone_subset hv hv0
      split_ifs <;> omega
  obtain ⟨η, hηV, hRη, hηS, -, hηiff⟩ :=
    exists_stratumPoint_le_iff_ord_eq_zero k hB hVP hI hGC hCG hMD hMM hCF hFP K X D _ hV.goodSet R' hR' _ hμ
  have key : ∀ ζ ∈ components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
      (_root_.Desingularization.LogRegularModels.pullback X D) R', ∀ g ∈ σ,
      (∀ χ, ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ) = pairing χ g) →
      (η ≤ ζ ↔ g ∈ τ) := by
    intro ζ hζ g hg hg'
    rw [hηiff ζ hζ, hg', hχ g hg]
    simp [Finset.mem_sdiff, hg]
  have hov : ∀ ζ, R' ≤ ζ → ∀ g ∈ σ,
      (∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀,
        ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, g i * ord D (ξ i) a) →
      HasOrderVector X D ξ ζ g :=
    fun ζ hζ g hg hf =>
      ⟨R₀, w.mem, le_trans w.dominates.1 hζ, fun i hi => le_of_ne_zero_of_mem_cone w.cone_subset hg i hi, hf⟩
  refine ⟨η, ⟨hηV, hηS, ?_, ?_⟩, hRη⟩
  · intro ζ hζ
    have hζ' := mem_components_of_le hRη hζ
    obtain ⟨g, hg, hf, hg'⟩ := exists_ray hD hS hF hr hp hV w hx hζ'
    have hηζ : η ≤ ζ := (mem_components_iff'.1 hζ).2.1
    exact ⟨g, (key ζ hζ' g hg hg').1 hηζ, hov ζ (le_trans hRη hηζ) g hg hf⟩
  · intro ρ hρ
    have hρσ := hτσ hρ
    have hmono := coordinate_mem_pullback_monomials hS w hx hb hρσ
    have hnu' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b ρ)) :=
      (hnu ρ hρ).2
    obtain ⟨ζ, hζ, hpos⟩ := exists_component_order_pos hV hR' hmono hnu'
    obtain ⟨g, hg, hf, hg'⟩ := exists_ray hD hS hF hr hp hV w hx hζ
    rw [hg', pairing_dualVectorOf b (hb hρσ) (hb hg)] at hpos
    have hgρ : g = ρ := by
      by_contra h
      simp [h] at hpos
    subst hgρ
    have hηζ := (key ζ hζ g hg hg').2 hρ
    obtain ⟨hζV, hRζ, hbd⟩ := mem_components_iff'.1 hζ
    exact ⟨ζ, mem_components_iff'.2 ⟨hζV, hηζ, hbd⟩, hov ζ hRζ g hg hf⟩

theorem coneStratum_unique (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
    (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ))
    {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R')
    {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) {τ : Finset (Fin m → ℤ)} {η η' : Subalgebra k K}
    (hη : IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η) (hη' : IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η') (hle : R' ≤ η)
    (hle' : R' ≤ η') : η = η' := by
  obtain ⟨hB, hVP, hI, hGC, hCG, hMD, hMM, -, hFP, hNF, hKr⟩ := hProps k
  have hR' := w.mem_toricModel
  have h1 := (le_coneStratum hX hD hS hF hr hp hV w hx hη hle).2
  have h2 := (le_coneStratum hX hD hS hF hr hp hV w hx hη' hle').2
  refine stratumPoint_eq_of_components_eq k hB hVP hI hGC hCG hMD hMM hNF hKr hFP K X D _ hV.goodSet R' hR'
    η hη.1 η' hη'.1 hle hle' hη.2.1 hη'.2.1 ?_
  ext ζ
  constructor
  · intro hζ
    have hζ' := mem_components_of_le hle hζ
    obtain ⟨g, hg, hf, -⟩ := exists_ray hD hS hF hr hp hV w hx hζ'
    obtain ⟨hζV, hηζ, hbd⟩ := mem_components_iff'.1 hζ
    exact mem_components_iff'.2 ⟨hζV, (h2 ζ hζ' g hg hf).2 ((h1 ζ hζ' g hg hf).1 hηζ), hbd⟩
  · intro hζ
    have hζ' := mem_components_of_le hle' hζ
    obtain ⟨g, hg, hf, -⟩ := exists_ray hD hS hF hr hp hV w hx hζ'
    obtain ⟨hζV, hηζ, hbd⟩ := mem_components_iff'.1 hζ
    exact mem_components_iff'.2 ⟨hζV, (h1 ζ hζ' g hg hf).2 ((h2 ζ hζ' g hg hf).1 hηζ), hbd⟩

end
end Desingularization.WeakFactorization.StarSubdivision
