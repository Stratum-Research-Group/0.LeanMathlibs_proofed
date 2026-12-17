import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionUnitPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem exists_toricExtensionChart (hB : ChartAxioms k) (hV : VarietyProperties k) (hX : ToricExtensionIsVariety k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {c₀ : ℕ}
    (hc : 0 < c₀) {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤)
    {R : Subalgebra k K} (hR : R ∈ F.X) : ∃ (A : Subalgebra k K) (S : Set K), IsNormalAffineChart A ∧ R ∈ spec A ∧
      spec A ⊆ F.X ∧ S ⊆ A ∧ (∀ R₂ ∈ spec A, F.π R₂ = spanIn R₂ S) ∧ IsNormalAffineChart (toricExtensionChart A S c₀ μ) ∧
      spec (toricExtensionChart A S c₀ μ) = {R' | R' ∈ cube F.X F.π c₀ μ ∧ mapToExtensionField A ≤ R'} := by
  obtain ⟨G', hG'⟩ := toricExtensionGradingExists k K j F.G K' μ htr hadj
  obtain ⟨_, _, hch⟩ := hX K j F c₀ hc K' μ G' htr hadj hG'
  obtain ⟨A, hA, hAi, hRA, hAX, S, hSA, hS0, hSg⟩ := F.πdeg0 R hR
  obtain ⟨hCc, _, hCeq, _⟩ := hch A S hA hAi hAX hSA hS0 hSg
  exact ⟨A, S, hA, hRA, hAX, hSA, hSg, hCc, hCeq⟩

theorem mapToExtensionField_le_of_le_comapBase {A R : Subalgebra k K} {R' : Subalgebra k K'} (hRA : R ∈ spec A) (h : R ≤ comapBase R') :
    mapToExtensionField (K' := K') A ≤ R' := by
  rintro _ ⟨a, ha, rfl⟩
  exact h (le_of_mem_spec hRA ha)

theorem mem_of_isIntegral_of_mem_cube (hB : ChartAxioms k) (hV : VarietyProperties k) (hX : ToricExtensionIsVariety k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    {c₀ : ℕ} (hc : 0 < c₀) {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤)
    {R' : Subalgebra k K'} (hR' : R' ∈ cube F.X F.π c₀ μ) : ∀ x : K', IsIntegral R' x → x ∈ R' := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨_, R, hR, hd, _⟩ := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R' hR'
  obtain ⟨A, S, _, hRA, _, _, _, hCc, hCeq⟩ := exists_toricExtensionChart hB hV hX F hc htr hadj hR
  have hRC : R' ∈ spec (toricExtensionChart A S c₀ μ) := by rw [hCeq]; exact ⟨hR', mapToExtensionField_le_of_le_comapBase hRA hd.1⟩
  exact (hB.pt ⟨_, hCc, hRC⟩).2.1

theorem toricExtensionChart_le_away (hB : ChartAxioms k) [FaithfulSMul k K] {A : Subalgebra k K} {S : Set K} (hSA : S ⊆ A) {c₀ : ℕ}
    {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) (hA : IsNormalAffineChart A) :
    toricExtensionChart A S c₀ μ ≤ away (adjoinElement A μ) μ := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  have hμ0 : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have hL := (hB.away_chart (isNormalAffineChart_adjoinElement hA htr hadj) (mem_adjoinElement_self A μ) hμ0).1
  refine normalization_le hB (Algebra.adjoin_le ?_) hL.2.2
  rintro x (hx | ⟨s, hs, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · rw [div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (mapToExtensionField_le_adjoinElement A μ ⟨_, ?_, rfl⟩)))
      (Algebra.subset_adjoin (Or.inr rfl))
    exact Subalgebra.prod_mem _ fun i _ => hSA (hs i)

theorem comapBase_mem_of_one_mem_pullToExtension (hB : ChartAxioms k) (hV : VarietyProperties k) (hX : ToricExtensionIsVariety k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    {c₀ : ℕ} (hc : 0 < c₀) {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤)
    {R' : Subalgebra k K'} (hR' : R' ∈ cube F.X F.π c₀ μ) (h1 : (1 : K') ∈ pullToExtension F.X F.π R') :
    comapBase R' ∈ F.X ∧ (1 : K) ∈ F.π (comapBase R') ∧ IsUnitIn R' μ := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  have hl : IsLocalSubalgebra R' := (toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R' hR').1
  obtain ⟨R, hR, hd, h1R⟩ := exists_dominates_of_one_mem_pullToExtension hB hV F.var F.idl hl h1
  have hu := isUnitIn_of_one_mem hR' hR hd h1R
  obtain ⟨A, S, hA, hRA, hAX, hSA, _, _, hCeq⟩ := exists_toricExtensionChart hB hV hX F hc htr hadj hR
  have hAR := mapToExtensionField_le_of_le_comapBase (K' := K') hRA hd.1
  have hRC : R' ∈ spec (toricExtensionChart A S c₀ μ) := by rw [hCeq]; exact ⟨hR', hAR⟩
  have hds := comapBase_mem_spec hB htr (isNormalAffineChart_adjoinElement hA htr hadj) hl hu hAR (toricExtensionChart_le_away hB hSA htr hadj hA)
    (hB.spec_iff.1 hRC).2
  have hdX := hAX hds
  have heq : comapBase R' = R := hV.dom_eq F.var hdX hR (isLocalSubalgebra_comapBase hl) ⟨le_rfl, subset_rfl⟩ hd
  exact ⟨hdX, heq ▸ h1R, hu⟩

theorem isCentredAt_of_dominates {R'₁ : Subalgebra k K'} {R₁ : Subalgebra k K} (hd : Dominates (comapBase R'₁) R₁) {w' : LocalSeminorm k K'}
    {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) (hc : w'.IsCentredAt R'₁) : w.IsCentredAt R₁ := by
  refine ⟨?_, fun f hf => ?_⟩
  · intro x hx
    rw [hres.1]
    exact hc.1 (hd.1 hx)
  · have hf' : algebraMap K K' f ∈ R'₁ := hd.1 hf
    obtain ⟨h1, h2⟩ := hc.2 _ hf'
    rw [hres.2 f]
    refine ⟨h1, h2.trans ?_⟩
    constructor
    · intro hn hu
      exact hn (isUnitIn_comapBase_iff.1 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩)
    · intro hn hu
      exact (hd.2 ⟨hf, hn⟩).2 (isUnitIn_comapBase hu)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube
