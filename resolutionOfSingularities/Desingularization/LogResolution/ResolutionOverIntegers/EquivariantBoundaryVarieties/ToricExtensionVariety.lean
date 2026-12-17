import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem normalization_le {C R : Subalgebra k K'} (hCR : C ≤ R) (hR : ∀ x : K', IsIntegral R x → x ∈ R) :
    normalization C ≤ R := by
  apply Algebra.adjoin_le
  rintro x ⟨p, hm, hp⟩
  apply hR
  refine ⟨p.map (Subalgebra.inclusion hCR).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem div_mem_adjoin_div_generatorsMuAndPow {A : Subalgebra k K} {T : Set K} {c₀ : ℕ} {μ : K'} {y : K} (hy : y ∈ spanIn A (T ^ c₀)) :
    algebraMap K K' y / μ ∈
      Algebra.adjoin k (((adjoinElement A μ : Subalgebra k K') : Set K') ∪ (fun f => f / μ) '' generatorsMuAndPow T c₀ μ) := by
  have hy' : y ∈ Submodule.span A (T ^ c₀) := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨algebraMap K K' x, Or.inr ⟨x, hx, rfl⟩, rfl⟩)
  | zero => rw [map_zero, zero_div]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [map_add, add_div]; exact Subalgebra.add_mem _ ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField r.2)))) ha

theorem toricExtensionChart_eq_normalizedBlowupChart {A : Subalgebra k K} {S T : Set K} (hTS : T ⊆ S) (hST : S ⊆ spanIn A T) (c₀ : ℕ) {μ : K'}
    (hμ : μ ≠ 0) : toricExtensionChart A S c₀ μ = normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow T c₀ μ) μ := by
  unfold toricExtensionChart normalizedBlowupChart
  congr 1
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (hx | ⟨s, hs, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact div_mem_adjoin_div_generatorsMuAndPow (pow_subset_spanIn_pow hST c₀ (mem_pow_iff_exists_prod.2 ⟨s, hs, rfl⟩))
  · apply Algebra.adjoin_le
    rintro _ (hx | ⟨g, hg, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rcases hg with hg | ⟨t, ht, rfl⟩
      · rw [Set.mem_singleton_iff.1 hg]; show μ / μ ∈ _; rw [div_self hμ]; exact Subalgebra.one_mem _
      · obtain ⟨s, hs, rfl⟩ := mem_pow_iff_exists_prod.1 ht
        exact Algebra.subset_adjoin (Or.inr ⟨s, fun i => hTS (hs i), rfl⟩)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K'] {j : ℕ}

theorem isNormalAffineChart_toricExtensionChart (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ)
    {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {G' : TorusGrading k K' (j + 1)}
    (hG' : G'.pc = extendedGradingPiece F.G μ) {A : Subalgebra k K} {S : Set K} (hp : IsInvariantGeneratingChart F A S) :
    IsNormalAffineChart (toricExtensionChart A S c₀ μ) ∧ G'.IsHomogeneous (toricExtensionChart A S c₀ μ) ∧
    spec (toricExtensionChart A S c₀ μ) = {R' | R' ∈ cube F.X F.π c₀ μ ∧ mapToExtensionField A ≤ R'} ∧
    ∀ R' ∈ spec (toricExtensionChart A S c₀ μ), pullToExtension F.X F.π R' = spanIn R' (algebraMap K K' '' S) := by
  have hμ0 := ne_zero_of_transcendental (K := K) htr
  obtain ⟨T, hTS, hTf, hpT, hTe⟩ := exists_finite_isInvariantGeneratingChart_subset hB hp
  have hST : S ⊆ spanIn A T := by rw [hTe]; exact Submodule.subset_span
  rw [toricExtensionChart_eq_normalizedBlowupChart hTS hST c₀ hμ0]
  have hμg : μ ∈ generatorsMuAndPow T c₀ μ := Or.inl rfl
  obtain ⟨hc, hi⟩ := isNormalAffineChart_and_isHomogeneous_normalizedBlowupChart hG hN hG' hpT hTf c₀ htr hadj hμg
  have hle : adjoinElement A μ ≤ normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow T c₀ μ) μ := le_normalizedBlowupChart _ _ _
  have hW := isNormalVariety_productAffineLine hB hV F.var htr hadj
  have hgen := isGeneratedOn_cubeIdeal hB hV hpT c₀ μ (mapToExtensionField_le_adjoinElement A μ) (mem_adjoinElement_self A μ)
  have hch := fun R' => hN.charts (R' := R') hW (fun R₁ h₁ => ⟨A, hpT.1, hpT.2.2.1, h₁⟩) hgen.1
  obtain ⟨hNv, -, -⟩ := isNormalVariety_cube_and_isOpenSubspace hB hG hV hI hN F c₀ htr hadj hG'
  have hsubN : spec (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow T c₀ μ) μ) ⊆ normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ) :=
    fun R' hR' => ((hch R').2 ⟨μ, hμg, hμ0, hR'⟩).1
  have hloc : ∀ R' ∈ spec (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow T c₀ μ) μ), IsLocalSubalgebra R' ∧ A ≤ comapBase R' := fun R' hR' =>
    ⟨(hB.spec_iff.1 hR').1, fun a ha => (hle.trans (le_of_mem_spec hR')) (mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField ha))⟩
  refine ⟨hc, hi, ?_, fun R' hR' => pullToExtension_eq_spanIn_image hB hV F.var hp.2.2.1 hp.2.2.2.2.2 (hloc R' hR').1 (hloc R' hR').2⟩
  ext R'
  constructor
  · intro hR'
    have hCR : adjoinElement A μ ≤ R' := hle.trans (le_of_mem_spec hR')
    refine ⟨⟨hsubN hR', ?_⟩, (mapToExtensionField_le_adjoinElement A μ).trans hCR⟩
    rw [(cubeIdeal_eq_spanIn_and_pullToExtension_eq hB hV hpT c₀ μ (hloc R' hR').1 (hloc R' hR').2).2]
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    have hq : algebraMap K K' t / μ ∈ R' := by
      apply le_of_mem_spec hR'
      unfold normalizedBlowupChart
      exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨algebraMap K K' t, Or.inr ⟨t, ht, rfl⟩, rfl⟩))
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hq⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show algebraMap K K' t / μ * μ = algebraMap K K' t
    exact div_mul_cancel₀ _ hμ0
  · rintro ⟨⟨hN', hpu⟩, hup⟩
    have hμR : μ ∈ R' := generator_mem_of_mem_cube ⟨hN', hpu⟩
    have hCR : adjoinElement A μ ≤ R' := Algebra.adjoin_le (by
      rintro _ (hx | hx)
      · exact hup hx
      · rw [Set.mem_singleton_iff.1 hx]; exact hμR)
    obtain ⟨s, hs, -, hR's⟩ := (hch R').1 ⟨hN', hCR⟩
    have hpt := hB.pt ⟨_, (isNormalAffineChart_and_isHomogeneous_normalizedBlowupChart (G' := G') hG hN hG' hpT hTf c₀ htr hadj hs).1, hR's⟩
    have hAd : A ≤ comapBase R' := fun a ha => hCR (mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField ha))
    have hBR : normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow T c₀ μ) μ ≤ R' := by
      unfold normalizedBlowupChart
      refine normalization_le (Algebra.adjoin_le ?_) hpt.2.1
      rintro _ (hx | ⟨g, hg, rfl⟩)
      · exact hCR hx
      · rcases hg with hg | ⟨t, ht, rfl⟩
        · rw [Set.mem_singleton_iff.1 hg]; show μ / μ ∈ R'; rw [div_self hμ0]; exact R'.one_mem
        · have h1 : algebraMap K K' t ∈ pullToExtension F.X (idealPow F.π c₀) R' := by
            rw [(cubeIdeal_eq_spanIn_and_pullToExtension_eq hB hV hpT c₀ μ hpt.1 hAd).2]; exact Submodule.subset_span ⟨t, ht, rfl⟩
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hpu h1)
          show algebraMap K K' t / μ ∈ R'
          rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hμ0, mul_one]; exact a.2
    exact hV.chart_mem hNv hsubN hN' hBR

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

theorem toricExtensionIsVariety_of_properties (k : Type u) [CommRing k] (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    ToricExtensionIsVariety k := by
  intro K _ _ _ j F c₀ _ K' _ _ _ _ μ G' htr hadj hG'
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨hNv, ho, hoi⟩ := isNormalVariety_cube_and_isOpenSubspace hB hG hV hI hN F c₀ htr hadj hG'
  refine ⟨hV.openVar K' _ _ hNv ho ?_, hoi,
    fun A S hA hAi hAX hSA hS0 hπ => isNormalAffineChart_toricExtensionChart hB hG hV hI hN F c₀ htr hadj hG' ⟨hA, hAi, hAX, hSA, hS0, hπ⟩⟩
  obtain ⟨A, S, hp, -, -⟩ := exists_isInvariantGeneratingChart_mem_spec hB F (hV.top F.var)
  obtain ⟨hc, -, hspec, -⟩ := isNormalAffineChart_toricExtensionChart hB hG hV hI hN F c₀ htr hadj hG' hp
  have htop := hB.top hc.2.1
  rw [hspec] at htop
  exact ⟨⊤, htop.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
