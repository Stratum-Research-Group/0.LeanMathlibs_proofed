import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightGeneratorsFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem exists_finite_span_hasWeight (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : IsTranscendentalOverImage i μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {E : Subalgebra k K'} (hE : Algebra.adjoin k (Set.range h) = E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) (l : ℤ) :
    ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ g ∈ S, HasWeight i μ l g) ∧
      {g | g ∈ E ∧ HasWeight i μ l g} ⊆ (Submodule.span ((E.comap i).map i) S : Set K') := by
  have hhE : ∀ t, h t ∈ E := fun t => hE ▸ Algebra.subset_adjoin ⟨t, rfl⟩
  refine ⟨weightGenerators h d (μ ^ M * i c) M l, weightGenerators_finite _ _ _ _ _, weightGenerators_subset hhE hu M l,
    fun g hg => exists_eq_map_mul_pow_of_mem_weightGenerators i hμ hh M c l hg, ?_⟩
  rintro g ⟨hgE, F, rfl⟩
  refine mem_span_weightGenerators i μ hμ ht hh hM hu.2.1 l F (hE ▸ hgE) _ fun t => ?_
  refine Subalgebra.mem_map.2 ⟨η t ^ M * c ^ (-d t), ?_, (weightZeroRatio_eq i hμ hh M c t).symm⟩
  show i _ ∈ E
  rw [← weightZeroRatio_eq i hμ hh M c t]
  exact weightZeroRatio_mem hhE hu M t

theorem span_hasWeight_eq_of_mem_spec [FaithfulSMul k K'] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (i : K →ₐ[k] K') (μ : K') (ht : IsTranscendentalOverImage i μ)
    {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) {R : Subalgebra k K'} (hR : R ∈ spec E) (l : ℤ) :
    (Submodule.span R {f | f ∈ R ∧ HasWeight i μ l f} : Set K') =
      Submodule.span R {g | g ∈ E ∧ HasWeight i μ l g} := by
  obtain ⟨-, hle, -⟩ := hb.spec_iff.1 hR
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨hfR, F, rfl⟩
    obtain ⟨D, -, h2, h3⟩ := exists_isUnitIn_mul_mem_of_mem_spec hb i μ ht hinv hM hu hR l F hfR
    have e : i F * μ ^ l = (⟨(i D)⁻¹, h3.2.2⟩ : R) • (i F * μ ^ l * i D) := by
      rw [Subalgebra.smul_def]
      show _ = (i D)⁻¹ * (i F * μ ^ l * i D)
      rw [mul_comm ((i D)⁻¹), mul_assoc, mul_inv_cancel₀ h3.2.1, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h2, F * D, by rw [map_mul]; ring⟩)
  · exact Submodule.span_mono fun g hg => ⟨hle hg.1, hg.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

theorem gradedChartDecomposition_of_chartAxioms (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) : GradedChartDecomposition k := by
  intro K' K'' _ _ _ _ _ _ _ _ T E r c htr hr hE hinv hu
  let i : K' →ₐ[k] K'' := IsScalarTower.toAlgHom k K' K''
  have ht : GradedLocalization.IsTranscendentalOverImage i T := fun p hp =>
    (transcendental_iff.1 htr) p (by rw [Polynomial.aeval_def]; exact hp)
  have hμ : T ≠ 0 := GradedLocalization.ne_zero_of_isTranscendentalOverImage ht
  have hinv' : GradedLocalization.IsWeightInvariant i T E := fun f hf => hinv f hf
  have hu' : IsUnitIn E (T ^ r * i c) := by
    have e : T ^ r * i c = algebraMap K' K'' c * T ^ r := mul_comm _ _
    rw [e]; exact hu
  obtain ⟨H, hH, hHE⟩ := GradedLocalization.exists_finset_homogeneous_adjoin_eq i T hμ hinv' hE.1
  choose η d hh using fun t : H => (hH t.1 t.2).2
  have hE' : Algebra.adjoin k (Set.range (fun t : H => (t : K''))) = E := by
    have : Set.range (fun t : H => (t : K'')) = (H : Set K'') := by ext x; simp
    rw [this, hHE]
  refine ⟨⟨GradedLocalization.fg_comap i T hμ ht hh hE' hr hu', GradedLocalization.exists_eq_div_mem_comap i T ht hE hinv' hr hu', fun x hx => ?_⟩,
    fun l => GradedLocalization.exists_finite_span_hasWeight i T hμ ht hh hE' hr hu' l,
    fun R hR => GradedLocalization.comap_mem_spec_comap hB i T ht hinv' hr hu' hR,
    fun R hR l => GradedLocalization.span_hasWeight_eq_of_mem_spec hB i T ht hinv' hr hu' hR l⟩
  show i x ∈ E
  apply hE.2.2
  let ψ : E.comap i →ₐ[k] E := (i.comp (E.comap i).val).codRestrict E (fun a => a.2)
  exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
