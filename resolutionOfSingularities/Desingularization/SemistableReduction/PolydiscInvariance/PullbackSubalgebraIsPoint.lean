import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.PullbackCoordinates
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.PullbackChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem isTrivialOnBase_normValuation (hP : IsIsometricEmbedding η P) : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := by
  refine apply_algebraMap_eq_one_of_le_one fun c => ?_
  have e : algebraMap k Ω c = P (algebraMap k K c) := (P.commutes c).symm
  have := η.triv c
  rw [toFun_eq_normValuation_map hP] at this
  rw [e]
  exact_mod_cast this

theorem comap_fg_of_isImageField (hL : IsImageField P L) {B : Subalgebra k Ω} (hBL : ∀ z ∈ B, z ∈ L) (hB : B.FG) :
    (B.comap P).FG := by
  classical
  obtain ⟨s, hs⟩ := hB
  refine ⟨s.image (partialInv P), ?_⟩
  have hsP : ∀ y ∈ s, P (partialInv P y) = y := fun y hy =>
    map_partialInv_of_exists P ((hL y).1 (hBL y (hs ▸ Algebra.subset_adjoin hy)))
  have himg : P '' ((s.image (partialInv P) : Finset K) : Set K) = (s : Set Ω) := by
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hsP z hz]
      exact hz
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, hsP y hy⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    show P z ∈ B
    rw [← hs, ← himg]
    exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
  · intro f hf
    have hf' : P f ∈ Algebra.adjoin k (P '' ((s.image (partialInv P) : Finset K) : Set K)) := by
      rw [himg, hs]
      exact hf
    rw [← AlgHom.map_adjoin] at hf'
    obtain ⟨g, hg, he⟩ := hf'
    have : g = f := (P : K →+* Ω).injective he
    rw [← this]
    exact hg

theorem isPoint_pullbackSubalgebra [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C' : MonomialChart (normValuation Ω) L) :
    IsPoint (pullbackSubalgebra P C') := by
  obtain ⟨B, hB, hR⟩ := C'.aff
  have hBL := mem_of_isAffineModel hB
  have hBR := mem_localRing_of_mem C' hR
  have hB0 : ∀ z ∈ B, P (partialInv P z) = z := fun z hz => map_partialInv_of_exists P ((hL z).1 (hBL z hz))
  set B₀ := B.comap P with hB₀
  have hpB : ∀ z ∈ B, partialInv P z ∈ B₀ := fun z hz => by
    show P (partialInv P z) ∈ B
    rw [hB0 z hz]
    exact hz
  have hFG : B₀.FG := comap_fg_of_isImageField hL hBL hB.1
  have hFrac : SpansFractionField B₀ := by
    intro x
    obtain ⟨g, hg, h, hh, he⟩ := (hB.2.2 (P x)).1 ((hL _).2 ⟨x, rfl⟩)
    by_cases h0 : h = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      rw [h0, div_zero] at he
      rw [zero_div]
      exact (P : K →+* Ω).injective (by simpa using he)
    · refine ⟨partialInv P g, hpB g hg, partialInv P h, hpB h hh, ?_, ?_⟩
      · intro hz
        apply h0
        rw [← hB0 h hh, hz, map_zero]
      · apply (P : K →+* Ω).injective
        simp only [AlgHom.coe_toRingHom, map_div₀, hB0 g hg, hB0 h hh]
        exact he
  have hA := ((normalizationFinite k) hFG hFrac).1
  refine ⟨Desingularization.LogRegularModels.normalization B₀, hA, (subalgebraSpectrumProperties k).spec_iff.2 ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases h1 : normValuation Ω (P x) = 1
    · exact Or.inl ((isUnitIn_pullbackSubalgebra_iff C' hx).2 h1)
    · right
      have hlt : normValuation Ω (P x) < 1 := lt_of_le_of_ne (le_one_of_mem_localRing C' _ ((mem_pullbackSubalgebra_iff C').1 hx)) h1
      refine (isUnitIn_pullbackSubalgebra_iff C' (sub_mem (one_mem _) hx)).2 ?_
      rw [map_sub, map_one]
      exact Valuation.map_one_sub_of_lt _ hlt
  · rw [Desingularization.LogRegularModels.normalization, Algebra.adjoin_le_iff]
    intro x hx
    have hx' : IsIntegral B₀ x := hx
    have hN := Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase (k := k) (isTrivialOnBase_normValuation hP) L C' (P x) ((hL _).2 ⟨x, rfl⟩)
    apply hN
    let φ : B₀ →+* C'.R := RingHom.codRestrict (P.toRingHom.comp (algebraMap B₀ K)) C'.R.toSubsemiring
      (fun b => hBR _ b.2)
    exact IsIntegral.map_of_comp_eq φ P.toRingHom (by ext; rfl) hx'
  · intro x hx
    have hx' : P x ∈ (C'.R : Set Ω) := hx
    rw [hR] at hx'
    obtain ⟨g, hg, h, hh, h1, he⟩ := hx'
    have hsub : ∀ z ∈ B₀, z ∈ Desingularization.LogRegularModels.normalization B₀ := fun z hz =>
      Algebra.subset_adjoin (isIntegral_algebraMap (R := B₀) (x := (⟨z, hz⟩ : B₀)))
    refine ⟨partialInv P g, hsub _ (hpB g hg), partialInv P h, hsub _ (hpB h hh), ?_, ?_⟩
    · have hm : partialInv P h ∈ pullbackSubalgebra P C' := by
        rw [mem_pullbackSubalgebra_iff, hB0 h hh]
        exact hBR h hh
      rw [isUnitIn_pullbackSubalgebra_iff C' hm, hB0 h hh]
      exact h1
    · apply (P : K →+* Ω).injective
      simp only [AlgHom.coe_toRingHom, map_div₀, hB0 g hg, hB0 h hh]
      exact he

end Desingularization.SemistableReduction.CubeTranslations.PullbackChart
