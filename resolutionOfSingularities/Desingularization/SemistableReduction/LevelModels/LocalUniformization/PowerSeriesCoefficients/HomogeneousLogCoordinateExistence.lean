import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ExtendedExponentLinearWeight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentLinearIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogCoordinatesWithResidueBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecializationToPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LiftedSeparatingTranscendenceBasis
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsHomogeneousLogCoordinates_of_existsHomogeneousLogCoord (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hGL : InvariantChartComapIsChart vk) (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord vk) (hGC : LogCharts.LogChartNearGoodPoint vk)
    (hCG : LogCharts.PointsOfLogChartGood vk) (hLogCoordSepTranscBasis : LogCharts.LogCoordIsSeparatingTranscendenceBasis vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hRS : LogCoordinatesWithResidueBasis vk)
    (hRSt : GoodnessDescendsFromGenericTranslate.ExistsLiftedSeparatingTranscendenceBasis vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) :
    ExistsHomogeneousLogCoordinates vk := by
  intro K K' _ _ _ _ i μ E M c g hTS R' hR hgood hvertR
  obtain ⟨ht, htop, hM, hE, hinv, hu, hgE, hg0, hμE, hgμ⟩ := hTS
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  have hlocR' : IsLocalSubalgebra R' := (hb.spec_iff.1 hR).1
  obtain ⟨p, hp, hpU, -, -⟩ := hb.atPrime hle hR
  have hgRs := hasLogCoordinates_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU hGC hCG hE hgE hgood
  obtain ⟨C, hey, hyy, -⟩ := exists_logCoordinates_isWeightHomogeneous hb ht hinv hp htop hExistsHomogeneousLogCoord hE hgE hg0 hgRs
  choose we hwe using hey
  choose wy hwy using hyy
  have hey' : ∀ j, IsWeightHomogeneous i μ (C.e j : K') := fun j => ⟨we j, hwe j⟩
  have hyy' : ∀ j, IsWeightHomogeneous i μ (C.y j) := fun j => ⟨wy j, hwy j⟩
  obtain ⟨lam, ν, hν, hνw, hL⟩ := exists_isUnitIn_weight_generator (i := i) hμ R'
  have huR : IsUnitIn R' (μ ^ M * i c) := WeightGenerators.isUnitIn_mono hle hu
  have huw : HasWeight i μ M (μ ^ M * i c) := ⟨c, by rw [zpow_natCast]; ring⟩
  obtain ⟨q, hq⟩ := hL _ _ huR huw
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hq; omega
  obtain ⟨hchart0, -, hcl3, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  have hPt0 : IsPoint (R'.comap (i.restrictScalars vk.integer)) :=
    ⟨E.comap (i.restrictScalars vk.integer), hchart0, hcl3 R' hR⟩
  obtain ⟨d, W, hWres, hWsep⟩ := hRSt (R'.comap (i.restrictScalars vk.integer)) hPt0
  have hSpec : localizationAtLargestHomogeneousIdeal ht hinv p ∈ spec E := localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp
  have hlocS : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 hSpec).1
  have hleS : R' ≤ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hPtS : IsPoint (localizationAtLargestHomogeneousIdeal ht hinv p) := isPoint_localizationAtLargestHomogeneousIdeal ht hinv hp hE
  have hloc0 : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := (hb.pt hPt0).1
  have hmap : (R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer) ≤ localizationAtLargestHomogeneousIdeal ht hinv p :=
    fun x hx => hleS (weightZeroSubalgebra_le R' hx)
  have hνS : IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) ν := WeightGenerators.isUnitIn_mono hleS hν
  obtain ⟨hCd, C', hr, hc, hd, he', hy', hW'⟩ :=
    hRS i (R'.comap (i.restrictScalars vk.integer)) (localizationAtLargestHomogeneousIdeal ht hinv p) ν W hloc0 hlocS hmap hνS
      (fun s a ha => isUnitIn_sum_mul_pow_iff hb hG ht htop hinv hR hp hpU hlam0 hν hνw s a ha)
      (exists_mul_sub_adjoin_mem_nonunitsIn hb hG ht htop hinv hR hp hpU hν hνw hL) hWres hWsep _ C
  have hAI' := (hLogCoordSepTranscBasis K' _ (localizationAtLargestHomogeneousIdeal ht hinv p) hPtS C').1
  have hAI := algebraicIndependent_of_fin_cast C.e C.y (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') C'.e C'.y C'.W
    hr hc hd he' hy' hW' hAI'
  have hy0 : ∀ j, C.y j ≠ 0 := fun j => hAI.ne_zero (Sum.inr (Sum.inl j))
  obtain ⟨Gs, hGs1, hGs2⟩ := exists_finset_nonunitsIn_subset_span ht hinv hp hE hgE C hTermMemMonomialsAndNonUnitIff (ν := ν) hM1
  have hQR : ∀ x ∈ extendedExponentMonoid C.monoid C.c, term (laurentCharacter C.e C.y ν) x ∈ R' := fun x hx =>
    term_laurentCharacter_mem hb hG ht htop hinv hR hp hpU hE hgE C hTermMemMonomialsAndNonUnitIff hey' hyy' hν hx
  have hGsTermMemNonUnit : ∀ x ∈ Gs, x ∈ extendedExponentMonoid C.monoid C.c ∧ term (laurentCharacter C.e C.y ν) x ∈ R' ∧ ¬ IsUnitIn R' (term (laurentCharacter C.e C.y ν) x) :=
    fun x hx =>
      ⟨(hGs1 x hx).1, hQR x (hGs1 x hx).1, fun h =>
        (term_laurentCharacter_mem_nonunitsIn hb hG ht htop hinv hR hp hpU hE hgE C hTermMemMonomialsAndNonUnitIff hey' hyy' hν hy0 (hGs1 x hx).1 (hGs1 x hx).2).2
          (WeightGenerators.isUnitIn_mono hleS h)⟩
  obtain ⟨a₁, ha₁0, ha₁1, ha₁N⟩ := hvertR
  have hvert : ∀ a ∈ smallConstants vk K', ¬ IsUnitIn R' a := by
    rintro _ ⟨c₀, hc₀, rfl⟩ hU
    apply ha₁N.2
    have hc00 : c₀ ≠ 0 := fun h => hU.2.1 (by rw [h, map_zero])
    have hva : 0 < vk a₁ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 ha₁0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hva hc₀
    have hd : vk (c₀ ^ n / a₁) ≤ 1 := by
      rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le zero_le
    have hdR : algebraMap k K' (c₀ ^ n / a₁) ∈ R' := Subalgebra.algebraMap_mem _ (⟨_, hd⟩ : vk.integer)
    refine ⟨ha₁N.1, (map_ne_zero _).2 ha₁0, ?_⟩
    have e : (algebraMap k K' a₁)⁻¹ = algebraMap k K' (c₀ ^ n / a₁) * ((algebraMap k K' c₀)⁻¹) ^ n := by
      rw [map_div₀, map_pow, inv_pow]
      have h1 : algebraMap k K' c₀ ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hc00)
      have h2 : algebraMap k K' a₁ ≠ 0 := (map_ne_zero _).2 ha₁0
      field_simp
    rw [e]; exact R'.mul_mem hdR (R'.pow_mem hU.2.2 n)
  have hNU : ∀ l f, f ∈ R' → ¬ IsUnitIn R' f → HasWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      ({z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - linearWeight we wy lam x.2), z = term (laurentCharacter C.e C.y ν) x * b} ∪
        {z | ∃ a ∈ smallConstants vk K', ∃ b ∈ weightSubmodule i μ R' l, z = a * b}) :=
    fun l f hf hfU hw => mem_span_term_mul_of_not_isUnitIn hb hG ht htop hinv hR hp hpU C hν hwe hwy hνw hGs2 hf hfU hw
  have hstep : ∀ l f, f ∈ weightSubmodule i μ R' l →
      f ∈ (termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l ⊔ nonUnitWeightSubmodule (i := i) (μ := μ) hb hlocR' l) ⊔
        Submodule.span (weightZeroSubalgebra i R')
          {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - linearWeight we wy lam x.2), z = term (laurentCharacter C.e C.y ν) x * b} := by
    intro l f hf
    by_cases hfU : IsUnitIn R' f
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (mem_termSpan_of_isUnitIn ht hinv C hν hνw hL hfU hf.2))
    · have h1 := hNU l f hf.1 hfU hf.2
      rw [Submodule.span_union] at h1
      obtain ⟨f1, hf1, f2, hf2, rfl⟩ := Submodule.mem_sup.1 h1
      refine Submodule.add_mem _ (Submodule.mem_sup_right hf1)
        (Submodule.mem_sup_left (Submodule.mem_sup_right ?_))
      refine Submodule.span_le.2 ?_ hf2
      rintro z ⟨a, ha, b, hbV, rfl⟩
      exact smallConstant_mul_mem_nonUnitIdeal_smul hb hlocR' ha (hvert a ha) hbV
  have hfg : ∀ l, (weightSubmodule i μ R' l).FG := fun l => weightSubmodule_fg hb hG hGL ht htop hM hE hinv hu hR l
  have hspan := weightSubmodule_le_termSpan hb ht hlocR' hle hM hu C hν hy0 hwe hwy hνw Gs hGsTermMemNonUnit hstep hfg
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  obtain ⟨m₁, hm1Q, hm1y, hm1w⟩ := exists_mem_extendedExponentMonoid_linearWeight_eq_one hb hG ht htop hinv hR hp hpU hE hgE C hMonomialEqUnitMulTerm hμE hgμ hL hwe wy
  have hCm : 0 < C.m := by
    by_contra h0
    obtain ⟨-, hk⟩ := C.hor (by omega)
    have h1 := mem_nonunitsIn_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG ⟨0, hasWeight_zero_algebraMap (i := i) (μ := μ) a₁⟩ ha₁N.1 ha₁N.2
    exact h1.2 ⟨h1.1, (map_ne_zero _).2 ha₁0, by rw [← map_inv₀]; exact hk _⟩
  refine ⟨{
    r := C.r
    c := C.c
    d := d
    m := C.m
    t := C.t
    a₀ := (ϖ, 0)
    wt := linearWeight we wy lam
    q := q
    m₁ := m₁
    χ := laurentCharacter C.e C.y ν
    W := W
    vert := hCm
    a0_mem := ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hϖ1.le, hϖ0⟩
    hq := ?_
    hm := ⟨hm1Q, hm1y, hm1w⟩
    char := ?_
    hwt := hasWeight_laurentCharacter C.e C.y ν hμ hwe hwy hνw
    mem := hQR
    nonU := ?_
    span := fun l f hf hw => hspan l ⟨hf, hw⟩
    maxl := fun f hf => map_mem_span_nonunitWeightZeroTerms ht C hν hy0 Gs hGsTermMemNonUnit hvert hNU hspan hQR hf
    res := hWres
    sep := hWsep
    dim := ?_
    bdry := ?_ }⟩
  · simp only [linearWeight_apply]; simp; linarith
  · exact ⟨laurentCharacter_zero C.e C.y ν, laurentCharacter_add C.e C.y ν hy0 hν.2.1, linearIndependent_laurentCharacter_mul_prod C.e C.y ν (fun l => i (W l)) hAI⟩
  · intro x hx hw0 hx0
    by_cases h : (x.1⁻¹, -x.2.1) ∉ C.monoid ∨ x.2.2.1 ≠ 0
    · intro hU
      exact (term_laurentCharacter_mem_nonunitsIn hb hG ht htop hinv hR hp hpU hE hgE C hTermMemMonomialsAndNonUnitIff hey' hyy' hν hy0 hx h).2 (WeightGenerators.isUnitIn_mono hleS hU)
    · push Not at h
      obtain ⟨h1, h2⟩ := h
      exact absurd ⟨inv_ne_zero hx.1, h1, fun j => by
        show 0 ≤ (-x.2).2.1 j
        simp [h2]⟩ hx0
  · have h1 := C.dim
    rw [trdeg_eq_trdeg_add_one_of_transcendental ht htop, hCd] at h1
    exact eq_natCast_of_add_one_eq_natCast_succ (by rw [h1]; push_cast; ring)
  · show radical R' {i g} = radical R' {term (laurentCharacter C.e C.y ν) (ϖ, ((0 : Fin C.r → ℤ), 0, 0))}
    rw [term_laurentCharacter_eq_monomialTerm C.e C.y ν ((ϖ, 0) : k × (Fin C.r → ℤ))]
    exact radical_map_eq_radical_monomialTerm hb hG ht htop hinv hR hp hpU hE hgE C hTermMemMonomialsAndNonUnitIff hey' (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hϖ1.le) hϖ0
      (by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const]; exact hrad)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
