import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.AugmentedMonoidWeight
import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomialIndependence
import Desingularization.SemistableReduction.SeriesFamilies.ResidueParameterCoordinates
import Desingularization.SemistableReduction.SeriesFamilies.SeparatingResidueBasisPerfect
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsTorificationData_of_existsHomogeneousLogCoord (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hGL : MuInvariantChartDescends k) (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) (hGC : LogCharts.ExistsLogChartNearPoint k)
    (hCG : LogCharts.LogChartPointHasLogCoord k) (hLogCoordSepTranscBasis : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hMonDivisorUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hRS : ExistsLogCoordinatesWithResidueParameter k) :
    ExistsTorificationData k := by
  intro K K' _ _ _ _ i μ E M c g hTS R' hR hgood
  obtain ⟨ht, htop, hM, hE, hinv, hu, hgE, hg0, hμE, hgμ⟩ := hTS
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  have hlocR' : IsLocalSubalgebra R' := (hb.spec_iff.1 hR).1
  obtain ⟨p, hp, hpU, -, -⟩ := hb.atPrime hle hR
  have hgRs := good_localization_of_good hb ht hinv hR hp hpU hGC hCG hE hgE hgood
  obtain ⟨C, hey, hyy, -⟩ := exists_logCoord_isMuHomogeneous hb ht hinv hp htop hExistsHomogeneousLogCoord hE hgE hg0 hgRs
  choose we hwe using hey
  choose wy hwy using hyy
  have hey' : ∀ j, IsMuHomogeneous i μ (C.e j : K') := fun j => ⟨we j, hwe j⟩
  have hyy' : ∀ j, IsMuHomogeneous i μ (C.y j) := fun j => ⟨wy j, hwy j⟩
  obtain ⟨lam, ν, hν, hνw, hL⟩ := exists_unit_weight_generator (i := i) hμ R'
  have huR : Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i c) := LaurentEvaluation.isUnitIn_of_le hle hu
  have huw : HasMuWeight i μ M (μ ^ M * i c) := ⟨c, by rw [zpow_natCast]; ring⟩
  obtain ⟨q, hq⟩ := hL _ _ huR huw
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hq; omega
  obtain ⟨hchart0, -, hcl3, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  have hPt0 : IsPoint (R'.comap i) := ⟨E.comap i, hchart0, hcl3 R' hR⟩
  obtain ⟨d, W, hWres, hWsep⟩ := GoodDescendsFromGenericTranslate.existsLiftedSeparatingResidueBasis_of_perfectBaseField k hb (R'.comap i) hPt0
  have hSpec : localizationAtLargestHomogeneousIdeal ht hinv p ∈ Desingularization.LogRegularModels.spec E := localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp
  have hlocS : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 hSpec).1
  have hleS : R' ≤ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hPtS : IsPoint (localizationAtLargestHomogeneousIdeal ht hinv p) := isPoint_localizationAtLargestHomogeneousIdeal ht hinv hp hE
  have hloc0 : IsLocalSubalgebra (R'.comap i) := (hb.pt hPt0).1
  have hmap : (R'.comap i).map i ≤ localizationAtLargestHomogeneousIdeal ht hinv p := fun x hx => hleS (weightZeroSubalgebra_le R' hx)
  have hνS : Desingularization.LogRegularModels.IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) ν := LaurentEvaluation.isUnitIn_of_le hleS hν
  obtain ⟨hCd, C', hr, hc, hd, he', hy', hW'⟩ := hRS i (R'.comap i) (localizationAtLargestHomogeneousIdeal ht hinv p) ν W hloc0 hlocS hmap hνS
    (fun s a ha => isUnit_sum_mul_pow_iff hb hG ht htop hinv hR hp hpU hlam0 hν hνw s a ha)
    (exists_adjoin_mul_sub_mem_nonUnits hb hG ht htop hinv hR hp hpU hν hνw hL) hWres hWsep _ C
  have hAI' := (hLogCoordSepTranscBasis K' _ (localizationAtLargestHomogeneousIdeal ht hinv p) hPtS C').1
  have hAI := algebraicIndependent_of_fin_cast C.e C.y (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') C'.e C'.y C'.W
    hr hc hd he' hy' hW' hAI'
  have hy0 : ∀ j, C.y j ≠ 0 := fun j => hAI.ne_zero (Sum.inr (Sum.inl j))
  obtain ⟨Gs, hGs1, hGs2⟩ := exists_finset_nonUnits_subset_span_logMonomial ht hinv hp hE hgE C hMonoidMonomialsAreMonomial (ν := ν)
  have hQR : ∀ x ∈ augmentedMonoid C.Q C.c, logMonomial C.e C.y ν x ∈ R' := fun x hx =>
    logMonomial_mem hb hG ht htop hinv hR hp hpU hE hgE C hMonoidMonomialsAreMonomial hey' hyy' hν hx
  have hGsNonunitMonomials : ∀ x ∈ Gs, x ∈ augmentedMonoid C.Q C.c ∧ logMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (logMonomial C.e C.y ν x) := fun x hx =>
    ⟨(hGs1 x hx).1, hQR x (hGs1 x hx).1, fun h =>
      (logMonomial_mem_nonUnits hb hG ht htop hinv hR hp hpU hE hgE C hMonoidMonomialsAreMonomial hey' hyy' hν hy0 (hGs1 x hx).1 (hGs1 x hx).2).2
        (LaurentEvaluation.isUnitIn_of_le hleS h)⟩
  have hNU : ∀ l f, f ∈ R' → ¬ Desingularization.LogRegularModels.IsUnitIn R' f → HasMuWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - weightHomOfWeights we wy lam x), z = logMonomial C.e C.y ν x * b} :=
    fun l f hf hfU hw => mem_span_of_not_isUnit_of_hasMuWeight hb hG ht htop hinv hR hp hpU C hν hwe hwy hνw hGs2 hf hfU hw
  have hstep : ∀ l f, f ∈ weightSubmodule i μ R' l → f ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - weightHomOfWeights we wy lam x), z = logMonomial C.e C.y ν x * b} := by
    intro l f hf
    by_cases hfU : Desingularization.LogRegularModels.IsUnitIn R' f
    · exact Submodule.mem_sup_left (mem_characterSpan_of_isUnit ht hinv C hν hνw hL hfU hf.2)
    · exact Submodule.mem_sup_right (hNU l f hf.1 hfU hf.2)
  have hfg : ∀ l, (weightSubmodule i μ R' l).FG := fun l => weightSubmodule_fg hb hG hGL ht htop hM hE hinv hu hR l
  have hspan := weightSubmodule_le_characterSpan hb ht hlocR' hle hM hu C hν hy0 hwe hwy hνw Gs hGsNonunitMonomials hstep hfg
  obtain ⟨a₀, ha₀, hunit, hrad⟩ := C.bdry
  obtain ⟨m₁, hm1Q, hm1y, hm1w⟩ := exists_mem_augmentedMonoid_weight_eq_one hb hG ht htop hinv hR hp hpU hE hgE C hMonDivisorUnitTimesMonomial hμE hgμ hL hwe wy
  refine ⟨{
    r := C.r
    c := C.c
    d := d
    Q := C.Q
    a₀ := a₀
    wt := weightHomOfWeights we wy lam
    q := q
    m₁ := m₁
    χ := logMonomial C.e C.y ν
    W := W
    fg := C.fg
    sat := C.sat
    gen := C.gen
    a0_mem := ha₀
    unit := hunit
    hq := ?_
    hm := ⟨hm1Q, hm1y, hm1w⟩
    char := ?_
    hwt := logMonomial_hasMuWeight C.e C.y ν hμ hwe hwy hνw
    mem := hQR
    nonU := ?_
    span := fun l f hf hw => hspan l ⟨hf, hw⟩
    maxl := fun f hf => mem_span_logMonomial_of_mem_nonUnits ht C hν hy0 hνw Gs hGsNonunitMonomials hNU hspan hQR hf
    res := hWres
    sep := hWsep
    dim := ?_
    bdry := ?_ }⟩
  · simp only [weightHomOfWeights_apply]; simp; linarith
  · exact ⟨logMonomial_zero C.e C.y ν, logMonomial_add C.e C.y ν hy0 hν.2.1, linearIndependent_logMonomial_mul_monomial C.e C.y ν (fun l => i (W l)) hAI⟩
  · intro x hx hw0 hx0
    by_cases h : x.1 ≠ 0 ∨ x.2.1 ≠ 0
    · intro hU
      exact (logMonomial_mem_nonUnits hb hG ht htop hinv hR hp hpU hE hgE C hMonoidMonomialsAreMonomial hey' hyy' hν hy0 hx h).2 (LaurentEvaluation.isUnitIn_of_le hleS hU)
    · push Not at h
      obtain ⟨h1, h2⟩ := h
      have h3 : x.2.2 * lam = 0 := by simpa [weightHomOfWeights_apply, h1, h2] using hw0
      have h4 : x.2.2 = 0 := (mul_eq_zero.1 h3).resolve_right hlam0
      exact absurd (Prod.ext h1 (Prod.ext h2 h4)) hx0
  · have h1 := C.dim
    rw [trdeg_eq_add_one_of_transcendental ht htop, hCd] at h1
    exact eq_natCast_of_add_one_eq (by rw [h1]; push_cast; ring)
  · rw [logMonomial_eq_laurentMonomial]
    exact radical_eq_radical_laurentMonomial hb hG ht htop hinv hR hp hpU hE hgE C hMonoidMonomialsAreMonomial hey' ha₀ hrad

end Desingularization.SemistableReduction.BallFamilies
