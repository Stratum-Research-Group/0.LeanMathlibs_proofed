import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.WeightSpaceLogCoordinates
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ResidueFieldPBasis
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorusCharacterMonomials
import Desingularization.LogResolution.LogChartAlgebra.GradedCharts
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogChartsOverPerfectField
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.Torification Desingularization.Families Desingularization.LogResolution.Torification.HomogeneousLogCoords Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing IsLocalRing
universe u

private theorem ne_zero_of_isPBasis (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (j : ι) : t j ≠ 0 := by
  intro h0
  obtain ⟨a, -, hu⟩ := h 0
  let I₁ : ι → Fin p := fun l => if l = j then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
  let a1 : (ι → Fin p) → R := fun I => if I = I₁ then 1 else 0
  have hI : (∏ l, t l ^ ((I₁ l : Fin p) : ℕ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [I₁, h0])
  have h1 := hu a1 (by
    show (0 : R) = ∑ I, (∏ l, t l ^ ((I l : Fin p) : ℕ)) * a1 I ^ p
    rw [Finset.sum_eq_single I₁]
    · rw [hI, zero_mul]
    · intro I _ hI'; simp [a1, hI', zero_pow hp.out.ne_zero]
    · simp)
  have h2 := hu (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
  have h3 := congrFun (h1.trans h2.symm) I₁
  simp [a1] at h3

theorem homogeneousLogCoordinatesExist_of_existsHomogeneousLogCoord (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [hpp : Fact p.Prime] [CharP k p]
    (hExistsHomogeneousLogCoord : ExistsHomogeneousLogCoord k) : HomogeneousLogCoordinatesExist k := by
  haveI : Desingularization.LogResolution.FFiniteCharPos k := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite k p
  have hb : LocalizationAxioms k := localizationAxioms k
  have hG : GradingProperties k := gradingProperties k hb
  have hGL : GradedLocalChart k := TorificChartData.GradedChartLocalization.gradedChartLocalizes_of_localizationAxioms k hb
  have hGC : GoodPointHasLogChartRing k := goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral k p (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p)
  have hCG : WeakLogChartRingPointsGood k := weakLogChartRingPointsGood k p
  have hMonomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k := GoodPointProperties.monomialIsUnitMulLogMonomial k
  have hLogMonomialNonunitIff : LogMonomialIsMonomialNonunitIff k := logMonomialIsMonomialNonunitIff k
  intro K K' _ _ _ _ i μ E M c g hTS R' hR hgood
  obtain ⟨ht, htop, hM, hE, hinv, hu, hgE, hg0, hμE, hgμ⟩ := hTS
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP K' p := charP_of_injective_algebraMap (algebraMap k K').injective p
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  have hlocR' : IsLocalSubring R' := (hb.spec_iff.1 hR).1
  obtain ⟨P0, hP0, hpU, -, -⟩ := hb.atPrime hle hR
  have hgRs := TorificChartData.WeightSpaceCharacterSpan.isLogRegularFFinite_localizationMaxHomogeneousSubideal hb ht hinv hR hP0 hpU hGC hCG hE hgE hgood
  obtain ⟨C, hey, hyy⟩ := TorificChartData.WeightSpaceCharacterSpan.exists_logCoord_isPowerHomogeneous hb ht hinv hP0 htop hExistsHomogeneousLogCoord hE hgE hg0 hgRs
  choose we hwe using hey
  choose wy hwy using hyy
  have hey' : ∀ j, IsPowerHomogeneous i μ (C.e j : K') := fun j => ⟨we j, hwe j⟩
  have hyy' : ∀ j, IsPowerHomogeneous i μ (C.y j) := fun j => ⟨wy j, hwy j⟩
  obtain ⟨lam, ν, hν, hνw, hL⟩ := exists_isUnitIn_hasPowerWeight_generator (i := i) hμ R'
  have huR : Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i c) := LaurentEvaluation.isUnitIn_mono hle hu
  have huw : HasPowerWeight i μ M (μ ^ M * i c) := ⟨c, by rw [zpow_natCast]; ring⟩
  obtain ⟨q, hq⟩ := hL _ _ huR huw
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hq; omega
  obtain ⟨hchart0, -, hcl3, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  have hPt0 : IsPoint (R'.comap i) := ⟨E.comap i, hchart0, hcl3 R' hR⟩
  haveI : IsLocalRing (R'.comap i) := hb.loc_iff.1 (hb.spec_iff.1 (hcl3 R' hR)).1
  haveI : CharP (R'.comap i) p := charP_of_injective_algebraMap (algebraMap k (R'.comap i)).injective p
  haveI : CharP (ResidueField (R'.comap i)) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField (R'.comap i))).injective p
  have hFR := RegularPointGood.isFrobeniusFinite_of_isPoint p (R'.comap i) hPt0
  have hFk := RegularPointGood.isFrobeniusFinite_residueField p (R'.comap i) hFR
  obtain ⟨⟨d, Wb, hWb⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p (ResidueField (R'.comap i)) hFk
  choose Wl hWl using fun j => residue_surjective (Wb j)
  have hWres : IsResidueFieldPBasis p (R'.comap i) (fun j => (Wl j : K)) := by
    refine RegularPointGood.isResidueFieldPBasis_of_isPBasis_residue p (R'.comap i) Wl ?_
    have : (fun j => residue (R'.comap i) (Wl j)) = Wb := funext hWl
    rw [this]; exact hWb
  set W : Fin d → K := fun j => (Wl j : K) with hWdef
  have hSpec : localizationMaxHomogeneousSubideal ht hinv P0 ∈ Desingularization.LogRegularModels.spec E := localizationMaxHomogeneousSubideal_mem_spec ht hinv hP0
  have hlocS : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv P0) := (hb.spec_iff.1 hSpec).1
  have hleS : R' ≤ localizationMaxHomogeneousSubideal ht hinv P0 := le_localizationMaxHomogeneousSubideal hb ht hinv hR hP0 hpU
  have hPtS : IsPoint (localizationMaxHomogeneousSubideal ht hinv P0) := isPoint_localizationMaxHomogeneousSubideal ht hinv hP0 hE
  have hmap : (R'.comap i).map i ≤ localizationMaxHomogeneousSubideal ht hinv P0 := fun x hx => hleS (weightZeroSubalgebra_le R' hx)
  have hνS : Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv P0) ν := LaurentEvaluation.isUnitIn_mono hleS hν
  have hRS := TorificChartData.ResidueFieldPBasis.isResidueFieldPBasis_cons p hb i (R'.comap i) (localizationMaxHomogeneousSubideal ht hinv P0) ν W hlocS hmap hνS
    (fun s a ha => isUnitIn_sum_mul_pow_iff hb hG ht htop hinv hR hP0 hpU hlam0 hν hνw s a ha)
    (exists_adjoin_mul_sub_mem_nonUnits hb hG ht htop hinv hR hP0 hpU hν hνw hL) hWres
  have hCres : IsResidueFieldPBasis p (localizationMaxHomogeneousSubideal ht hinv P0) C.W := by
    have := C.res; rwa [ringExpChar.eq K' p] at this
  have hCd : C.d = d + 1 := TorificChartData.ResidueFieldPBasis.card_eq_of_isResidueFieldPBasis p hb (localizationMaxHomogeneousSubideal ht hinv P0) hPtS C.W _ hCres hRS
  have hpb := (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p K' (principalIdeal (i g)) (localizationMaxHomogeneousSubideal ht hinv P0) hPtS C).2.1
  have hy0 : ∀ j, C.y j ≠ 0 := fun j => by
    have := ne_zero_of_isPBasis _ (logCoordinates C.e C.y C.W) (by rw [ringExpChar.eq K' p] at hpb; exact hpb)
      (Sum.inr (Sum.inl j))
    simpa [logCoordinates] using this
  obtain ⟨Gs, hGs1, hGs2⟩ := TorificChartData.WeightSpaceCharacterSpan.exists_finset_nonUnits_subset_spanIn_characterMonomial ht hinv hP0 hE hgE C hLogMonomialNonunitIff (ν := ν)
  have hQR : ∀ x ∈ extendedMonoid C.Q C.c, characterMonomial C.e C.y ν x ∈ R' := fun x hx =>
    TorificChartData.WeightSpaceCharacterSpan.characterMonomial_mem hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' hyy' hν hx
  have hGensNonunitMonomial : ∀ x ∈ Gs, x ∈ extendedMonoid C.Q C.c ∧ characterMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (characterMonomial C.e C.y ν x) := fun x hx =>
    ⟨(hGs1 x hx).1, hQR x (hGs1 x hx).1, fun h =>
      (TorificChartData.WeightSpaceCharacterSpan.characterMonomial_mem_nonUnits hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' hyy' hν hy0 (hGs1 x hx).1
        (hGs1 x hx).2).2 (LaurentEvaluation.isUnitIn_mono hleS h)⟩
  have hNU : ∀ l f, f ∈ R' → ¬ Desingularization.LogRegularModels.IsUnitIn R' f → HasPowerWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b} :=
    fun l f hf hfU hw => TorificChartData.WeightSpaceCharacterSpan.mem_span_characterMonomial_mul_weightSpace hb hG ht htop hinv hR hP0 hpU C hν hwe hwy hνw hGs2 hf hfU hw
  have hstep : ∀ l f, f ∈ weightSpace i μ R' l → f ∈ characterSpan (i := i) R' C.Q (characterMonomial C.e C.y ν) (linearWeight we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSpace i μ R' (l - linearWeight we wy lam x), z = characterMonomial C.e C.y ν x * b} := by
    intro l f hf
    by_cases hfU : Desingularization.LogRegularModels.IsUnitIn R' f
    · exact Submodule.mem_sup_left (TorificChartData.WeightSpaceCharacterSpan.mem_characterSpan_of_isUnitIn ht hinv C hν hνw hL hfU hf.2)
    · exact Submodule.mem_sup_right (hNU l f hf.1 hfU hf.2)
  have hfg : ∀ l, (weightSpace i μ R' l).FG := fun l => weightSpace_fg hb hG hGL ht htop hM hE hinv hu hR l
  have hspan := TorificChartData.WeightSpaceCharacterSpan.weightSpace_le_characterSpan hb ht hlocR' hle hM hu C hν hy0 hwe hwy hνw Gs hGensNonunitMonomial hstep hfg
  obtain ⟨a₀, ha₀, hunit, hrad⟩ := C.bdry
  obtain ⟨m₁, hm1Q, hm1y, hm1w⟩ := TorificChartData.WeightSpaceCharacterSpan.exists_mem_extendedMonoid_linearWeight_eq_one hb hG ht htop hinv hR hP0 hpU hE hgE C hMonomialIsUnitMulLogMonomial hμE hgμ hL hwe wy
  have hdim : HasPDegree (ringExpChar K) K (C.r + C.c + d) := by
    refine TorificChartData.ResidueFieldPBasis.hasPDegree_of_hasPDegree_succ_of_transcendental p i μ ht htop (E.comap i) hchart0 _ ?_
    have h1 := C.dim
    rw [hCd, ← add_assoc] at h1
    exact h1
  refine ⟨{
    r := C.r
    c := C.c
    d := d
    Q := C.Q
    a₀ := a₀
    wt := linearWeight we wy lam
    q := q
    m₁ := m₁
    χ := characterMonomial C.e C.y ν
    W := W
    fg := C.fg
    sat := C.sat
    gen := C.gen
    a0_mem := ha₀
    unit := hunit
    hq := ?_
    hm := ⟨hm1Q, hm1y, hm1w⟩
    char := ⟨characterMonomial_zero C.e C.y ν, characterMonomial_add C.e C.y ν hy0 hν.2.1⟩
    hwt := hasPowerWeight_characterMonomial C.e C.y ν hμ hwe hwy hνw
    mem := hQR
    nonU := ?_
    span := fun l f hf hw => hspan l ⟨hf, hw⟩
    maxl := fun f hf => TorificChartData.WeightSpaceCharacterSpan.map_mem_spanIn_characterMonomial_of_mem_nonUnits ht C hν hy0 hνw Gs hGensNonunitMonomial hNU hspan hQR hf
    res := by rw [ringExpChar.eq K p]; exact hWres
    dim := hdim
    bdry := ?_ }⟩
  · simp only [linearWeight_apply]; simp; linarith
  · intro x hx hw0 hx0
    by_cases h : x.1 ≠ 0 ∨ x.2.1 ≠ 0
    · intro hU
      exact (TorificChartData.WeightSpaceCharacterSpan.characterMonomial_mem_nonUnits hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' hyy' hν hy0 hx h).2
        (LaurentEvaluation.isUnitIn_mono hleS hU)
    · push Not at h
      obtain ⟨h1, h2⟩ := h
      have h3 : x.2.2 * lam = 0 := by simpa [linearWeight_apply, h1, h2] using hw0
      have h4 : x.2.2 = 0 := (mul_eq_zero.1 h3).resolve_right hlam0
      exact absurd (Prod.ext h1 (Prod.ext h2 h4)) hx0
  · rw [characterMonomial_eq_laurentMonomial]
    exact TorificChartData.WeightSpaceCharacterSpan.radical_eq_radical_laurentMonomial hb hG ht htop hinv hR hP0 hpU hE hgE C hLogMonomialNonunitIff hey' ha₀ hrad

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
