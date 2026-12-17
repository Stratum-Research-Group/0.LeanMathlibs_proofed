import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomialsPerronTransform
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
import Desingularization.LocalUniformization.ResolutionBasic
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricExtensionChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZeroBelowGaussNorm
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricCaseConclusion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LocalizedPolynomialChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExpansionInPowers
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantCoefficientInCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataOfZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundedHigherDerivation
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinSeparableRootInvariant
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerDifferentialRank
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricMonomialCompletion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monomial_coords_of_rational_dependence {r : ℕ} (x : Fin r → Ω) (U₀ : Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hx1 : ∀ i, w (x i) < 1) (hU0 : U₀ ≠ 0) (hU1 : w U₀ < 1)
    (hq : ∃ (nq : ℕ) (m : Fin r → ℤ), 0 < nq ∧ w U₀ ^ nq = w (∏ i, x i ^ m i))
    (T : Finset (Option (Fin r) → ℤ)) (hT : ∀ a ∈ T, w (U₀ ^ a none * ∏ i, x i ^ a (some i)) ≤ 1) :
    ∃ (e : ℕ) (ζ : Ω) (xn : Fin r → Ω), 0 < e ∧ w ζ = 1 ∧
      (∃ ν : Fin r → ℤ, ζ = U₀ ^ e / ∏ i, x i ^ ν i) ∧ Desingularization.MultiplicativelyIndependentValues w xn ∧ (∀ k, w (xn k) < 1) ∧
      (∀ k, ∃ (a : Fin r → ℤ) (b : ℤ), xn k = (∏ i, x i ^ a i) * U₀ ^ b) ∧
      (∀ i, ∃ (A : Fin r → ℕ) (B : ℤ), x i = (∏ k, xn k ^ A k) * ζ ^ B) ∧
      (∃ (A : Fin r → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ U₀ = (∏ k, xn k ^ A k) * ζ ^ B) ∧
      (∀ a ∈ T, ∃ (N : Fin r → ℕ) (B : ℤ), U₀ ^ a none * ∏ i, x i ^ a (some i) = (∏ k, xn k ^ N k) * ζ ^ B) := by
  classical
  obtain ⟨nq, m, hn0, hjm⟩ := hq
  let u : Option (Fin r) → Ω := fun o => Option.elim o U₀ x
  have hu : ∀ o, u o ≠ 0 := by
    intro o; cases o with
    | none => exact hU0
    | some i => exact hx.1 i
  have hmon : ∀ a, laurentMonomial u a = U₀ ^ a none * ∏ i, x i ^ a (some i) := fun a => laurentMonomial_option_elim U₀ x a
  have L0 : ∀ a : Option (Fin r) → ℤ, w (laurentMonomial u a) = 1 → a none = 0 → a = 0 := by
    intro a h1 h0
    rw [hmon, h0, zpow_zero, one_mul, map_prod] at h1
    simp only [map_zpow₀] at h1
    have := hx.2 (fun i => a (some i)) h1
    funext o; cases o with
    | none => exact h0
    | some i => exact congrFun this i
  let S : Finset (Option (Fin r) → ℤ) := Finset.univ.image (fun o => Pi.single o 1) ∪ T.filter (fun a => w (laurentMonomial u a) < 1)
  have hS : ∀ a ∈ S, w (laurentMonomial u a) < 1 := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    swap
    · exact (Finset.mem_filter.1 ha).2
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 ha
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_single]
    cases o with
    | none => exact hU1
    | some i => exact hx1 i
  obtain ⟨r', c', b, hrc, hVI, hlt, hone, hpos, hker, hdec⟩ :=
    existsMonomialBasis_of_existsPositiveLatticeBasis (Ω := Ω) (w := w) (existsPositiveLatticeBasis_of_perronPositiveBasis perronPositiveBasis) (Option (Fin r)) u hu S hS
  have hkerdec : ∀ a, w (laurentMonomial u a) = 1 → a = ∑ l, b.repr a (.inr l) • b (.inr l) := by
    intro a ha
    conv_lhs => rw [← b.sum_repr a]
    rw [Fintype.sum_sum_type]
    simp [hker a ha]
  have hP : (∏ i, x i ^ m i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i)
  let a₀ : Option (Fin r) → ℤ := fun o => Option.elim o ((nq : ℕ) : ℤ) (fun i => -m i)
  have ha₀ : w (laurentMonomial u a₀) = 1 := by
    have : laurentMonomial u a₀ = U₀ ^ nq * (∏ i, x i ^ m i)⁻¹ := by
      rw [hmon, ← Finset.prod_inv_distrib]
      congr 1
      · exact zpow_natCast U₀ nq
      · exact Finset.prod_congr rfl fun i _ => zpow_neg (x i) (m i)
    rw [this, map_mul, map_inv₀, map_pow, hjm, mul_inv_cancel₀ ((map_ne_zero w).2 hP)]
  have ha₀n : a₀ none = ((nq : ℕ) : ℤ) := rfl
  have hkne : ∀ l, b (.inr l) none ≠ 0 := fun l h => b.ne_zero (.inr l) (L0 _ (hone l) h)
  have hc1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · subst h
      have h0 : a₀ = 0 := by simpa using hkerdec a₀ ha₀
      have := congrFun h0 none
      rw [ha₀n] at this
      simp at this
      omega
    · exact h
  have hc2 : c' ≤ 1 := by
    by_contra hlt2
    rw [not_le] at hlt2
    let i0 : Fin c' := ⟨0, by omega⟩
    let i1 : Fin c' := ⟨1, by omega⟩
    have hz : w (laurentMonomial u (b (.inr i1) none • b (.inr i0) - b (.inr i0) none • b (.inr i1))) = 1 := by
      rw [laurentMonomial_sub hu, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, map_mul, map_inv₀, map_zpow₀, map_zpow₀, hone, hone, one_zpow,
        one_zpow, inv_one, mul_one]
    have hz0 := L0 _ hz (by simp [mul_comm])
    have hinj : Function.Injective ![(Sum.inr i0 : Fin r' ⊕ Fin c'), Sum.inr i1] := by
      intro s t h
      fin_cases s <;> fin_cases t <;> first | rfl |
        exact absurd (congrArg Fin.val (Sum.inr_injective h)) (by simp [i0, i1])
    have hli := b.linearIndependent.comp _ hinj
    have hli2 : LinearIndependent ℤ ![b (.inr i0), b (.inr i1)] := by
      convert hli using 1
      ext t : 1
      fin_cases t <;> rfl
    have := LinearIndependent.pair_iff.1 hli2 (b (.inr i1) none) (-(b (.inr i0) none))
      (by rw [neg_smul, ← sub_eq_add_neg]; exact hz0)
    exact hkne i1 this.1
  have hc : c' = 1 := le_antisymm hc2 hc1
  subst hc
  have hr : r' = r := by simp at hrc; omega
  subst hr
  let κv := b (.inr 0)
  have hk : κv none ≠ 0 := hkne 0
  let s : ℤ := if 0 < κv none then 1 else -1
  let vs := s • κv
  have hs2 : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
  have hvsn : vs none = ((κv none).natAbs : ℤ) := by
    simp only [vs, s, Pi.smul_apply, smul_eq_mul]
    rw [Int.natCast_natAbs]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hk)]
  let ζ := laurentMonomial u vs
  have hζ1 : w ζ = 1 := by
    show w (laurentMonomial u (s • κv)) = 1
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, map_zpow₀, hone 0, one_zpow]
  have hκ : laurentMonomial u κv = ζ ^ s := by
    show _ = laurentMonomial u (s • κv) ^ s
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_zsmul, ← zpow_mul, hs2, zpow_one]
  let e := (κv none).natAbs
  let ν : Fin _ → ℤ := fun i => -vs (some i)
  have hζform : ζ = U₀ ^ e / ∏ i, x i ^ ν i := by
    show laurentMonomial u vs = _
    rw [hmon, hvsn, zpow_natCast, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_neg, inv_inv]
  have hPν : (∏ i, x i ^ ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i)
  have he0 : 0 < e := Int.natAbs_pos.2 hk
  let xn : Fin _ → Ω := fun k => laurentMonomial u (b (.inl k))
  have hD : ∀ o, ∃ (A : Fin _ → ℕ) (B : ℤ), (∀ k, 1 ≤ A k) ∧ u o = (∏ k, xn k ^ A k) * ζ ^ B := by
    intro o
    have hmem : Pi.single o 1 ∈ S := Finset.mem_union_left _ (Finset.mem_image.2 ⟨o, Finset.mem_univ _, rfl⟩)
    have h := hdec (Pi.single o 1)
    rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform.laurentMonomial_single, laurentMonomial_sum_fin_one] at h
    refine ⟨fun k => (b.repr (Pi.single o 1) (.inl k)).toNat, s * b.repr (Pi.single o 1) (.inr 0),
      fun k => ?_, ?_⟩
    · have := hpos _ hmem k
      show 1 ≤ (b.repr (Pi.single o 1) (.inl k)).toNat
      omega
    · rw [h]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg (hpos _ hmem k).le]
      · rw [zpow_mul, ← hκ]
  have hG : ∀ a, (∀ k, 0 ≤ b.repr a (.inl k)) →
      laurentMonomial u a = (∏ k, xn k ^ (fun k => (b.repr a (.inl k)).toNat) k) * ζ ^ (s * b.repr a (.inr 0)) := by
    intro a ha
    have h := hdec a
    rw [laurentMonomial_sum_fin_one] at h
    rw [h]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (ha k)]
    · rw [zpow_mul, ← hκ]
  have hTd : ∀ a ∈ T, ∃ (N : Fin _ → ℕ) (B : ℤ),
      U₀ ^ a none * ∏ i, x i ^ a (some i) = (∏ k, xn k ^ N k) * ζ ^ B := by
    intro a haT
    refine ⟨_, _, (hmon a).symm.trans (hG a ?_)⟩
    intro k
    rcases lt_or_eq_of_le (hmon a ▸ hT a haT) with hl | he1
    · exact (hpos a (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨haT, hmon a ▸ hl⟩)) k).le
    · rw [hker a (hmon a ▸ he1) k]
  refine ⟨e, ζ, xn, he0, hζ1, ⟨ν, hζform⟩, hVI, hlt, fun k => ⟨fun i => b (.inl k) (some i),
    b (.inl k) none, by show laurentMonomial u _ = _; rw [hmon, mul_comm]⟩, fun i => ?_, hD none, hTd⟩
  obtain ⟨A, B, -, h⟩ := hD (some i)
  exact ⟨A, B, h⟩

section
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

theorem isMonomialInCompletion_inv (R : Subring Ω) {r : ℕ} {x : Fin r → Ω} {f : Ω} (hf : IsMonomialInCompletion w R x f) :
    IsMonomialInCompletion w R x f⁻¹ := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hf
  refine ⟨e⁻¹, hei, inv_ne_zero he0, by rwa [inv_inv], -a, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem isMonomialInCompletion_zpow (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω)
    (hx0 : ∀ i, x i ≠ 0) {f : Ω} (hf : IsMonomialInCompletion w R x f) (n : ℤ) : IsMonomialInCompletion w R x (f ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isMonomialInCompletion_pow R hw x hx0 hf m
  · rw [zpow_neg, zpow_natCast]; exact isMonomialInCompletion_inv R (isMonomialInCompletion_pow R hw x hx0 hf m)

theorem isMonomialInCompletion_prod (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω)
    (hx0 : ∀ i, x i ≠ 0) {ι : Type*} (s : Finset ι) (g : ι → Ω) (h : ∀ i ∈ s, IsMonomialInCompletion w R x (g i)) :
    IsMonomialInCompletion w R x (∏ i ∈ s, g i) :=
  Finset.prod_induction _ _ (fun _ _ => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.isMonomialInCompletion_mul R hw x hx0) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.isMonomialInCompletion_one R hw x) h

theorem isMonomialInCompletion_coord (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (k : Fin r) :
    IsMonomialInCompletion w R x (x k) := by
  classical
  refine ⟨1, mem_adicCompletion_of_mem w R R.one_mem, one_ne_zero, by rw [inv_one]; exact mem_adicCompletion_of_mem w R R.one_mem,
    Pi.single k 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem zpow_mem_of_mem_of_inv_mem (R : Subring Ω) {z : Ω} (hz : z ∈ R) (hzi : z⁻¹ ∈ R) (n : ℤ) : z ^ n ∈ R := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact R.pow_mem hz m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact R.pow_mem hzi m

theorem isMonomialInCompletion_of_toric_boundary (R R' : Subring Ω) (hw' : ∀ y : R', w (y : Ω) ≤ 1) (hRR : adicCompletion w R ⊆ adicCompletion w R')
    {r r' : ℕ} (x : Fin r → Ω) (x' : Fin r' → Ω) (hx'0 : ∀ k, x' k ≠ 0) (ζ : Ω) (hζ : ζ ∈ R') (hζ0 : ζ ≠ 0)
    (hζi : ζ⁻¹ ∈ R') (hx : ∀ i, ∃ (A : Fin r' → ℕ) (B : ℤ), x i = (∏ k, x' k ^ A k) * ζ ^ B)
    {f : Ω} (hf : IsMonomialInCompletion w R x f) : IsMonomialInCompletion w R' x' f := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hf
  have hζu : ∀ B : ℤ, IsMonomialInCompletion w R' x' (ζ ^ B) := fun B =>
    isMonomialInCompletion_of_inv_mem R' hw' x' (zpow_mem_of_mem_of_inv_mem R' hζ hζi B) (zpow_ne_zero _ hζ0)
      (by rw [← zpow_neg]; exact zpow_mem_of_mem_of_inv_mem R' hζ hζi _)
  have hxi : ∀ i, IsMonomialInCompletion w R' x' (x i) := by
    intro i
    obtain ⟨A, B, h⟩ := hx i
    rw [h]
    refine Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.isMonomialInCompletion_mul R' hw' x' hx'0 (isMonomialInCompletion_prod R' hw' x' hx'0 _ _ fun k _ => ?_) (hζu B)
    exact isMonomialInCompletion_pow R' hw' x' hx'0 (isMonomialInCompletion_coord R' hw' x' k) _
  refine Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.isMonomialInCompletion_mul R' hw' x' hx'0 ⟨e, hRR he, he0, hRR hei, 0, by simp⟩
    (isMonomialInCompletion_prod R' hw' x' hx'0 _ _ fun i _ => isMonomialInCompletion_zpow R' hw' x' hx'0 (hxi i) _)

end

section
variable {κ : Subfield Ω}

theorem rationalRank_mono {K₁ K₂ : IntermediateField κ Ω} (h : K₁ ≤ K₂)
    (hb : BddAbove {m | ∃ x : Fin m → K₂, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K₂) x}) :
    Desingularization.rationalRank (Desingularization.restrict w K₁) ≤ Desingularization.rationalRank (Desingularization.restrict w K₂) := by
  have hmap : ∀ m, ∀ x : Fin m → K₁, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K₁) x →
      Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K₂) (fun i => (⟨(x i : Ω), h (x i).2⟩ : K₂)) := by
    intro m x hx
    rw [Desingularization.LogResolution.LocalMonomialization.multiplicativelyIndependentValues_restrict_iff] at hx ⊢
    exact hx
  have hb1 : BddAbove {m | ∃ x : Fin m → K₁, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K₁) x} := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun m ⟨x, hx⟩ => hB ⟨_, hmap m x hx⟩⟩
  obtain ⟨x, hx⟩ := Desingularization.LocalUniformization.exists_multiplicativelyIndependentValues_rationalRank (Desingularization.restrict w K₁) hb1
  exact le_csSup hb ⟨_, hmap _ x hx⟩

theorem residueTrdeg_mono {K₁ K₂ : IntermediateField κ Ω} (h : K₁ ≤ K₂)
    (hb : BddAbove {m | ∃ W : Fin m → K₂, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w K₂) W}) :
    Desingularization.residueTrdeg κ (Desingularization.restrict w K₁) ≤ Desingularization.residueTrdeg κ (Desingularization.restrict w K₂) := by
  have hmap : ∀ m, ∀ W : Fin m → K₁, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w K₁) W →
      Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w K₂) (fun i => (⟨(W i : Ω), h (W i).2⟩ : K₂)) := by
    intro m W hW
    rw [Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_restrict_iff] at hW ⊢
    exact hW
  have hb1 : BddAbove {m | ∃ W : Fin m → K₁, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w K₁) W} := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun m ⟨W, hW⟩ => hB ⟨_, hmap m W hW⟩⟩
  by_cases hne : ({m | ∃ W : Fin m → K₁, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w K₁) W} : Set ℕ).Nonempty
  · obtain ⟨W, hW⟩ := Nat.sSup_mem hne hb1
    exact le_csSup hb ⟨_, hmap _ W hW⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold Desingularization.residueTrdeg
    rw [hne, csSup_empty]; exact Nat.zero_le _

end

section
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

theorem exists_valuationHasSum_binomial_coeff (hc : ThickLocalUniformization.IsCompleteValuation w) (Ψ : ℕ → Ω) (hΨ1 : ∀ j, w (Ψ j) ≤ 1) (c : Ω) (hc1 : w c < 1) (k : ℕ) :
    ∃ φ : Ω, ValuationHasSum w (fun j => Ψ j * ((j.choose k : ℕ) : Ω) * c ^ (j - k)) φ := by
  refine exists_valuationHasSum_of_tendsto_zero w hc fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
  refine ⟨N + k, fun n hn => ?_⟩
  rw [map_mul, map_mul, map_pow]
  have h1 : w c ^ (n - k) ≤ w c ^ N := pow_le_pow_right_of_le_one' hc1.le (by omega)
  calc w (Ψ n) * w ((n.choose k : ℕ) : Ω) * w c ^ (n - k) ≤ 1 * 1 * w c ^ N := by
        gcongr
        · exact hΨ1 n
        · exact valuation_natCast_le_one w _
    _ < ε := by rw [one_mul, one_mul]; exact hN

theorem valuationHasSum_binomial_reexpansion (hc : ThickLocalUniformization.IsCompleteValuation w) (Ψ : ℕ → Ω) (hΨ1 : ∀ j, w (Ψ j) ≤ 1) (c U₀ ψ : Ω) (hc1 : w c < 1)
    (hU1 : w U₀ < 1) (hψ : ValuationHasSum w (fun j => Ψ j * (c + U₀) ^ j) ψ) (φ : ℕ → Ω)
    (hφ : ∀ k, ValuationHasSum w (fun j => Ψ j * ((j.choose k : ℕ) : Ω) * c ^ (j - k)) (φ k)) :
    ValuationHasSum w (fun k => φ k * U₀ ^ k) ψ := by
  set ρ := max (w c) (w U₀) with hρ
  have hρ1 : ρ < 1 := max_lt hc1 hU1
  have hφ1 : ∀ k, w (φ k) ≤ 1 := fun k => valuation_le_of_valuationHasSum w (hφ k) fun j => by
    rw [map_mul, map_mul, map_pow]
    calc w (Ψ j) * w ((j.choose k : ℕ) : Ω) * w c ^ (j - k) ≤ 1 * 1 * 1 := by
          gcongr
          · exact hΨ1 j
          · exact valuation_natCast_le_one w _
          · exact pow_le_one₀ zero_le hc1.le
      _ = 1 := by ring
  obtain ⟨s, hs⟩ := exists_valuationHasSum_of_tendsto_zero w hc (a := fun k => φ k * U₀ ^ k) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hU1
    refine ⟨N, fun n hn => ?_⟩
    rw [map_mul, map_pow]
    have h1 : w U₀ ^ n ≤ w U₀ ^ N := pow_le_pow_right_of_le_one' hU1.le hn
    calc w (φ n) * w U₀ ^ n ≤ 1 * w U₀ ^ N := by
          gcongr
          exact hφ1 n
      _ < ε := by rw [one_mul]; exact hN
  have hC : ∀ k, ValuationHasSum w (fun i => Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * U₀ ^ k) (φ k * U₀ ^ k) :=
    fun k => by
      have h := valuationHasSum_mul_left w (U₀ ^ k) (hφ k)
      rw [mul_comm (U₀ ^ k) (φ k)] at h
      exact valuationHasSum_congr w (fun i => by ring) h
  have hrow := valuationHasSum_triangular_rows w hρ1 (fun i k => Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * U₀ ^ k)
    (fun i k hik => by simp [Nat.choose_eq_zero_of_lt hik])
    (fun i k => by
      by_cases hik : k ≤ i
      · have h4 : w c ^ (i - k) ≤ ρ ^ (i - k) := pow_le_pow_left₀ zero_le (le_max_left _ _) _
        have h5 : w U₀ ^ k ≤ ρ ^ k := pow_le_pow_left₀ zero_le (le_max_right _ _) _
        simp only [map_mul, map_pow]
        calc w (Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w U₀ ^ k
            ≤ 1 * 1 * ρ ^ (i - k) * ρ ^ k := by
              gcongr
              · exact hΨ1 i
              · exact valuation_natCast_le_one w _
          _ = ρ ^ i := by rw [one_mul, one_mul, ← pow_add, Nat.sub_add_cancel hik]
      · simp [Nat.choose_eq_zero_of_lt (not_le.1 hik)])
    _ hC hs
  have hrow' : ValuationHasSum w (fun i => Ψ i * (c + U₀) ^ i) s := by
    refine valuationHasSum_congr w (fun i => ?_) hrow
    show ∑ k ∈ Finset.range (i + 1), Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * U₀ ^ k = Ψ i * (c + U₀) ^ i
    rw [show c + U₀ = U₀ + c by ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rwa [valuationHasSum_unique w hrow' hψ] at hs

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricMonomialCompletion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricMonomialCompletion
open Desingularization.LogResolution.LocalMonomialization

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

section
variable {k : Type u} [Field k] [Algebra k Ω] {L : IntermediateField k Ω}

theorem restrict_apply_coe (z : L) : Desingularization.restrict w L z = w (z : Ω) := rfl

theorem exists_pow_eq_prod_zpow_of_rationalRank_eq {r : ℕ} (hA : BddAbove {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x})
    (hr : r = Desingularization.rationalRank (Desingularization.restrict w L)) (x : Fin r → Ω) (hxL : ∀ i, x i ∈ L) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (z : Ω) (hzL : z ∈ L) (hz : z ≠ 0) :
    ∃ (n : ℕ) (a : Fin r → ℤ), 0 < n ∧ w z ^ n = ∏ i, w (x i) ^ a i := by
  by_contra hne
  push Not at hne
  let y : Fin (r + 1) → L := Fin.snoc (fun i => (⟨x i, hxL i⟩ : L)) ⟨z, hzL⟩
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => by simpa using hx.1 i
  have hzw : w z ≠ 0 := by simpa using hz
  have hy : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) y := by
    refine ⟨fun i => ?_, fun a ha => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [y, Fin.snoc_last]; intro h; exact hz (congrArg Subtype.val h)
      · simp only [y, Fin.snoc_castSucc]; intro h; exact hx.1 j (congrArg Subtype.val h)
    · rw [Fin.prod_univ_castSucc] at ha
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last, restrict_apply_coe] at ha
      set Q := ∏ i : Fin r, w (x i) ^ a (Fin.castSucc i) with hQ
      have hQ0 : Q ≠ 0 := by
        rw [hQ, Finset.prod_ne_zero_iff]; intro i _; exact zpow_ne_zero _ (hxw i)
      rcases lt_trichotomy (a (Fin.last r)) 0 with hm | hm | hm
      · exfalso
        have e1 : w z ^ (-(a (Fin.last r))) = Q := by
          rw [zpow_neg]; exact (eq_inv_of_mul_eq_one_left ha).symm
        have e2 : w z ^ (-(a (Fin.last r))).toNat = ∏ i, w (x i) ^ a (Fin.castSucc i) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), e1]
        exact hne _ _ (by omega) e2
      · have hQ1 : Q = 1 := by rw [hm, zpow_zero, mul_one] at ha; exact ha
        have h0 := hx.2 _ hQ1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hm
        · exact congrFun h0 j
      · exfalso
        have e1 : w z ^ (a (Fin.last r)) = ∏ i, w (x i) ^ (-(a (Fin.castSucc i))) := by
          simp only [zpow_neg, Finset.prod_inv_distrib]
          rw [← hQ]; exact eq_inv_of_mul_eq_one_right ha
        have e2 : w z ^ (a (Fin.last r)).toNat = ∏ i, w (x i) ^ (-(a (Fin.castSucc i))) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), e1]
        exact hne _ _ (by omega) e2
  have : r + 1 ≤ Desingularization.rationalRank (Desingularization.restrict w L) := le_csSup hA ⟨y, hy⟩
  omega

end

theorem isAlgebraic_zpow {K : Type*} [Field K] [Algebra K Ω] {x : Ω} (hx : IsAlgebraic K x) (n : ℤ) :
    IsAlgebraic K (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact (hx.isIntegral.pow m).isAlgebraic
  · rw [zpow_neg, zpow_natCast, IsAlgebraic.inv_iff]; exact (hx.isIntegral.pow m).isAlgebraic

theorem isAlgebraic_prod {K : Type*} [Field K] [Algebra K Ω] {ι : Type*} (s : Finset ι) (g : ι → Ω)
    (h : ∀ i ∈ s, IsAlgebraic K (g i)) : IsAlgebraic K (∏ i ∈ s, g i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (isAlgebraic_one) h

variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

theorem false_of_potential_eq_zero_of_valuationHasSum_zero {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hpot : σ.potential = 0) (z : Ω) (hz1 : w (σ.U - z) < infDist w σ.U σ.l)
    (hzero : ValuationHasSum w (fun j => σ.Ψ j * z ^ j) 0) : False := by
  have hdle : infDist w σ.U σ.l ≤ w σ.U := by
    have := ciInf_le (f := fun c : ((σ.l : IntermediateField σ.κ Ω) : Set Ω) => w (σ.U - c))
      (OrderBot.bddBelow _) ⟨0, σ.l.zero_mem⟩
    simpa [infDist] using this
  have hreg : InPotentialRegion w (σ.l : Set Ω) σ.U z := by
    refine ⟨?_, fun c hc => hz1.trans_le ?_⟩
    · have e : z = σ.U - (σ.U - z) := by ring
      rw [e]; exact (w.map_sub _ _).trans_lt (max_lt σ.hU ((hz1.trans_le hdle).trans σ.hU))
    · have := ciInf_le (f := fun c : ((σ.l : IntermediateField σ.κ Ω) : Set Ω) => w (σ.U - c))
        (OrderBot.bddBelow _) ⟨c, hc⟩
      simpa [infDist] using this
  have hzo : IsZeroOfOrderAtLeast w σ.Ψ z 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact AdicExpansion.valuationHasSum_congr w (fun j => by simp) hzero
  have h1 : ((1 : ℕ) : ℕ∞) ≤ σ.potential := by
    show _ ≤ potential w (σ.l : Set Ω) σ.U σ.Ψ
    unfold potential
    refine le_iSup_of_le ({z} : Finset Ω) (le_iSup_of_le (fun _ => 1) (le_iSup_of_le ?_ ?_))
    · intro z' hz'; rw [Finset.mem_singleton.1 hz']; exact ⟨hreg, hzo⟩
    · simp
  rw [hpot] at h1; exact absurd h1 (by norm_num)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricMonomialCompletion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ToricMonomialCompletion Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions

variable (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 4000000 in
theorem toric_case_conclusion : ConclusionOfToricCase.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ0 hE K hK σ hpot hIsRamifiedCase
  classical
  obtain ⟨c₁, hc₁l, hc₁d, hc₁o⟩ := hIsRamifiedCase
  have hdle : infDist w σ.U σ.l ≤ w σ.U := by
    have := ciInf_le (f := fun c : ((σ.l : IntermediateField σ.κ Ω) : Set Ω) => w (σ.U - c))
      (OrderBot.bddBelow _) ⟨0, σ.l.zero_mem⟩
    simpa [infDist] using this
  set c : Ω := if w σ.U = infDist w σ.U σ.l then 0 else c₁ with hcdef
  have hcl : c ∈ σ.l := by
    rw [hcdef]; split_ifs
    · exact σ.l.zero_mem
    · exact hc₁l
  have hcd : w (σ.U - c) = infDist w σ.U σ.l := by
    rw [hcdef]; split_ifs with h
    · simpa using h
    · exact hc₁d
  have hco : ∀ g ∈ σ.l, w (σ.U - c) ≠ w g := by rw [hcd, ← hc₁d]; exact hc₁o
  have hcc : c ≠ 0 → w (σ.U - c) < w c := by
    intro hc0
    rw [hcdef] at hc0 ⊢
    split_ifs at hc0 ⊢ with h
    · exact absurd rfl hc0
    · have hlt : w (σ.U - c₁) < w σ.U := by rw [hc₁d]; exact lt_of_le_of_ne hdle (Ne.symm h)
      have hwc : w c₁ = w σ.U := by
        have h2 : c₁ = σ.U + (-(σ.U - c₁)) := by ring
        rw [h2, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
      rw [hwc]; exact hlt
  have hU0 : σ.U - c ≠ 0 := by
    intro h0; apply hco 0 σ.l.zero_mem; rw [h0]
  have hU1 : w (σ.U - c) < 1 := (hcd.le.trans hdle).trans_lt σ.hU
  have hwc1 : w c < 1 := by
    have h2 : c = σ.U + (-(σ.U - c)) := by ring
    rw [h2]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt σ.hU ?_)
    rw [Valuation.map_neg]; exact hU1
  set U₀ : Ω := σ.U - c with hU₀
  have htr : Algebra.trdeg σ.κ σ.l = n := by
    have := σ.trdeg
    rw [Nat.cast_add, Nat.cast_one] at this
    exact Cardinal.add_one_inj.1 this
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w σ.l) := hE σ.κ σ.ffin σ.l (Desingularization.restrict w σ.l) σ.vff σ.thick htr
  obtain ⟨Sp₀, hR30, hGc0, -⟩ := existsRefinedChartWithMonomials p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch {c} ∅
    (by simpa using ⟨hcl, hwc1.le⟩) (by simp)
  have hcS0 : c ∈ Sp₀.ambientSubring := hGc0 c (Finset.mem_singleton_self c)
  obtain ⟨hw0, hN0⟩ := DominatedCompletion.isNoetherianRing_completionSubring hc Sp₀
  let completionRing := AdicCompletionMembership.completionSubring w Sp₀.ambientSubring hw0
  have hle0 : σ.ch.ambientSubring ≤ Sp₀.ambientSubring := fun x hx => Subalgebra.map_mono hR30.1.1 hx
  have hΨ0 : ∀ j, σ.Ψ j ∈ adicCompletion w Sp₀.ambientSubring := fun j => ClosedBallIdeal.adicCompletion_mono w hle0 (σ.hΨ j)
  have hΨ1 : ∀ j, w (σ.Ψ j) ≤ 1 := fun j => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w Sp₀.ambientSubring hw0 (hΨ0 j)
  choose φ hφ using exists_valuationHasSum_binomial_coeff hc σ.Ψ hΨ1 c hwc1
  obtain ⟨hL0', hN0', hprop0, hinj00⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick Sp₀
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff Sp₀)
  have hinj0 : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : Sp₀.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : Sp₀.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj00 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop0 x).2.1 hx)
  have hcA0 : c ∈ adicCompletion w Sp₀.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem w _ hcS0
  have hφA : ∀ k, φ k ∈ adicCompletion w Sp₀.ambientSubring := fun k => AdicExpansion.mem_adicCompletion_of_valuationHasSum w Sp₀.ambientSubring hw0 hinj0 (fun i =>
    completionRing.mul_mem (completionRing.mul_mem (hΨ0 i) (natCast_mem completionRing _)) (completionRing.pow_mem hcA0 _)) (hφ k)
  have hψU : ValuationHasSum w (fun j => σ.Ψ j * (c + U₀) ^ j) ψ := by
    have : c + U₀ = σ.U := by rw [hU₀]; ring
    rw [this]; exact σ.hψ
  have hexp := valuationHasSum_binomial_reexpansion hc σ.Ψ hΨ1 c U₀ ψ hwc1 hU1 hψU φ hφ
  obtain ⟨N, hgen⟩ := DominatedCompletion.exists_eq_sum_mul_of_isNoetherianRing (fun k => (⟨φ k, hφA k⟩ : completionRing))
  have hgenΩ : ∀ k, ∃ g : Fin (N + 1) → Ω, (∀ j, g j ∈ adicCompletion w Sp₀.ambientSubring) ∧ φ k = ∑ j, g j * φ (j : ℕ) := by
    intro k
    obtain ⟨g, hg⟩ := hgen k
    refine ⟨fun j => (g j : Ω), fun j => (g j).2, ?_⟩
    have := congrArg (fun z : completionRing => (z : Ω)) hg
    simpa using this
  let J : Finset ℕ := (Finset.range (N + 1)).filter (fun j => φ j ≠ 0)
  have hJ0 : ∀ j : Fin (N + 1), (j : ℕ) ∉ J → φ j = 0 := by
    intro j hj
    by_contra h0
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, h0⟩)
  have hJne : J.Nonempty := by
    by_contra hJ
    rw [Finset.not_nonempty_iff_eq_empty] at hJ
    apply hψ0
    have hall : ∀ k, φ k = 0 := fun k => by
      obtain ⟨g, -, hg⟩ := hgenΩ k
      rw [hg]
      exact Finset.sum_eq_zero fun j _ => by rw [hJ0 j (by rw [hJ]; exact Finset.notMem_empty _), mul_zero]
    have h0 : ValuationHasSum w (fun k => φ k * U₀ ^ k) 0 :=
      AdicExpansion.valuationHasSum_congr w (fun k => by rw [hall k, zero_mul]) (WeierstrassPreparation.valuationHasSum_zero w)
    exact WeierstrassPreparation.valuationHasSum_unique w hexp h0
  obtain ⟨Sp₁, hR31, hS0S1, -, hMl, hMh⟩ := existsRefiningChartMonomial p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization
    σ.ch Sp₀ ∅ (if c = 0 then ∅ else {c}) (J.image φ) hR30 (by simp) (by
      intro m hm
      split_ifs at hm with h0
      · simp at hm
      · rw [Finset.mem_singleton.1 hm]; exact ⟨hcl, h0⟩) (by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      exact ⟨hφA j, (Finset.mem_filter.1 hj).2⟩)
  have hcS1 : c ∈ Sp₁.ambientSubring := hS0S1 hcS0
  have hle01 : Sp₀.ambientSubring ≤ Sp₁.ambientSubring := fun x hx => hS0S1 hx
  have hle1 : σ.ch.ambientSubring ≤ Sp₁.ambientSubring := fun x hx => Subalgebra.map_mono hR31.1.1 hx
  set x : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω := Sp₁.boundary p w with hxdef
  have hx0 : ∀ i, x i ≠ 0 := (multiplicativelyIndependentValues_boundary Sp₁).1
  have hmono : ∀ j, ∃ (e : Ω) (a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ), j ∈ J →
      e ∈ adicCompletion w Sp₁.ambientSubring ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w Sp₁.ambientSubring ∧ φ j = e * ∏ i, x i ^ a i := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨e, he, he0, hei, a, ha⟩ := hMh (φ j) (Finset.mem_image.2 ⟨j, hj, rfl⟩)
      exact ⟨e, a, fun _ => ⟨he, he0, hei, ha⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose e a he using hmono
  obtain ⟨ec, γ, hcm⟩ : ∃ (ec : Ω) (γ : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ), c ≠ 0 →
      ec ∈ adicCompletion w Sp₁.ambientSubring ∧ ec ≠ 0 ∧ ec⁻¹ ∈ adicCompletion w Sp₁.ambientSubring ∧ c = ec * ∏ i, x i ^ γ i := by
    by_cases h0 : c = 0
    · exact ⟨1, 0, fun h => absurd h0 h⟩
    · obtain ⟨ec, hec, hec0, heci, γ, hγ⟩ := StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart Sp₁ le_rfl (hMl c (by rw [if_neg h0]; simp))
      exact ⟨ec, γ, fun _ => ⟨hec, hec0, heci, hγ⟩⟩
  have hw1 : ∀ y : Sp₁.ambientSubring, w (y : Ω) ≤ 1 := valuation_ambientSubring_le_one Sp₁
  have hunitval : ∀ y : Ω, y ≠ 0 → y ∈ adicCompletion w Sp₁.ambientSubring → y⁻¹ ∈ adicCompletion w Sp₁.ambientSubring → w y = 1 := by
    intro y hy0 hy hyi
    have h1 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w Sp₁.ambientSubring hw1 hy
    have h2 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w Sp₁.ambientSubring hw1 hyi
    rw [map_inv₀] at h2
    have hpos : 0 < w y := by rw [pos_iff_ne_zero, ne_eq, map_eq_zero]; exact hy0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)
  obtain ⟨j0, hj0, hmax⟩ := J.exists_max_image (fun j => w (φ j) * w U₀ ^ j) hJne
  have hφj0 : φ j0 ≠ 0 := (Finset.mem_filter.1 hj0).2
  set M : Ω := φ j0 * U₀ ^ j0 with hMdef
  have hM0 : M ≠ 0 := mul_ne_zero hφj0 (pow_ne_zero _ hU0)
  have hP : ∀ b d : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ,
      ∏ i, x i ^ (b i - d i) = (∏ i, x i ^ b i) / ∏ i, x i ^ d i := fun b d => by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (hx0 i) _ _
  have hPne : ∀ b : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, ∏ i, x i ^ b i ≠ 0 := fun b =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  let tJ : ℕ → Option (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) → ℤ := fun j o =>
    Option.elim o ((j : ℤ) - j0) (fun i => a j i - a j0 i)
  have htJ : ∀ j ∈ J, M⁻¹ * (φ j * U₀ ^ j) =
      (e j * (e j0)⁻¹) * (U₀ ^ tJ j none * ∏ i, x i ^ tJ j (some i)) := by
    intro j hj
    have he0 := (he j0 hj0).2.1
    simp only [tJ, Option.elim_none, Option.elim_some]
    rw [zpow_sub₀ hU0, zpow_natCast, zpow_natCast, hP, hMdef, (he j hj).2.2.2, (he j0 hj0).2.2.2]
    have := hPne (a j0)
    field_simp
  have hwtJ : ∀ j ∈ J, w (U₀ ^ tJ j none * ∏ i, x i ^ tJ j (some i)) ≤ 1 := by
    intro j hj
    have h1 : w (e j * (e j0)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, hunitval _ (he j hj).2.1 (he j hj).1 (he j hj).2.2.1,
        hunitval _ (he j0 hj0).2.1 (he j0 hj0).1 (he j0 hj0).2.2.1, inv_one, one_mul]
    have h2 : w (M⁻¹ * (φ j * U₀ ^ j)) ≤ 1 := by
      rw [map_mul, map_inv₀, hMdef, map_mul, map_mul, map_pow, map_pow]
      have hpos : 0 < w (φ j0) * w U₀ ^ j0 := by
        rw [← map_pow, ← map_mul, pos_iff_ne_zero, ne_eq, map_eq_zero]; exact hM0
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hmax j hj
    rw [htJ j hj, map_mul, h1, one_mul] at h2
    exact h2
  let tc : Option (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) → ℤ := fun o => Option.elim o 1 (fun i => -γ i)
  have htc : c ≠ 0 → U₀ ^ tc none * ∏ i, x i ^ tc (some i) = ec * (U₀ / c) := by
    intro h0
    obtain ⟨-, hec0, -, hγ⟩ := hcm h0
    simp only [tc, Option.elim_none, Option.elim_some, zpow_one]
    rw [hγ]
    have : ∏ i, x i ^ (-γ i) = (∏ i, x i ^ γ i)⁻¹ := by
      rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_neg _ _
    rw [this]
    have := hPne γ
    field_simp
  have hwtc : c ≠ 0 → w (U₀ ^ tc none * ∏ i, x i ^ tc (some i)) ≤ 1 := by
    intro h0
    obtain ⟨hec, hec0, heci, -⟩ := hcm h0
    rw [htc h0, map_mul, hunitval _ hec0 hec heci, one_mul, map_div₀]
    have hpos : 0 < w c := by rw [pos_iff_ne_zero, ne_eq, map_eq_zero]; exact h0
    exact (div_le_one hpos).2 (hcc h0).le
  let T : Finset (Option (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) → ℤ) := J.image tJ ∪ (if c = 0 then ∅ else {tc})
  have hT : ∀ t ∈ T, w (U₀ ^ t none * ∏ i, x i ^ t (some i)) ≤ 1 := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht; exact hwtJ j hj
    · split_ifs at ht with h0
      · simp at ht
      · rw [Finset.mem_singleton.1 ht]; exact hwtc h0
  set L : IntermediateField σ.κ Ω := σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} with hLdef
  have hvffL : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w L) := GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hbddL := ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card σ.κ L hvffL
  have hbddRL := ExchangeFieldConditions.bddAbove_algebraicIndependentResidues_card σ.κ L hvffL
  have hlL : σ.l ≤ L := le_sup_left
  have hUL : σ.U ∈ L := (le_sup_right : IntermediateField.adjoin σ.κ {σ.U} ≤ L)
    (IntermediateField.mem_adjoin_simple_self σ.κ σ.U)
  have hU₀L : U₀ ∈ L := L.sub_mem hUL (hlL hcl)
  have hxl : ∀ i, x i ∈ σ.l := fun i => ((Sp₁.x i : Sp₁.S) : σ.l).2
  obtain ⟨nq, aq, hnq, hq'⟩ := exists_pow_eq_prod_zpow_of_rationalRank_eq hbddL (σ.rr.trans σ.rrU.symm) x (fun i => hlL (hxl i))
    (multiplicativelyIndependentValues_boundary Sp₁) U₀ hU₀L hU0
  have hq : ∃ (nq : ℕ) (m : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ), 0 < nq ∧ w U₀ ^ nq = w (∏ i, x i ^ m i) :=
    ⟨nq, aq, hnq, by rw [hq', map_prod]; exact Finset.prod_congr rfl fun i _ => (map_zpow₀ w _ _).symm⟩
  obtain ⟨ee, ζ, xn, hee, hζ1, ⟨ν, hζ⟩, hVI, hlt1, hxn, hbdx, ⟨completionRing, B0, hA0, hU0eq⟩, hTd⟩ :=
    exists_monomial_coords_of_rational_dependence x U₀ (multiplicativelyIndependentValues_boundary Sp₁) (valuation_boundary_lt_one Sp₁) hU0 hU1 hq T hT
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
  have hxνl : ∏ i, x i ^ ν i ∈ σ.l := prod_mem fun i _ => zpow_mem (hxl i) _
  have hUe : U₀ ^ ee = ζ * ∏ i, x i ^ ν i := by rw [hζ]; field_simp [hPne ν]
  have hζL : ζ ∈ L := by rw [hζ]; exact div_mem (pow_mem hU₀L ee) (hlL hxνl)
  have hζtr : Transcendental σ.l ζ := by
    intro hal
    apply σ.Utr
    have hUea : IsAlgebraic σ.l (U₀ ^ ee) := by
      rw [hUe]; exact hal.mul (isAlgebraic_algebraMap (⟨_, hxνl⟩ : σ.l))
    have hU0a : IsAlgebraic σ.l U₀ := IsAlgebraic.of_pow hee hUea
    have e1 : σ.U = U₀ + c := by rw [hU₀]; ring
    rw [e1]; exact hU0a.add (isAlgebraic_algebraMap (⟨c, hcl⟩ : σ.l))
  set l' : IntermediateField σ.κ Ω := σ.l ⊔ IntermediateField.adjoin σ.κ {ζ} with hl'def
  have hvffl' : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w l') := GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l ζ σ.vff
  have hl'L : l' ≤ L := sup_le hlL (IntermediateField.adjoin_simple_le_iff.2 hζL)
  have hrζ : Desingularization.rationalRank (Desingularization.restrict w l') = Desingularization.rationalRank (Desingularization.restrict w σ.l) :=
    le_antisymm ((rationalRank_mono hl'L hbddL).trans (σ.rrU.trans σ.rr.symm).le)
      (rationalRank_mono le_sup_left (ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card σ.κ l' hvffl'))
  have hdζ : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w l') = Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) :=
    le_antisymm ((residueTrdeg_mono hl'L hbddRL).trans (σ.ddU.trans σ.dd.symm).le)
      (residueTrdeg_mono le_sup_left (ExchangeFieldConditions.bddAbove_algebraicIndependentResidues_card σ.κ l' hvffl'))
  have hmonζ := thickUniformizationState_exists_monic_valuation_lt_one σ Sp₁ ζ hζL hζ1.le
  obtain ⟨C₁, hSpC₁, hζC₁', hbdC₁, hunitC₁, hclosC₁⟩ := localizedPolynomialChart (p := p) Ω w σ.κ σ.l Sp₁ ζ 0 1 σ.ffin
    hζtr Sp₁.ambientSubring.zero_mem Sp₁.ambientSubring.one_mem one_ne_zero (by rw [sub_zero, map_one]; exact hζ1.le)
    (by simpa using hmonζ) hrζ hdζ
  have hζC₁ : ζ ∈ C₁.ambientSubring := by simpa using hζC₁'
  have hζiC₁ : ζ⁻¹ ∈ C₁.ambientSubring := hunitC₁ ζ hζC₁ hζ1
  let xn' : Fin (Desingularization.rationalRank (Desingularization.restrict w l')) → Ω := fun k => xn (Fin.cast hrζ k)
  have hxn'eq : ∀ k, xn k = xn' (Fin.cast hrζ.symm k) := fun k => by simp [xn']
  have hxnL : ∀ k, xn k ∈ L := by
    intro k
    obtain ⟨b, d, hk⟩ := hxn k
    rw [hk]
    exact mul_mem (prod_mem fun i _ => zpow_mem (hlL (hxl i)) _) (zpow_mem hU₀L _)
  have hU₀alg : IsAlgebraic l' U₀ := by
    have hζl' : ζ ∈ l' := (le_sup_right : IntermediateField.adjoin σ.κ {ζ} ≤ l')
      (IntermediateField.mem_adjoin_simple_self σ.κ ζ)
    have hm : U₀ ^ ee ∈ l' := by
      rw [hUe]; exact mul_mem hζl' ((le_sup_left : σ.l ≤ l') hxνl)
    exact IsAlgebraic.of_pow hee (isAlgebraic_algebraMap (⟨_, hm⟩ : l'))
  have halg : ∀ k, IsAlgebraic l' (xn' k) := by
    intro k
    obtain ⟨b, d, hk⟩ := hxn (Fin.cast hrζ k)
    show IsAlgebraic l' (xn (Fin.cast hrζ k))
    rw [hk]
    refine (isAlgebraic_prod _ _ fun i _ => isAlgebraic_zpow (isAlgebraic_algebraMap
      (⟨x i, (le_sup_left : σ.l ≤ l') (hxl i)⟩ : l')) _).mul (isAlgebraic_zpow hU₀alg _)
  have hLeq : L = l' ⊔ IntermediateField.adjoin σ.κ (Set.range xn') := by
    apply le_antisymm
    · refine sup_le ((le_sup_left : σ.l ≤ l').trans le_sup_left) ?_
      rw [IntermediateField.adjoin_simple_le_iff]
      have hζR : ζ ∈ l' ⊔ IntermediateField.adjoin σ.κ (Set.range xn') :=
        (le_sup_left : l' ≤ _) ((le_sup_right : IntermediateField.adjoin σ.κ {ζ} ≤ l')
          (IntermediateField.mem_adjoin_simple_self σ.κ ζ))
      have hxnR : ∀ k, xn k ∈ l' ⊔ IntermediateField.adjoin σ.κ (Set.range xn') := fun k =>
        (le_sup_right : IntermediateField.adjoin σ.κ (Set.range xn') ≤ _)
          (IntermediateField.subset_adjoin σ.κ _ ⟨Fin.cast hrζ.symm k, (hxn'eq k).symm⟩)
      have e1 : σ.U = U₀ + c := by rw [hU₀]; ring
      rw [e1, hU0eq]
      exact add_mem (mul_mem (prod_mem fun k _ => pow_mem (hxnR k) _) (zpow_mem hζR _))
        ((le_sup_left : l' ≤ _) ((le_sup_left : σ.l ≤ l') hcl))
    · refine sup_le hl'L ?_
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact hxnL _
  have hbd' : ∀ i, ∃ (u : Ω) (A : Fin (Desingularization.rationalRank (Desingularization.restrict w l')) → ℕ), u ∈ C₁.ambientSubring ∧ w u = 1 ∧
      C₁.boundary p w i = u * ∏ k, xn' k ^ A k := by
    intro i
    obtain ⟨A, B, hAB⟩ := hbdx (Fin.cast hrζ i)
    refine ⟨ζ ^ B, fun k => A (Fin.cast hrζ k), zpow_mem_of_mem_of_inv_mem C₁.ambientSubring hζC₁ hζiC₁ B,
      by rw [map_zpow₀, hζ1, one_zpow], ?_⟩
    rw [hbdC₁ i]
    show x (Fin.cast hrζ i) = _
    rw [hAB, mul_comm]
    congr 1
    exact (Fintype.prod_equiv (finCongr hrζ) _ _ (fun k => rfl)).symm
  have hr' : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w l') := (σ.rrU.trans σ.rr.symm).trans hrζ.symm
  have hd' : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w L) = Desingularization.residueTrdeg σ.κ (Desingularization.restrict w l') := (σ.ddU.trans σ.dd.symm).trans hdζ.symm
  obtain ⟨C, hC₁C, hbdC, hunitC, hclosC⟩ := existsToricExtensionChart (p := p) Ω w σ.κ l' L C₁ xn' σ.triv hl'L hLeq halg
    (ChartRefinement.ToricKrullDimension.multiplicativelyIndependentValues_comp_equiv (finCongr hrζ) hVI) (fun k => hlt1 _) hbd' hr' hd'
  have hwC : ∀ y : C.ambientSubring, w (y : Ω) ≤ 1 := valuation_ambientSubring_le_one C
  have hx0C : ∀ k, C.boundary p w k ≠ 0 := boundary_ne_zero C
  have hSp1C : (Sp₁.ambientSubring : Set Ω) ⊆ C.ambientSubring := fun z hz => hC₁C (hSpC₁ hz)
  have hζC : ζ ∈ C.ambientSubring := hC₁C hζC₁
  have hζiC : ζ⁻¹ ∈ C.ambientSubring := hC₁C hζiC₁
  have hxnCeq : ∀ k, xn k = C.boundary p w (Fin.cast (hr'.trans hrζ).symm k) := fun k => by
    rw [hbdC]; simp [xn']
  have hxnC : ∀ k, xn k ∈ C.ambientSubring := fun k => by rw [hxnCeq k]; exact val_mem_ambientSubring C (C.x _)
  have hxnMono : ∀ k, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (xn k) := fun k => by
    rw [hxnCeq k]; exact isMonomialInCompletion_coord C.ambientSubring hwC _ _
  have hζMono : ∀ B : ℤ, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (ζ ^ B) := fun B =>
    isMonomialInCompletion_of_inv_mem C.ambientSubring hwC (C.boundary p w) (zpow_mem_of_mem_of_inv_mem C.ambientSubring hζC hζiC B) (zpow_ne_zero _ hζ0)
      (by rw [← zpow_neg]; exact zpow_mem_of_mem_of_inv_mem C.ambientSubring hζC hζiC _)
  have hxT : ∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → ℕ) (B : ℤ), x i = (∏ k, C.boundary p w k ^ A k) * ζ ^ B := by
    intro i
    obtain ⟨A, B, h⟩ := hbdx i
    refine ⟨fun k => A (Fin.cast (hr'.trans hrζ) k), B, ?_⟩
    rw [h]
    congr 1
    refine Fintype.prod_equiv (finCongr (hr'.trans hrζ)).symm _ _ (fun k => ?_)
    rw [hxnCeq k]; simp
  have hhat1C : adicCompletion w Sp₁.ambientSubring ⊆ adicCompletion w C.ambientSubring := ClosedBallIdeal.adicCompletion_mono w (fun z hz => hSp1C hz)
  have monoC : ∀ f, IsMonomialInCompletion w Sp₁.ambientSubring x f → IsMonomialInCompletion w C.ambientSubring (C.boundary p w) f := fun f hf =>
    isMonomialInCompletion_of_toric_boundary Sp₁.ambientSubring C.ambientSubring hwC hhat1C x (C.boundary p w) hx0C ζ hζC hζ0 hζiC hxT hf
  have hU₀mono : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) U₀ := by
    rw [hU0eq]
    exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.isMonomialInCompletion_mul C.ambientSubring hwC _ hx0C (isMonomialInCompletion_prod C.ambientSubring hwC _ hx0C _ _ fun k _ =>
      isMonomialInCompletion_pow C.ambientSubring hwC _ hx0C (hxnMono k) _) (hζMono B0)
  have hU₀C : U₀ ∈ C.ambientSubring := by
    rw [hU0eq]
    exact mul_mem (prod_mem fun k _ => pow_mem (hxnC k) _) (zpow_mem_of_mem_of_inv_mem C.ambientSubring hζC hζiC _)
  have hUC : σ.U ∈ C.ambientSubring := by
    have e1 : σ.U = U₀ + c := by rw [hU₀]; ring
    rw [e1]; exact add_mem hU₀C (hSp1C hcS1)
  obtain ⟨hLC', hNC', hdomC, htopC⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ L σ.ffin hvffL σ.thickU C
    (chartCoordsArePBasis p Ω w σ.κ L σ.ffin hvffL C)
  have hII : Ideal.span {x : C.ambientSubring | w (x : Ω) < 1} = IsLocalRing.maximalIdeal C.ambientSubring := by
    apply le_antisymm
    · rw [Ideal.span_le]; intro x hx; exact (hdomC x).2.2 hx
    · intro x hx; exact Ideal.subset_span ((hdomC x).2.1 hx)
  have hinjC : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : C.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : C.ambientSubring | w (x : Ω) < 1}) ^ k := by
    rw [hII]; exact htopC
  let HC := AdicCompletionMembership.completionSubring w C.ambientSubring hwC
  have hhat0C : adicCompletion w Sp₀.ambientSubring ⊆ adicCompletion w C.ambientSubring := fun f hf => hhat1C (ClosedBallIdeal.adicCompletion_mono w hle01 hf)
  set t : ℕ → Ω := fun k => M⁻¹ * (φ k * U₀ ^ k) with htdef
  have htJC : ∀ j : Fin (N + 1), t j ∈ adicCompletion w C.ambientSubring := by
    intro j
    by_cases hj : (j : ℕ) ∈ J
    · show M⁻¹ * (φ j * U₀ ^ (j : ℕ)) ∈ adicCompletion w C.ambientSubring
      rw [htJ j hj]
      obtain ⟨Nn, Bn, hNB⟩ := hTd (tJ j) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, rfl⟩))
      rw [hNB]
      exact HC.mul_mem (HC.mul_mem (hhat1C (he j hj).1) (hhat1C (he j0 hj0).2.2.1))
        (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (mul_mem (prod_mem fun k _ => pow_mem (hxnC k) _) (zpow_mem_of_mem_of_inv_mem C.ambientSubring hζC hζiC _)))
    · show M⁻¹ * (φ j * U₀ ^ (j : ℕ)) ∈ adicCompletion w C.ambientSubring
      rw [hJ0 j hj, zero_mul, mul_zero]; exact HC.zero_mem
  have htC : ∀ k, t k ∈ adicCompletion w C.ambientSubring := by
    intro k
    by_cases hk : k ≤ N
    · exact htJC ⟨k, Nat.lt_succ_of_le hk⟩
    · obtain ⟨g, hg, hgk⟩ := hgenΩ k
      have e1 : t k = ∑ j : Fin (N + 1), g j * t j * U₀ ^ (k - j) := by
        simp only [htdef]
        rw [hgk, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjk : (j : ℕ) ≤ k := by have := j.2; omega
        rw [← pow_mul_pow_sub U₀ hjk]; ring
      rw [e1]
      exact HC.sum_mem fun j _ => HC.mul_mem (HC.mul_mem (hhat0C (hg j)) (htJC j))
        (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (pow_mem hU₀C _))
  set Φ : Ω := M⁻¹ * ψ with hΦdef
  have hΦs : ValuationHasSum w t Φ := AdicExpansion.valuationHasSum_mul_left w M⁻¹ hexp
  have hΦC : Φ ∈ adicCompletion w C.ambientSubring := AdicExpansion.mem_adicCompletion_of_valuationHasSum w C.ambientSubring hwC hinjC htC hΦs
  have hMpos : 0 < w M := by rw [pos_iff_ne_zero, ne_eq, map_eq_zero]; exact hM0
  have hΦ1 : w Φ = 1 := by
    refine le_antisymm (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w C.ambientSubring hwC hΦC) ?_
    by_contra hlt
    push Not at hlt
    have hψlt : w ψ < w M := by
      have : ψ = M * Φ := by rw [hΦdef]; field_simp
      rw [this, map_mul]; exact mul_lt_of_lt_one_right hMpos hlt
    have hbound : ∀ k, w (φ k) * w U₀ ^ k ≤ w M := by
      intro k
      have h1 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w C.ambientSubring hwC (htC k)
      simp only [htdef, map_mul, map_inv₀, map_pow] at h1
      rwa [inv_mul_le_iff₀ hMpos, mul_one] at h1
    obtain ⟨z, hz1, hz0⟩ := exists_zero_of_lt_gaussNorm Ω w hc σ.Ψ c U₀ ψ M φ hΨ1 hwc1 hU1 hψU hφ hbound
      ⟨j0, by rw [hMdef, map_mul, map_pow]⟩ hψlt
    refine false_of_potential_eq_zero_of_valuationHasSum_zero σ hpot z ?_ hz0
    have e1 : c + U₀ = σ.U := by rw [hU₀]; ring
    rw [e1, Valuation.map_sub_swap] at hz1
    rw [← hcd]; exact hz1
  have hMmono : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) M :=
    Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractions.isMonomialInCompletion_mul C.ambientSubring hwC _ hx0C (monoC _ ⟨e j0, (he j0 hj0).1, (he j0 hj0).2.1, (he j0 hj0).2.2.1, a j0,
      (he j0 hj0).2.2.2⟩) (isMonomialInCompletion_pow C.ambientSubring hwC _ hx0C hU₀mono _)
  have hunitC' : ∀ y : C.ambientSubring, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ C.ambientSubring := fun y hy => hunitC y y.2 hy
  have hψmono : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ψ := by
    have h := isMonomialInCompletion_mul_of_valuation_eq_one C.ambientSubring hwC hunitC' hMmono hΦC hΦ1
    have e1 : M * Φ = ψ := by rw [hΦdef]; field_simp
    rwa [e1] at h
  have hbdσ : ∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (σ.ch.boundary p w i) := fun i =>
    monoC _ (StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart Sp₁ le_rfl ⟨_, rfl, hR31.1.2.2 i⟩)
  have hyσ : ∀ k, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ((σ.ch.y k : σ.ch.S) : Ω) := fun k =>
    monoC _ (StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart Sp₁ le_rfl ⟨_, rfl, hR31.2 k⟩)
  set Cl := Subring.closure ((σ.ch.ambientSubring : Set Ω) ∪ {σ.U}) with hCl
  set TT := monomialFractions C.ambientSubring hwC (C.boundary p w) hx0C Cl with hTT
  have hmonoSp : ∀ g : σ.l, Desingularization.IsUnitTimesMonomial Sp₁.S Sp₁.x g → IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (g : Ω) := fun g hg =>
    monoC _ (StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart Sp₁ le_rfl ⟨g, rfl, hg⟩)
  have hS1T := closure_le_monomialFractions_of_isDenRefinement σ.ch Sp₁ hR31.1 C.ambientSubring hwC (C.boundary p w) hx0C hSp1C hunitC hmonoSp σ.U
  have hSpT : ∀ f ∈ Sp₁.ambientSubring, f ∈ TT := fun f hf => hS1T (Subring.subset_closure (Or.inl hf))
  have hUT : σ.U ∈ TT := hS1T (Subring.subset_closure (Or.inr rfl))
  have hU₀T : U₀ ∈ TT := TT.sub_mem hUT (hSpT c hcS1)
  have hinvT : ∀ y ∈ TT, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) y → y⁻¹ ∈ TT := fun y hy hym =>
    inv_mem_monomialFractions C.ambientSubring hwC (C.boundary p w) hx0C Cl hy hym
  have hxT' : ∀ i, x i ∈ TT := fun i => hSpT _ (val_mem_ambientSubring Sp₁ (Sp₁.x i))
  have hxMono : ∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (x i) := fun i => monoC _ (isMonomialInCompletion_coord Sp₁.ambientSubring hw1 x i)
  have hxzT : ∀ (i) (m : ℤ), x i ^ m ∈ TT := fun i m =>
    zpow_mem_of_mem_of_inv_mem TT (hxT' i) (hinvT _ (hxT' i) (hxMono i)) m
  have hU₀zT : ∀ m : ℤ, U₀ ^ m ∈ TT := zpow_mem_of_mem_of_inv_mem TT hU₀T (hinvT _ hU₀T hU₀mono)
  have hζT : ζ ∈ TT := by
    rw [hζ, div_eq_mul_inv]
    exact TT.mul_mem (TT.pow_mem hU₀T _) (hinvT _ (prod_mem fun i _ => hxzT i _)
      (isMonomialInCompletion_prod C.ambientSubring hwC _ hx0C _ _ fun i _ => isMonomialInCompletion_zpow C.ambientSubring hwC _ hx0C (hxMono i) _))
  have hxnT : ∀ k, xn k ∈ TT := by
    intro k
    obtain ⟨b, d, hk⟩ := hxn k
    rw [hk]
    exact TT.mul_mem (prod_mem fun i _ => hxzT i _) (hU₀zT _)
  have hC1T : ∀ f ∈ C₁.ambientSubring, f ∈ TT := by
    intro f hf
    obtain ⟨a', ha', e', he', hew', N', hm', rfl⟩ := hclosC₁ f hf
    have hcl1 : Subring.closure ((Sp₁.ambientSubring : Set Ω) ∪ {ζ}) ≤ TT :=
      Subring.closure_le.2 (Set.union_subset (fun z hz => hSpT z hz) (Set.singleton_subset_iff.2 hζT))
    have he'0 : e' ≠ 0 := fun h0 => by rw [h0, map_zero] at hew'; exact zero_ne_one hew'
    have hmM : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) (e' * 1 ^ N') := by
      rw [one_pow, mul_one]
      exact isMonomialInCompletion_of_inv_mem C.ambientSubring hwC _ (hC₁C he') he'0 (hC₁C (hunitC₁ e' he' hew'))
    rw [div_eq_mul_inv]
    exact TT.mul_mem (hcl1 ha') (hinvT _ (hcl1 hm') hmM)
  have hCT : ∀ f ∈ C.ambientSubring, f ∈ TT := by
    intro f hf
    obtain ⟨g, hg, h, hh, hwh, rfl⟩ := hclosC f hf
    have hcl2 : Subring.closure ((C₁.ambientSubring : Set Ω) ∪ Set.range xn') ≤ TT :=
      Subring.closure_le.2 (Set.union_subset (fun z hz => hC1T z hz) (by
        rintro _ ⟨k, rfl⟩; exact hxnT _))
    have hcl3 : Subring.closure ((C₁.ambientSubring : Set Ω) ∪ Set.range xn') ≤ C.ambientSubring :=
      Subring.closure_le.2 (Set.union_subset (fun z hz => hC₁C hz) (by
        rintro _ ⟨k, rfl⟩; exact hxnC _))
    have h0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hwh; exact zero_ne_one hwh
    have hmh : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) h :=
      isMonomialInCompletion_of_inv_mem C.ambientSubring hwC _ (hcl3 hh) h0 (hunitC h (hcl3 hh) hwh)
    rw [div_eq_mul_inv]
    exact TT.mul_mem (hcl2 hg) (hinvT _ (hcl2 hh) hmh)
  have hS : (σ.ch.ambientSubring : Set Ω) ⊆ adicCompletion w C.ambientSubring := fun z hz => AdicCompletionMembership.mem_adicCompletion_of_mem w _ (hSp1C (hle1 hz))
  have hUh : σ.U ∈ adicCompletion w C.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem w _ hUC
  have hclos : ∀ f ∈ C.ambientSubring, ∃ a ∈ Cl, ∃ m ∈ Cl, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m :=
    fun f hf => hCT f hf
  by_cases hc0 : c = 0
  · have hUU : σ.U = U₀ := by rw [hU₀, hc0, sub_zero]
    refine ⟨C, σ.U, hS, hUh, hbdσ, hyσ, hψmono, (congrArg (IsMonomialInCompletion w C.ambientSubring (C.boundary p w)) hUU).mpr hU₀mono, rfl, ?_, hclos⟩
    rw [div_self (by rw [hUU]; exact hU0)]; exact AdicCompletionMembership.mem_adicCompletion_of_mem w _ C.ambientSubring.one_mem
  · obtain ⟨hec, hec0, heci, hγ⟩ := hcm hc0
    have hcMono : IsMonomialInCompletion w C.ambientSubring (C.boundary p w) c := monoC _ ⟨ec, hec, hec0, heci, γ, hγ⟩
    have hwcU : w c = w σ.U := by
      have e1 : σ.U = c + U₀ := by rw [hU₀]; ring
      rw [e1, Valuation.map_add_eq_of_lt_left _ (hcc hc0)]
    have hUc : σ.U / c ∈ adicCompletion w C.ambientSubring := by
      have e1 : σ.U / c = 1 + ec⁻¹ * (ec * (U₀ / c)) := by rw [hU₀]; field_simp; ring
      obtain ⟨Nn, Bn, hNB⟩ := hTd tc (Finset.mem_union_right _ (by rw [if_neg hc0]; exact Finset.mem_singleton_self _))
      rw [e1, ← htc hc0, hNB]
      exact HC.add_mem HC.one_mem (HC.mul_mem (hhat1C heci)
        (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (mul_mem (prod_mem fun k _ => pow_mem (hxnC k) _) (zpow_mem_of_mem_of_inv_mem C.ambientSubring hζC hζiC _))))
    exact ⟨C, c, hS, hUh, hbdσ, hyσ, hψmono, hcMono, hwcU, hUc, hclos⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
