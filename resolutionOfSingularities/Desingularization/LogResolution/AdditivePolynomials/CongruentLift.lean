import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.ResidueOfNormLeOne
import Desingularization.CompleteValuedFields.EvalTsum
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

noncomputable abbrev coeffValuationSubring := (NormedField.valuation (K := K')).valuationSubring

noncomputable def evalIntegral (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : P :=
  eval₂ ((K'.subtype).comp (coeffValuationSubring K').subtype) x G

noncomputable def reduceCoeffs (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') :=
  map (IsLocalRing.residue (coeffValuationSubring K')) G

lemma norm_coeffValuationSubring_le_one (a : coeffValuationSubring K') : ‖((a : K') : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2

lemma evalIntegral_eq_evalCoeffField (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x G = evalCoeffField K' x (map (coeffValuationSubring K').subtype G) := by
  rw [evalIntegral, evalCoeffField, eval₂_map]

@[simp] lemma evalIntegral_add (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x (G + H) = evalIntegral K' x G + evalIntegral K' x H :=
  eval₂_add _ _
@[simp] lemma evalIntegral_mul (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x (G * H) = evalIntegral K' x G * evalIntegral K' x H :=
  eval₂_mul _ _
@[simp] lemma evalIntegral_sub (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x (G - H) = evalIntegral K' x G - evalIntegral K' x H :=
  (eval₂Hom _ x).map_sub G H
@[simp] lemma evalIntegral_C (a : coeffValuationSubring K') : evalIntegral K' x (C a) = ((a : K') : P) := eval₂_C _ _ _
@[simp] lemma reduceCoeffs_add (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : reduceCoeffs K' (G + H) = reduceCoeffs K' G + reduceCoeffs K' H :=
  map_add _ _ _
@[simp] lemma reduceCoeffs_mul (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : reduceCoeffs K' (G * H) = reduceCoeffs K' G * reduceCoeffs K' H :=
  map_mul _ _ _
@[simp] lemma reduceCoeffs_sub (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : reduceCoeffs K' (G - H) = reduceCoeffs K' G - reduceCoeffs K' H :=
  map_sub _ _ _
@[simp] lemma reduceCoeffs_C (a : coeffValuationSubring K') : reduceCoeffs K' (C a : MvPolynomial (Fin M) (coeffValuationSubring K')) = C (IsLocalRing.residue _ a) :=
  map_C _ _

variable {x}

lemma norm_evalIntegral_le_one (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : ‖evalIntegral K' x G‖ ≤ 1 :=
  norm_eval₂_le_one _ (fun c => norm_coeffValuationSubring_le_one K' c) x hx G

lemma norm_evalIntegral_lt_one (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) (coeffValuationSubring K'))
    (hG : ∀ d, ‖(((G.coeff d : coeffValuationSubring K') : K') : P)‖ < 1) : ‖evalIntegral K' x G‖ < 1 :=
  norm_eval₂_lt_one _ x hx G hG

lemma isReduction_map_subtype_reduceCoeffs (G : MvPolynomial (Fin M) (coeffValuationSubring K')) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (coeffValuationSubring K').subtype G : MvPolynomial (Fin M) K') : MvPowerSeries (Fin M) K') (reduceCoeffs K' G) :=
  fun d => ⟨G.coeff d, by simp [MvPolynomial.coeff_coe, coeff_map], by simp [reduceCoeffs, coeff_map]⟩

lemma exists_reduceCoeffs_eq_of_isReduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) :
    ∃ Gi : MvPolynomial (Fin M) (coeffValuationSubring K'), map (coeffValuationSubring K').subtype Gi = G ∧ reduceCoeffs K' Gi = Gb := by
  classical
  choose a ha hr using h
  refine ⟨∑ d ∈ G.support, monomial d (a d), ?_, ?_⟩
  · ext d
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', map_sum]
    split_ifs with hd
    · simpa [MvPolynomial.coeff_coe] using ha d
    · rw [notMem_support_iff.1 hd]; simp
  · ext d
    rw [reduceCoeffs, coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hd
    · exact hr d
    · have h0 : a d = 0 := Subtype.ext (by
        have := ha d; simp only [MvPolynomial.coeff_coe] at this
        rw [this, notMem_support_iff.1 hd]; rfl)
      rw [← hr d, h0, map_zero]

end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} {x : Fin M → P}
  (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))

def IsReductionKernelIdeal (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) : Prop :=
  (∀ a, ‖x a‖ ≤ 1) ∧ ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K',
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalCoeffField K' x G‖ < 1

variable {K' I}

theorem reduceCoeffs_mem_iff_norm_evalIntegral_lt_one (hI : IsReductionKernelIdeal K' x I) (G : MvPolynomial (Fin M) (coeffValuationSubring K')) :
    reduceCoeffs K' G ∈ I ↔ ‖evalIntegral K' x G‖ < 1 := by
  constructor
  · intro h
    obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
    obtain ⟨Gi, rfl, hGi⟩ := exists_reduceCoeffs_eq_of_isReduction K' hR
    have h1 : ‖evalIntegral K' x Gi‖ < 1 := by rwa [evalIntegral_eq_evalCoeffField]
    have h2 : ‖evalIntegral K' x (G - Gi)‖ < 1 := by
      refine norm_evalIntegral_lt_one K' hI.1 _ fun d => ?_
      have h0 : reduceCoeffs K' (G - Gi) = 0 := by rw [reduceCoeffs_sub, hGi, sub_self]
      have := congrArg (MvPolynomial.coeff d) h0
      rw [reduceCoeffs, coeff_map, MvPolynomial.coeff_zero_apply] at this
      exact (residue_eq_zero_iff_norm_lt_one _).1 this
    have : evalIntegral K' x G = evalIntegral K' x Gi + evalIntegral K' x (G - Gi) := by rw [evalIntegral_sub]; ring
    rw [this]; exact norm_add_lt_one h1 h2
  · intro h
    exact (hI.2 _).2 ⟨_, isReduction_map_subtype_reduceCoeffs K' G, by rwa [← evalIntegral_eq_evalCoeffField]⟩

def IsCongrLiftModIdeal (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) (w : P)
    (W : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : Prop :=
  ‖w‖ ≤ 1 ∧ ∃ G : MvPolynomial (Fin M) (coeffValuationSubring K'), ‖evalIntegral K' x G - w‖ < 1 ∧ W - reduceCoeffs K' G ∈ I

variable (hI : IsReductionKernelIdeal K' x I)
include hI

lemma IsCongrLiftModIdeal.evalIntegral (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : IsCongrLiftModIdeal K' x I (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G) (reduceCoeffs K' G) :=
  ⟨norm_evalIntegral_le_one K' hI.1 G, G, by simp, by simp⟩

lemma IsCongrLiftModIdeal.add {w w' : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W') : IsCongrLiftModIdeal K' x I (w + w') (W + W') := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  obtain ⟨hw', G', hG', hGI'⟩ := h'
  refine ⟨norm_add_le_one hw hw', G + G', ?_, ?_⟩
  · have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x (G + G') - (w + w') = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) + (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G' - w') := by rw [evalIntegral_add]; ring
    rw [this]; exact norm_add_lt_one hG hG'
  · have : W + W' - reduceCoeffs K' (G + G') = (W - reduceCoeffs K' G) + (W' - reduceCoeffs K' G') := by rw [reduceCoeffs_add]; ring
    rw [this]; exact I.add_mem hGI hGI'

lemma IsCongrLiftModIdeal.neg {w : P} {W} (h : IsCongrLiftModIdeal K' x I w W) : IsCongrLiftModIdeal K' x I (-w) (-W) := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨by rwa [norm_neg], -G, ?_, ?_⟩
  · have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x (-G) - -w = -(Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) := by
      rw [show -G = 0 - G by ring, evalIntegral_sub]; simp [Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral]; ring
    rw [this, norm_neg]; exact hG
  · have : -W - reduceCoeffs K' (-G) = -(W - reduceCoeffs K' G) := by
      rw [show -G = 0 - G by ring, reduceCoeffs_sub]; simp [reduceCoeffs]; ring
    rw [this]; exact I.neg_mem hGI

lemma IsCongrLiftModIdeal.sub {w w' : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W') : IsCongrLiftModIdeal K' x I (w - w') (W - W') := by
  simpa [sub_eq_add_neg] using h.add hI (h'.neg hI)

lemma IsCongrLiftModIdeal.mul {w w' : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W') : IsCongrLiftModIdeal K' x I (w * w') (W * W') := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  obtain ⟨hw', G', hG', hGI'⟩ := h'
  refine ⟨norm_mul_le_one hw hw', G * G', ?_, ?_⟩
  · have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x (G * G') - w * w' = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) * Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G' + w * (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G' - w') := by
      rw [evalIntegral_mul]; ring
    rw [this]
    exact norm_add_lt_one (norm_mul_lt_one_of_lt_of_le hG (norm_evalIntegral_le_one K' hI.1 _)) (norm_mul_lt_one_of_le_of_lt hw hG')
  · have : W * W' - reduceCoeffs K' (G * G') = (W - reduceCoeffs K' G) * W' + reduceCoeffs K' G * (W' - reduceCoeffs K' G') := by
      rw [reduceCoeffs_mul]; ring
    rw [this]; exact I.add_mem (I.mul_mem_right _ hGI) (I.mul_mem_left _ hGI')

lemma IsCongrLiftModIdeal.of_norm_sub_lt_one {w w' : P} {W} (h : IsCongrLiftModIdeal K' x I w W) (hw' : ‖w'‖ ≤ 1) (hd : ‖w - w'‖ < 1) : IsCongrLiftModIdeal K' x I w' W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨hw', G, ?_, hGI⟩
  have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w' = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) + (w - w') := by ring
  rw [this]; exact norm_add_lt_one hG hd

lemma IsCongrLiftModIdeal.of_sub_mem {w : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (hW : W' - W ∈ I) : IsCongrLiftModIdeal K' x I w W' := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨hw, G, hG, ?_⟩
  have : W' - reduceCoeffs K' G = (W' - W) + (W - reduceCoeffs K' G) := by ring
  rw [this]; exact I.add_mem hW hGI

lemma IsCongrLiftModIdeal.mem_iff_norm_lt_one {w : P} {W} (h : IsCongrLiftModIdeal K' x I w W) : W ∈ I ↔ ‖w‖ < 1 := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have e1 : W ∈ I ↔ reduceCoeffs K' G ∈ I := by
    constructor
    · intro hW; have := I.sub_mem hW hGI; simpa using this
    · intro hR; have := I.add_mem hGI hR; simpa using this
  rw [e1, reduceCoeffs_mem_iff_norm_evalIntegral_lt_one hI]
  have : w = Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) := by ring
  constructor
  · intro h1; rw [this]; rw [sub_eq_add_neg]; exact norm_add_lt_one h1 (by rwa [norm_neg])
  · intro h1
    have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) + w := by ring
    rw [this]; exact norm_add_lt_one hG h1

lemma IsCongrLiftModIdeal.sub_mem {w : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w W') : W - W' ∈ I :=
  ((h.sub hI h').mem_iff_norm_lt_one hI).2 (by simp)

lemma IsCongrLiftModIdeal.norm_sub_lt_one {w w' : P} {W} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W) : ‖w - w'‖ < 1 :=
  ((h.sub hI h').mem_iff_norm_lt_one hI).1 (by simp)

lemma IsCongrLiftModIdeal.one : IsCongrLiftModIdeal K' x I 1 1 := by
  have := IsCongrLiftModIdeal.evalIntegral hI (1 : MvPolynomial (Fin M) (coeffValuationSubring K'))
  rwa [Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral, eval₂_one, reduceCoeffs, map_one] at this

lemma IsCongrLiftModIdeal.zero : IsCongrLiftModIdeal K' x I 0 0 := by
  have := IsCongrLiftModIdeal.evalIntegral hI (0 : MvPolynomial (Fin M) (coeffValuationSubring K'))
  rwa [Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral, eval₂_zero, reduceCoeffs, map_zero] at this
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}

theorem exists_norm_evalIntegral_sub_evalTsum_lt_one [CompleteSpace P] (hx : ∀ a, ‖x a‖ ≤ 1) (c : MvPowerSeries (Fin M) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hK : ∀ I, MvPowerSeries.coeff I c ∈ K' ∧ ‖MvPowerSeries.coeff I c‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin M) (coeffValuationSubring K'), ‖evalIntegral K' x G - Desingularization.NonarchimedeanAnalysis.evalTsum x c‖ < 1 := by
  classical
  set t : (Fin M →₀ ℕ) → P := fun I => MvPowerSeries.coeff I c * I.prod fun m e => x m ^ e with ht
  have hmono : ∀ I : Fin M →₀ ℕ, ‖I.prod fun m e => x m ^ e‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun m _ => norm_pow_le_one (hx m) _
  have htle : ∀ I, ‖t I‖ ≤ ‖MvPowerSeries.coeff I c‖ := fun I => by
    rw [ht, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hmono I)
  have hsum : Summable t := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε =>
    (hc ε hε).subset fun I hI => le_trans hI (htle I)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin M →₀ ℕ), (S : Set _) = {I | (1 / 2 : ℝ) ≤ ‖MvPowerSeries.coeff I c‖} :=
    ⟨(hc (1 / 2) (by norm_num)).toFinset, by simp⟩
  let a : (Fin M →₀ ℕ) → coeffValuationSubring K' := fun I => ⟨⟨MvPowerSeries.coeff I c, (hK I).1⟩, mem_valuationSubring_iff_norm_le_one.2 (hK I).2⟩
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (a I), ?_⟩
  have hev : evalIntegral K' x (∑ I ∈ S, MvPolynomial.monomial I (a I)) = ∑ I ∈ S, t I := by
    rw [evalIntegral, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.eval₂_monomial]; rfl
  have hsplit := hsum.sum_add_tsum_compl (s := S)
  rw [hev, Desingularization.NonarchimedeanAnalysis.evalTsum, ← hsplit]
  have : ∑ I ∈ S, t I - (∑ I ∈ S, t I + ∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I) =
      -(∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I) := by ring
  rw [this, norm_neg]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) fun I => ?_) (by norm_num)
  have hI : (I : Fin M →₀ ℕ) ∉ (S : Set _) := I.2
  have hI' : (I : Fin M →₀ ℕ) ∉ {I | (1 / 2 : ℝ) ≤ ‖MvPowerSeries.coeff I c‖} := hS ▸ hI
  simp only [Set.mem_setOf_eq] at hI'
  exact (htle I).trans (le_of_lt (not_le.1 hI'))
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (hI : IsReductionKernelIdeal K' x I)
include hI

lemma IsCongrLiftModIdeal.of_isReduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) : IsCongrLiftModIdeal K' x I (evalCoeffField K' x G) Gb := by
  obtain ⟨Gi, rfl, rfl⟩ := exists_reduceCoeffs_eq_of_isReduction K' h
  rw [← evalIntegral_eq_evalCoeffField]; exact IsCongrLiftModIdeal.evalIntegral hI Gi

lemma IsCongrLiftModIdeal.of_isReduction_of_norm_sub_lt_one {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) {y : P} (hy : ‖evalCoeffField K' x G - y‖ < 1) : IsCongrLiftModIdeal K' x I y Gb := by
  have h1 := IsCongrLiftModIdeal.of_isReduction hI h
  refine h1.of_norm_sub_lt_one hI ?_ hy
  have : y = evalCoeffField K' x G - (evalCoeffField K' x G - y) := by ring
  rw [this]; exact norm_sub_le_one h1.1 hy.le

lemma IsCongrLiftModIdeal.exists_reduceCoeffs_of_isAffinoidGenerated [CompleteSpace P] {AA : Subring P} (hA : IsAffinoidGenerated K' AA x) {w : P} (hw : w ∈ AA)
    (hw1 : ‖w‖ ≤ 1) : ∃ G : MvPolynomial (Fin M) (coeffValuationSubring K'), IsCongrLiftModIdeal K' x I w (reduceCoeffs K' G) ∧
      ‖evalCoeffField K' x (MvPolynomial.map (coeffValuationSubring K').subtype G) - w‖ < 1 := by
  obtain ⟨c, hc, hK, rfl⟩ := hA.2.2.2 w hw
  obtain ⟨G, hG⟩ := exists_norm_evalIntegral_sub_evalTsum_lt_one hI.1 c hc fun I => ⟨(hK I).1, (hK I).2.trans hw1⟩
  exact ⟨G, (IsCongrLiftModIdeal.evalIntegral hI G).of_norm_sub_lt_one hI hw1 hG, by rwa [← evalIntegral_eq_evalCoeffField]⟩

lemma IsCongrLiftModIdeal.const (c : coeffValuationSubring K') : IsCongrLiftModIdeal K' x I ((c : K') : P) (MvPolynomial.C (IsLocalRing.residue _ c)) := by
  have := IsCongrLiftModIdeal.evalIntegral hI (MvPolynomial.C c : MvPolynomial (Fin M) (coeffValuationSubring K'))
  rwa [evalIntegral_C, reduceCoeffs_C] at this

lemma IsCongrLiftModIdeal.sum {ι : Type*} (s : Finset ι) {w : ι → P} {W : ι → MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : ∀ i ∈ s, IsCongrLiftModIdeal K' x I (w i) (W i)) : IsCongrLiftModIdeal K' x I (∑ i ∈ s, w i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCongrLiftModIdeal.zero hI
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hI (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IsCongrLiftModIdeal.natCast (n : ℕ) : IsCongrLiftModIdeal K' x I (n : P) (n : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) := by
  induction n with
  | zero => simpa using IsCongrLiftModIdeal.zero hI
  | succ n ih => push_cast; exact ih.add hI (IsCongrLiftModIdeal.one hI)
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
