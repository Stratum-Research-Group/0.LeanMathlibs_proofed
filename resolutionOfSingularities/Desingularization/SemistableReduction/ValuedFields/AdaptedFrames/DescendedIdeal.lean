import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueNormEstimates
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesEvaluation
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

noncomputable abbrev valuationField := (NormedField.valuation (K := K')).valuationSubring

noncomputable def evalIntegral (G : MvPolynomial (Fin M) (valuationField K')) : P :=
  eval₂ ((K'.subtype).comp (valuationField K').subtype) x G

noncomputable def reduceIntegral (G : MvPolynomial (Fin M) (valuationField K')) : MvPolynomial (Fin M) (residue K') :=
  map (IsLocalRing.residue (valuationField K')) G

lemma norm_uniformizer_pow (a : valuationField K') : ‖((a : K') : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2

lemma evalMod_eq_iff (G : MvPolynomial (Fin M) (valuationField K')) : evalIntegral K' x G = evalAtField K' x (map (valuationField K').subtype G) := by
  rw [evalIntegral, evalAtField, eval₂_map]

@[simp] lemma evalMod_add (G H : MvPolynomial (Fin M) (valuationField K')) : evalIntegral K' x (G + H) = evalIntegral K' x G + evalIntegral K' x H :=
  eval₂_add _ _
@[simp] lemma evalMod_mul (G H : MvPolynomial (Fin M) (valuationField K')) : evalIntegral K' x (G * H) = evalIntegral K' x G * evalIntegral K' x H :=
  eval₂_mul _ _
@[simp] lemma evalMod_sub (G H : MvPolynomial (Fin M) (valuationField K')) : evalIntegral K' x (G - H) = evalIntegral K' x G - evalIntegral K' x H :=
  (eval₂Hom _ x).map_sub G H
@[simp] lemma evalMod_C (a : valuationField K') : evalIntegral K' x (C a) = ((a : K') : P) := eval₂_C _ _ _
@[simp] lemma idealReduction_add (G H : MvPolynomial (Fin M) (valuationField K')) : reduceIntegral K' (G + H) = reduceIntegral K' G + reduceIntegral K' H :=
  map_add _ _ _
@[simp] lemma idealReduction_mul (G H : MvPolynomial (Fin M) (valuationField K')) : reduceIntegral K' (G * H) = reduceIntegral K' G * reduceIntegral K' H :=
  map_mul _ _ _
@[simp] lemma idealReduction_sub (G H : MvPolynomial (Fin M) (valuationField K')) : reduceIntegral K' (G - H) = reduceIntegral K' G - reduceIntegral K' H :=
  map_sub _ _ _
@[simp] lemma idealReduction_C (a : valuationField K') : reduceIntegral K' (C a : MvPolynomial (Fin M) (valuationField K')) = C (IsLocalRing.residue _ a) :=
  map_C _ _

variable {x}

lemma norm_evalMod_le (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) (valuationField K')) : ‖evalIntegral K' x G‖ ≤ 1 :=
  norm_eval₂_le _ (fun c => norm_uniformizer_pow K' c) x hx G

lemma norm_evalMod_lt (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) (valuationField K'))
    (hG : ∀ d, ‖(((G.coeff d : valuationField K') : K') : P)‖ < 1) : ‖evalIntegral K' x G‖ < 1 :=
  norm_eval₂_lt _ x hx G hG

lemma reduction_coe (G : MvPolynomial (Fin M) (valuationField K')) :
    reduction ((map (valuationField K').subtype G : MvPolynomial (Fin M) K') : MvPowerSeries (Fin M) K') (reduceIntegral K' G) :=
  fun d => ⟨G.coeff d, by simp [MvPolynomial.coeff_coe, coeff_map], by simp [reduceIntegral, coeff_map]⟩

lemma mem_integers_of_reduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (residue K')}
    (h : reduction (G : MvPowerSeries (Fin M) K') Gb) :
    ∃ Gi : MvPolynomial (Fin M) (valuationField K'), map (valuationField K').subtype Gi = G ∧ reduceIntegral K' Gi = Gb := by
  classical
  choose a ha hr using h
  refine ⟨∑ d ∈ G.support, MvPolynomial.monomial d (a d), ?_, ?_⟩
  · ext d
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', map_sum]
    split_ifs with hd
    · simpa [MvPolynomial.coeff_coe] using ha d
    · rw [notMem_support_iff.1 hd]; simp
  · ext d
    rw [reduceIntegral, coeff_map, coeff_sum]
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
  (I : Ideal (MvPolynomial (Fin M) (residue K')))

def descendedIdeal (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (residue K'))) : Prop :=
  (∀ a, ‖x a‖ ≤ 1) ∧ ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K',
    reduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalAtField K' x G‖ < 1

variable {K' I}

theorem mem_ideal_iff (hI : descendedIdeal K' x I) (G : MvPolynomial (Fin M) (valuationField K')) :
    reduceIntegral K' G ∈ I ↔ ‖evalIntegral K' x G‖ < 1 := by
  constructor
  · intro h
    obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
    obtain ⟨Gi, rfl, hGi⟩ := mem_integers_of_reduction K' hR
    have h1 : ‖evalIntegral K' x Gi‖ < 1 := by rwa [evalMod_eq_iff]
    have h2 : ‖evalIntegral K' x (G - Gi)‖ < 1 := by
      refine norm_evalMod_lt K' hI.1 _ fun d => ?_
      have h0 : reduceIntegral K' (G - Gi) = 0 := by rw [idealReduction_sub, hGi, sub_self]
      have := congrArg (MvPolynomial.coeff d) h0
      rw [reduceIntegral, coeff_map, MvPolynomial.coeff_zero_apply] at this
      exact (residue_eq_zero_iff_norm_lt_one _).1 this
    have : evalIntegral K' x G = evalIntegral K' x Gi + evalIntegral K' x (G - Gi) := by rw [evalMod_sub]; ring
    rw [this]; exact norm_add_lt_one h1 h2
  · intro h
    exact (hI.2 _).2 ⟨_, reduction_coe K' G, by rwa [← evalMod_eq_iff]⟩

def representationRing (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (residue K'))) (w : P)
    (W : MvPolynomial (Fin M) (residue K')) : Prop :=
  ‖w‖ ≤ 1 ∧ ∃ G : MvPolynomial (Fin M) (valuationField K'), ‖evalIntegral K' x G - w‖ < 1 ∧ W - reduceIntegral K' G ∈ I

variable (hI : descendedIdeal K' x I)
include hI

lemma representationRing.intCast (G : MvPolynomial (Fin M) (valuationField K')) : representationRing K' x I (evalIntegral K' x G) (reduceIntegral K' G) :=
  ⟨norm_evalMod_le K' hI.1 G, G, by simp, by simp⟩

lemma representationRing.add {w w' : P} {W W'} (h : representationRing K' x I w W) (h' : representationRing K' x I w' W') : representationRing K' x I (w + w') (W + W') := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  obtain ⟨hw', G', hG', hGI'⟩ := h'
  refine ⟨norm_add_le_one hw hw', G + G', ?_, ?_⟩
  · have : evalIntegral K' x (G + G') - (w + w') = (evalIntegral K' x G - w) + (evalIntegral K' x G' - w') := by rw [evalMod_add]; ring
    rw [this]; exact norm_add_lt_one hG hG'
  · have : W + W' - reduceIntegral K' (G + G') = (W - reduceIntegral K' G) + (W' - reduceIntegral K' G') := by rw [idealReduction_add]; ring
    rw [this]; exact I.add_mem hGI hGI'

lemma representationRing.neg {w : P} {W} (h : representationRing K' x I w W) : representationRing K' x I (-w) (-W) := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨by rwa [norm_neg], -G, ?_, ?_⟩
  · have : evalIntegral K' x (-G) - -w = -(evalIntegral K' x G - w) := by
      rw [show -G = 0 - G by ring, evalMod_sub]; simp [evalIntegral]; ring
    rw [this, norm_neg]; exact hG
  · have : -W - reduceIntegral K' (-G) = -(W - reduceIntegral K' G) := by
      rw [show -G = 0 - G by ring, idealReduction_sub]; simp [reduceIntegral]; ring
    rw [this]; exact I.neg_mem hGI

lemma representationRing.sub {w w' : P} {W W'} (h : representationRing K' x I w W) (h' : representationRing K' x I w' W') : representationRing K' x I (w - w') (W - W') := by
  simpa [sub_eq_add_neg] using h.add hI (h'.neg hI)

lemma representationRing.mul {w w' : P} {W W'} (h : representationRing K' x I w W) (h' : representationRing K' x I w' W') : representationRing K' x I (w * w') (W * W') := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  obtain ⟨hw', G', hG', hGI'⟩ := h'
  refine ⟨norm_mul_le_one hw hw', G * G', ?_, ?_⟩
  · have : evalIntegral K' x (G * G') - w * w' = (evalIntegral K' x G - w) * evalIntegral K' x G' + w * (evalIntegral K' x G' - w') := by
      rw [evalMod_mul]; ring
    rw [this]
    exact norm_add_lt_one (norm_mul_lt_one_of_lt_one_left hG (norm_evalMod_le K' hI.1 _)) (norm_mul_lt_one_of_lt_one_right hw hG')
  · have : W * W' - reduceIntegral K' (G * G') = (W - reduceIntegral K' G) * W' + reduceIntegral K' G * (W' - reduceIntegral K' G') := by
      rw [idealReduction_mul]; ring
    rw [this]; exact I.add_mem (I.mul_mem_right _ hGI) (I.mul_mem_left _ hGI')

lemma representationRing.congr {w w' : P} {W} (h : representationRing K' x I w W) (hw' : ‖w'‖ ≤ 1) (hd : ‖w - w'‖ < 1) : representationRing K' x I w' W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨hw', G, ?_, hGI⟩
  have : evalIntegral K' x G - w' = (evalIntegral K' x G - w) + (w - w') := by ring
  rw [this]; exact norm_add_lt_one hG hd

lemma representationRing.congr_weight {w : P} {W W'} (h : representationRing K' x I w W) (hW : W' - W ∈ I) : representationRing K' x I w W' := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨hw, G, hG, ?_⟩
  have : W' - reduceIntegral K' G = (W' - W) + (W - reduceIntegral K' G) := by ring
  rw [this]; exact I.add_mem hW hGI

lemma representationRing.mem_iff {w : P} {W} (h : representationRing K' x I w W) : W ∈ I ↔ ‖w‖ < 1 := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have e1 : W ∈ I ↔ reduceIntegral K' G ∈ I := by
    constructor
    · intro hW; have := I.sub_mem hW hGI; simpa using this
    · intro hR; have := I.add_mem hGI hR; simpa using this
  rw [e1, mem_ideal_iff hI]
  have : w = evalIntegral K' x G - (evalIntegral K' x G - w) := by ring
  constructor
  · intro h1; rw [this]; rw [sub_eq_add_neg]; exact norm_add_lt_one h1 (by rwa [norm_neg])
  · intro h1
    have : evalIntegral K' x G = (evalIntegral K' x G - w) + w := by ring
    rw [this]; exact norm_add_lt_one hG h1

lemma representationRing.unique {w : P} {W W'} (h : representationRing K' x I w W) (h' : representationRing K' x I w W') : W - W' ∈ I :=
  ((h.sub hI h').mem_iff hI).2 (by simp)

lemma representationRing.of_norm_sub_lt_one {w w' : P} {W} (h : representationRing K' x I w W) (h' : representationRing K' x I w' W) : ‖w - w'‖ < 1 :=
  ((h.sub hI h').mem_iff hI).1 (by simp)

lemma representationRing.one : representationRing K' x I 1 1 := by
  have := representationRing.intCast hI (1 : MvPolynomial (Fin M) (valuationField K'))
  rwa [evalIntegral, eval₂_one, reduceIntegral, map_one] at this

lemma representationRing.zero : representationRing K' x I 0 0 := by
  have := representationRing.intCast hI (0 : MvPolynomial (Fin M) (valuationField K'))
  rwa [evalIntegral, eval₂_zero, reduceIntegral, map_zero] at this
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}

theorem exists_truncation [CompleteSpace P] (hx : ∀ a, ‖x a‖ ≤ 1) (c : MvPowerSeries (Fin M) P) (hc : IsRestricted c)
    (hK : ∀ I, MvPowerSeries.coeff I c ∈ K' ∧ ‖MvPowerSeries.coeff I c‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin M) (valuationField K'), ‖evalIntegral K' x G - evalAt x c‖ < 1 := by
  classical
  set t : (Fin M →₀ ℕ) → P := fun I => MvPowerSeries.coeff I c * I.prod fun m e => x m ^ e with ht
  have hmono : ∀ I : Fin M →₀ ℕ, ‖I.prod fun m e => x m ^ e‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun m _ => norm_pow_le_one (hx m) _
  have htle : ∀ I, ‖t I‖ ≤ ‖MvPowerSeries.coeff I c‖ := fun I => by
    rw [ht, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hmono I)
  have hsum : Summable t := SeriesComposition.summable_of_finite_ge fun ε hε =>
    (hc ε hε).subset fun I hI => le_trans hI (htle I)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin M →₀ ℕ), (S : Set _) = {I | (1 / 2 : ℝ) ≤ ‖MvPowerSeries.coeff I c‖} :=
    ⟨(hc (1 / 2) (by norm_num)).toFinset, by simp⟩
  let a : (Fin M →₀ ℕ) → valuationField K' := fun I => ⟨⟨MvPowerSeries.coeff I c, (hK I).1⟩, mem_valuationSubring_iff_norm_le_one.2 (hK I).2⟩
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (a I), ?_⟩
  have hev : evalIntegral K' x (∑ I ∈ S, MvPolynomial.monomial I (a I)) = ∑ I ∈ S, t I := by
    rw [evalIntegral, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.eval₂_monomial]; rfl
  have hsplit := hsum.sum_add_tsum_compl (s := S)
  rw [hev, evalAt, ← hsplit]
  have : ∑ I ∈ S, t I - (∑ I ∈ S, t I + ∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I) =
      -(∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I) := by ring
  rw [this, norm_neg]
  refine lt_of_le_of_lt (SeriesComposition.norm_tsum_le_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) fun I => ?_) (by norm_num)
  have hI : (I : Fin M →₀ ℕ) ∉ (S : Set _) := I.2
  have hI' : (I : Fin M →₀ ℕ) ∉ {I | (1 / 2 : ℝ) ≤ ‖MvPowerSeries.coeff I c‖} := hS ▸ hI
  simp only [Set.mem_setOf_eq] at hI'
  exact (htle I).trans (le_of_lt (not_le.1 hI'))
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (residue K'))} (hI : descendedIdeal K' x I)
include hI

lemma representationRing.of_reduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (residue K')}
    (h : reduction (G : MvPowerSeries (Fin M) K') Gb) : representationRing K' x I (evalAtField K' x G) Gb := by
  obtain ⟨Gi, rfl, rfl⟩ := mem_integers_of_reduction K' h
  rw [← evalMod_eq_iff]; exact representationRing.intCast hI Gi

lemma representationRing.of_reduction_of_norm_sub_lt {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (residue K')}
    (h : reduction (G : MvPowerSeries (Fin M) K') Gb) {y : P} (hy : ‖evalAtField K' x G - y‖ < 1) : representationRing K' x I y Gb := by
  have h1 := representationRing.of_reduction hI h
  refine h1.congr hI ?_ hy
  have : y = evalAtField K' x G - (evalAtField K' x G - y) := by ring
  rw [this]; exact norm_sub_le_one h1.1 hy.le

lemma representationRing.exists_affine [CompleteSpace P] {AA : Subring P} (hA : AffineChart K' AA x) {w : P} (hw : w ∈ AA)
    (hw1 : ‖w‖ ≤ 1) : ∃ G : MvPolynomial (Fin M) (valuationField K'), representationRing K' x I w (reduceIntegral K' G) ∧
      ‖evalAtField K' x (MvPolynomial.map (valuationField K').subtype G) - w‖ < 1 := by
  obtain ⟨c, hc, hK, rfl⟩ := hA.2.2.2 w hw
  obtain ⟨G, hG⟩ := exists_truncation hI.1 c hc fun I => ⟨(hK I).1, (hK I).2.trans hw1⟩
  exact ⟨G, (representationRing.intCast hI G).congr hI hw1 hG, by rwa [← evalMod_eq_iff]⟩

lemma representationRing.const (c : valuationField K') : representationRing K' x I ((c : K') : P) (MvPolynomial.C (IsLocalRing.residue _ c)) := by
  have := representationRing.intCast hI (MvPolynomial.C c : MvPolynomial (Fin M) (valuationField K'))
  rwa [evalMod_C, idealReduction_C] at this

lemma representationRing.sum {ι : Type*} (s : Finset ι) {w : ι → P} {W : ι → MvPolynomial (Fin M) (residue K')}
    (h : ∀ i ∈ s, representationRing K' x I (w i) (W i)) : representationRing K' x I (∑ i ∈ s, w i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using representationRing.zero hI
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hI (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma representationRing.natCast (n : ℕ) : representationRing K' x I (n : P) (n : MvPolynomial (Fin M) (residue K')) := by
  induction n with
  | zero => simpa using representationRing.zero hI
  | succ n ih => push_cast; exact ih.add hI (representationRing.one hI)
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
