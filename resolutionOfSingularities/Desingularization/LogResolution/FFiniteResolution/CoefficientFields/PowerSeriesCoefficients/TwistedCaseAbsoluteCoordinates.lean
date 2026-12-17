import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PMonomialSubfield
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StableDiscs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsHasseCoordinateDistLeDeriv : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    ∀ (S : CoordinateChart p w κ l), IsCoordPBasis p w S → ∀ f ∈ S.ambientSubring, 0 < (⨅ y : l, w (f - (y : Ω) ^ p)) →
    ∃ (wc : S.ambientSubring) (wlog : Bool) (DD : ℕ → Ω → Ω), IsHasseDerivationAlong p w S (wc : Ω) wlog DD ∧
      (∀ i, ∀ g ∈ S.ambientSubring, DD i g ∈ S.ambientSubring) ∧ (⨅ y : l, w (f - (y : Ω) ^ p)) ≤ w (DD 1 f)

def ExistsRefiningChartMonomial : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
    Desingularization.MonomialChartUniformization κ (Desingularization.restrict w l) → ∀ (C S1 : CoordinateChart p w κ l) (G Ml Mh : Finset Ω), RefinesMonomially p w C S1 →
      (∀ g ∈ G, g ∈ l ∧ w g ≤ 1) → (∀ m ∈ Ml, m ∈ l ∧ m ≠ 0) → (∀ m ∈ Mh, m ∈ adicCompletion w S1.ambientSubring ∧ m ≠ 0) →
      ∃ S' : CoordinateChart p w κ l, RefinesMonomially p w C S' ∧ (S1.ambientSubring : Set Ω) ⊆ S'.ambientSubring ∧ (∀ g ∈ G, g ∈ S'.ambientSubring) ∧
        (∀ m ∈ Ml, IsMonomialInChart p w S' m) ∧ ∀ m ∈ Mh, IsMonomialInCompletion w S'.ambientSubring (S'.boundary p w) m

namespace HasseDerivFrobenius

variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

omit [Fact p.Prime] [CharP Ω p] in
theorem infDist_le_of_mem (L : Set Ω) {U c : Ω} (hc : c ∈ L) : infDist w U L ≤ w (U - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : L)

omit [Fact p.Prime] [CharP Ω p] in
theorem exists_mem_valuation_eq_valuation_sub {κ : Subfield Ω} (L : IntermediateField κ Ω) (U : Ω)
    (hn : ¬ ∃ c ∈ L, w (U - c) = infDist w U L ∧ ∀ g ∈ L, w (U - c) ≠ w g) {c : Ω} (hc : c ∈ L) :
    ∃ g ∈ L, w g = w (U - c) := by
  by_contra hg
  push_neg at hg
  have hne : w (U - c) ≠ infDist w U L := fun h => hn ⟨c, hc, h, fun g hgL => (hg g hgL).symm⟩
  have hlt : (⨅ c' : (L : Set Ω), w (U - c')) < w (U - c) := lt_of_le_of_ne (infDist_le_of_mem w _ hc) (Ne.symm hne)
  haveI : Nonempty (L : Set Ω) := ⟨⟨0, L.zero_mem⟩⟩
  obtain ⟨⟨c', hc'⟩, hc'lt⟩ := exists_lt_of_ciInf_lt hlt
  refine hg (c' - c) (sub_mem hc' hc) ?_
  have : c' - c = (U - c) - (U - c') := by ring
  rw [this, Valuation.map_sub_eq_of_lt_left w hc'lt]

omit [Fact p.Prime] [CharP Ω p] in
theorem exists_mem_sub_pow_mul_lt_of_infDist {κ : Subfield Ω} (L : IntermediateField κ Ω) (U : Ω) (Q : ℕ) (δa M : ℝ≥0)
    (h : infDist w U L ^ Q * δa < M) : ∃ c ∈ L, w (U - c) ^ Q * δa < M := by
  haveI : Nonempty (L : Set Ω) := ⟨⟨0, L.zero_mem⟩⟩
  have hm : Monotone (fun x : ℝ≥0 => x ^ Q * δa) := fun x y hxy =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hxy Q) zero_le
  have hcont : ContinuousAt (fun x : ℝ≥0 => x ^ Q * δa) (⨅ c : (L : Set Ω), w (U - c)) :=
    ((continuous_pow Q).mul continuous_const).continuousAt
  have he := hm.map_ciInf_of_continuousAt hcont (OrderBot.bddBelow _)
  have h' : (⨅ c : (L : Set Ω), w (U - c) ^ Q * δa) < M := by
    rw [← he]; exact h
  obtain ⟨⟨c, hc⟩, hlt⟩ := exists_lt_of_ciInf_lt h'
  exact ⟨c, hc, hlt⟩

theorem add_pow_pred_mul_pow_char (j : ℕ) (hj : 1 ≤ j) (c b y : Ω) :
    (c ^ p ^ (j - 1) + b ^ p ^ (j - 1) * y) ^ p = c ^ p ^ j + b ^ p ^ j * y ^ p := by
  rw [add_pow_char, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hj]

omit [Fact p.Prime] in
theorem valuation_le_one_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    w g ≤ 1 := by
  have hg' : g ∈ S.S.map l.val := hg
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hg'
  obtain ⟨_, _, _, hle, _⟩ := S.regm
  exact hle ⟨x, hx⟩

omit [Fact p.Prime] [CharP Ω p] in
theorem exists_mem_sub_lt_valuation_and_pow_mul_lt_of_infDist {κ : Subfield Ω} (L : IntermediateField κ Ω) (U : Ω) (Q : ℕ) (δa M : ℝ≥0)
    (h : infDist w U L ^ Q * δa < M) : ∃ c ∈ L, (c ≠ 0 → w (U - c) < w c) ∧ w (U - c) ^ Q * δa < M := by
  obtain ⟨c, hc, hlt⟩ := exists_mem_sub_pow_mul_lt_of_infDist w L U Q δa M h
  by_cases hcu : w (U - c) < w c
  · exact ⟨c, hc, fun _ => hcu, hlt⟩
  · refine ⟨0, L.zero_mem, fun h0 => absurd rfl h0, lt_of_le_of_lt ?_ hlt⟩
    push_neg at hcu
    have hU : w U ≤ w (U - c) := by
      have e : U = (U - c) + c := by ring
      calc w U = w ((U - c) + c) := by rw [← e]
        _ ≤ max (w (U - c)) (w c) := Valuation.map_add _ _ _
        _ = w (U - c) := max_eq_left hcu
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hU Q) zero_le

end HasseDerivFrobenius

namespace HasseDerivFrobenius
variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem eval_hasseDeriv_map_iterateFrobenius_mem_adicCompletion (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) (P : Polynomial Ω)
    (hP : ∀ i, P.coeff i ∈ adicCompletion w R) (j i : ℕ) {x : Ω} (hx : x ∈ adicCompletion w R) :
    (hasseDeriv i (P.map (iterateFrobenius Ω p j))).eval x ∈ adicCompletion w R := by
  have H : ∀ y, y ∈ AdicCompletionMembership.completionSubring w R hw ↔ y ∈ adicCompletion w R := fun y => Iff.rfl
  rw [← H, eval_eq_sum_range]
  refine Subring.sum_mem _ fun m _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ((H x).2 hx) _)
  rw [hasseDeriv_coeff, coeff_map, iterateFrobenius_def]
  exact Subring.mul_mem _ (natCast_mem _ _) (Subring.pow_mem _ ((H _).2 (hP _)) _)

theorem eval_hasseDeriv_map_iterateFrobenius_eq_zero_of_natDegree_lt (P : Polynomial Ω) (j i : ℕ) (x : Ω) (h : P.natDegree < i) :
    (hasseDeriv i (P.map (iterateFrobenius Ω p j))).eval x = 0 := by
  rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (lt_of_le_of_lt (natDegree_map_le) h), eval_zero]

end HasseDerivFrobenius

namespace AbsoluteCoordinates

variable {p} {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

omit [Fact p.Prime] in
theorem mem_baseField_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    g ∈ l := by
  have hg' : g ∈ S.S.map l.val := hg
  obtain ⟨x, _, rfl⟩ := Subalgebra.mem_map.mp hg'
  exact x.2

omit [Fact p.Prime] in
theorem coe_localization_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (x : S.S) :
    ((x : l) : Ω) ∈ S.ambientSubring :=
  Subalgebra.mem_map.mpr ⟨_, x.2, rfl⟩

omit [Fact p.Prime] in
theorem absoluteCoords_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) : S.absoluteCoords p w i ∈ S.ambientSubring := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, CoordinateChart.boundary]; exact coe_localization_mem_ambientSubring w S _
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]; exact coe_localization_mem_ambientSubring w S _
  · simp only [CoordinateChart.absoluteCoords, Fin.append_right]; exact coe_localization_mem_ambientSubring w S _

def logFlags (r c s : ℕ) : Fin (r + c + s) → Bool :=
  Fin.append (Fin.append (fun _ : Fin r => true) (fun _ : Fin c => false)) (fun _ : Fin s => false)

omit [Fact p.Prime] in
theorem isAbsoluteCoordinate_absoluteCoords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    IsAbsoluteCoordinate p w S (S.absoluteCoords p w i) (logFlags (Desingularization.rationalRank (Desingularization.restrict w l)) S.c S.s i) := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [CoordinateChart.absoluteCoords, logFlags, Fin.append_left]; exact Or.inl ⟨rfl, k, rfl⟩
    · simp only [CoordinateChart.absoluteCoords, logFlags, Fin.append_left, Fin.append_right]; exact Or.inr ⟨rfl, Or.inl ⟨k, rfl⟩⟩
  · simp only [CoordinateChart.absoluteCoords, logFlags, Fin.append_right]; exact Or.inr ⟨rfl, Or.inr ⟨k, rfl⟩⟩

omit [Fact p.Prime] in
theorem absoluteCoords_eq_boundary_or_param_or_residueCoord {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    (∃ k, S.absoluteCoords p w i = S.boundary p w k) ∨ (∃ k, S.absoluteCoords p w i = ((S.y k : S.S) : Ω)) ∨
      ∃ k, S.absoluteCoords p w i = ((S.W k : S.S) : Ω) := by
  rcases isAbsoluteCoordinate_absoluteCoords w S i with ⟨-, h⟩ | ⟨-, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

omit [Fact p.Prime] in
theorem valuation_absoluteCoords_lt_one_and_ne_zero_of_logFlags {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) (h : logFlags (Desingularization.rationalRank (Desingularization.restrict w l)) S.c S.s i = true) :
    w (S.absoluteCoords p w i) < 1 ∧ S.absoluteCoords p w i ≠ 0 := by
  rcases isAbsoluteCoordinate_absoluteCoords w S i with ⟨-, k, hk⟩ | ⟨hf, -⟩
  · rw [hk]
    obtain ⟨_, _, _, _, hmax, hspan, _⟩ := S.regm
    have hmem : S.x k ∈ IsLocalRing.maximalIdeal S.S := by
      rw [← hspan]; exact Ideal.subset_span ⟨Fin.castAdd _ k, Fin.append_left _ _ _⟩
    refine ⟨(hmax _).mp hmem, ?_⟩
    have hne := S.chart.2.1.1 k
    intro h0; apply hne
    exact Subtype.ext h0
  · rw [h] at hf; exact absurd hf (by decide)

theorem absoluteCoords_ne_of_ne {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (hB : IsCoordPBasis p w S)
    {i j : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)} (hij : i ≠ j) : S.absoluteCoords p w i ≠ S.absoluteCoords p w j := by
  classical
  intro heq
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let e : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) :=
    fun i k => if k = i then ⟨1, hp1⟩ else ⟨0, by omega⟩
  have hm : ∀ i, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) (e i) = S.absoluteCoords p w i := by
    intro i
    simp only [PBasisAndFrobeniusFiniteness.pMonomial, e]
    rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have hne : e i ≠ e j := by
    intro h; have := congrArg Fin.val (congrFun h i); simp [e, hij] at this
  let a : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → Ω :=
    fun I => if I = e i then 1 else if I = e j then -1 else 0
  have haS : ∀ I, a I ∈ S.ambientSubring := by
    intro I; simp only [a]; split_ifs
    · exact one_mem _
    · exact neg_mem (one_mem _)
    · exact zero_mem _
  have hsum : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) I * a I ^ p = 0 := by
    rw [Finset.sum_eq_add (e i) (e j) hne (fun c _ hc => by simp [a, hc.1, hc.2, zero_pow (Fact.out : p.Prime).ne_zero])
      (by simp) (by simp)]
    have ha1 : a (e i) = 1 := by simp [a]
    have ha2 : a (e j) = -1 := by simp [a, hne.symm]
    rw [ha1, ha2, one_pow, mul_one, hm, hm, neg_one_pow_char Ω p, heq]; ring
  have := hB.2 a haS hsum (e i)
  simp [a] at this

theorem isPBasis_absoluteCoords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (hB : IsCoordPBasis p w S) :
    PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => (⟨S.absoluteCoords p w i, mem_baseField_of_mem_ambientSubring w S (absoluteCoords_mem_ambientSubring w S i)⟩ : l)) := by
  classical
  set tl : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → l :=
    fun i => (⟨S.absoluteCoords p w i, mem_baseField_of_mem_ambientSubring w S (absoluteCoords_mem_ambientSubring w S i)⟩ : l) with htl
  obtain ⟨_, _, hfr, -⟩ := S.regm
  have hcoe : ∀ x : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → l,
      ((∑ I, PBasisAndFrobeniusFiniteness.pMonomial p tl I * x I ^ p : l) : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) I * (x I : Ω) ^ p := by
    intro x
    change l.val _ = _
    simp only [map_sum, map_mul, map_pow, PBasisAndFrobeniusFiniteness.pMonomial, map_prod]
    rfl
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro f
  obtain ⟨g, h, hh, he⟩ := IsFractionRing.div_surjective (A := S.S) f
  have hh0 : (algebraMap S.S l h) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hh
  have hh0' : ((h : l) : Ω) ≠ 0 := fun h0 => hh0 (Subtype.ext h0)
  have hG : ((g : l) : Ω) * ((h : l) : Ω) ^ (p - 1) ∈ S.ambientSubring :=
    mul_mem (coe_localization_mem_ambientSubring w S g) (pow_mem (coe_localization_mem_ambientSubring w S h) _)
  obtain ⟨a, haS, hsum⟩ := hB.1 _ hG
  let b : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → l :=
    fun I => ⟨a I / ((h : l) : Ω), div_mem (mem_baseField_of_mem_ambientSubring w S (haS I)) (h : l).2⟩
  have hf : (f : Ω) = ((g : l) : Ω) / ((h : l) : Ω) := by
    rw [← he, IntermediateField.coe_div]; rfl
  have hex : f = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p tl I * b I ^ p := by
    apply Subtype.ext
    rw [hcoe, hf]
    simp only [b, div_pow, ← mul_div_assoc, ← Finset.sum_div, ← hsum]
    rw [show ((h : l) : Ω) ^ p = ((h : l) : Ω) ^ (p - 1) * ((h : l) : Ω) by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp0)]]
    field_simp
  refine ⟨b, hex, fun y hy => ?_⟩
  let z : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → l := fun I => y I - b I
  have hz : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) I * (z I : Ω) ^ p = 0 := by
    have h1 := congrArg (fun x : l => (x : Ω)) (hy.symm.trans hex)
    simp only [hcoe] at h1
    have hsub : ∀ u v : l, ((u - v : l) : Ω) = (u : Ω) - (v : Ω) := fun _ _ => rfl
    simp only [z, hsub, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [h1, sub_self]
  obtain ⟨⟨d, hd⟩, hdI⟩ := IsLocalization.exist_integer_multiples (M := nonZeroDivisors S.S) Finset.univ z
  have hd0 : ((d : l) : Ω) ≠ 0 := fun h0 =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := l) hd (Subtype.ext h0)
  choose r hr using fun I => hdI I (Finset.mem_univ I)
  have hrz : ∀ I, ((r I : l) : Ω) = ((d : l) : Ω) * (z I : Ω) := by
    intro I; have := congrArg (fun x : l => (x : Ω)) (hr I)
    simp only [Algebra.smul_def] at this
    exact this
  have hr0 := hB.2 (fun I => ((r I : l) : Ω)) (fun I => coe_localization_mem_ambientSubring w S _) (by
    simp only [hrz, mul_pow]
    simp_rw [mul_left_comm _ (((d : l) : Ω) ^ p)]
    rw [← Finset.mul_sum, hz, mul_zero])
  funext I
  have h2 := hr0 I
  rw [hrz] at h2
  have h3 : (z I : Ω) = 0 := (mul_eq_zero.mp h2).resolve_left hd0
  apply Subtype.ext
  have : (y I : Ω) - (b I : Ω) = 0 := h3
  exact sub_eq_zero.mp this

end AbsoluteCoordinates

variable {p}

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinates in
theorem existsHasseCoordinateDistLeDeriv_of_distToPthPowersLeSupDerivation (hK1 : DistToPthPowersLeSupDerivation.{u} p) (hD : FirstHasseOperatorIsDerivation.{u} p) (hH : ExistsHasseOperatorsPreservingChartRing.{u} p) : ExistsHasseCoordinateDistLeDeriv.{u} p := by
  classical
  intro Ω _ _ _ w hc κ l hF hV hT S hB f hf hpos
  let tl : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → l :=
    fun i => ⟨S.absoluteCoords p w i, mem_baseField_of_mem_ambientSubring w S (absoluteCoords_mem_ambientSubring w S i)⟩
  let isLog := logFlags (Desingularization.rationalRank (Desingularization.restrict w l)) S.c S.s
  have hex : ∀ i, ∃ DD : ℕ → Ω → Ω, IsHasseDerivationAlong p w S (S.absoluteCoords p w i) (isLog i) DD ∧
      ∀ k, ∀ g ∈ S.ambientSubring, DD k g ∈ S.ambientSubring :=
    fun i => hH Ω w hc κ l hF hV hT S hB _ _ (isAbsoluteCoordinate_absoluteCoords w S i)
  choose DD hDD hpres using hex
  have hex2 : ∀ i, ∃ Dr : Derivation ℤ l l, ∀ g : l, (g : Ω) ∈ S.ambientSubring → ((Dr g : l) : Ω) = DD i 1 g :=
    fun i => hD Ω w κ l S _ _ (DD i) (hDD i) (hpres i)
  choose Dr hDg using hex2
  have hdual : ∀ i j, Dr i (tl j) = if i = j then (if isLog j = true then tl j else 1) else 0 := by
    intro i j
    apply Subtype.ext
    rw [hDg i (tl j) (absoluteCoords_mem_ambientSubring w S j)]
    obtain ⟨-, -, -, -, hkill, h1, -⟩ := hDD i
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, h1]; split_ifs <;> rfl
    · rw [if_neg hij]
      exact hkill 1 le_rfl _ (absoluteCoords_ne_of_ne w S hB (Ne.symm hij)) (absoluteCoords_eq_boundary_or_param_or_residueCoord w S j)
  have hlog : ∀ i, isLog i = true → Desingularization.restrict w l (tl i) < 1 ∧ tl i ≠ 0 := by
    intro i hi
    obtain ⟨h1, h2⟩ := valuation_absoluteCoords_lt_one_and_ne_zero_of_logFlags w S i hi
    exact ⟨h1, fun h0 => h2 (congrArg Subtype.val h0)⟩
  have hle : ∀ i, Desingularization.restrict w l (tl i) ≤ 1 := fun i => HasseDerivFrobenius.valuation_le_one_of_mem_ambientSubring w S (absoluteCoords_mem_ambientSubring w S i)
  have hk := hK1 l (Desingularization.restrict w l) _ tl isLog (isPBasis_absoluteCoords w S hB) hlog hle Dr hdual ⟨f, mem_baseField_of_mem_ambientSubring w S hf⟩
  have hk' : (⨅ y : l, w (f - (y : Ω) ^ p)) ≤
      Finset.univ.sup (fun i => Desingularization.restrict w l (Dr i ⟨f, mem_baseField_of_mem_ambientSubring w S hf⟩)) := hk
  have hne : (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s))).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sup_empty] at hk'
    exact not_lt_bot (lt_of_lt_of_le hpos hk')
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun i => Desingularization.restrict w l (Dr i ⟨f, mem_baseField_of_mem_ambientSubring w S hf⟩))
  refine ⟨⟨S.absoluteCoords p w i, absoluteCoords_mem_ambientSubring w S i⟩, isLog i, DD i, hDD i, hpres i, ?_⟩
  calc (⨅ y : l, w (f - (y : Ω) ^ p)) ≤ Desingularization.restrict w l (Dr i ⟨f, mem_baseField_of_mem_ambientSubring w S hf⟩) := hk'.trans (le_of_eq hi)
    _ = w (DD i 1 f) := by
      show w ((Dr i ⟨f, mem_baseField_of_mem_ambientSubring w S hf⟩ : l) : Ω) = _
      rw [hDg i _ hf]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
