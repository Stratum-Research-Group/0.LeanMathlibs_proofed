import Desingularization.SemistableReduction.OrthonormalFrames.TateClosure
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.TateClosure

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m s : ℕ}
  (P : Subfield H) (w : Fin m → H) (b : Fin s → H) (δ : ℝ)

def IsIntegralPolyCombination (l : H) : Prop := ∃ g : Fin s → H, (∀ i, g i ∈ polynomialValues P w ∧ ‖g i‖ ≤ 1) ∧ l = ∑ i, g i * b i

def IsApproxByIntegralCombination (z : H) : Prop := ∃ l, IsIntegralPolyCombination P w b l ∧ ‖z - l‖ ≤ δ

variable {P w b δ}

lemma norm_le_one_of_isIntegralPolyCombination (hb : ∀ i, ‖b i‖ ≤ 1) {l : H} (hl : IsIntegralPolyCombination P w b l) : ‖l‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := hl
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hg i).2 (norm_nonneg _) (hb i)

lemma isIntegralPolyCombination_zero : IsIntegralPolyCombination P w b 0 := ⟨0, fun _ => ⟨(polynomialValues P w).zero_mem, by simp⟩, by simp⟩

lemma isIntegralPolyCombination_add {l l' : H} (hl : IsIntegralPolyCombination P w b l) (hl' : IsIntegralPolyCombination P w b l') : IsIntegralPolyCombination P w b (l + l') := by
  obtain ⟨g, hg, rfl⟩ := hl
  obtain ⟨g', hg', rfl⟩ := hl'
  refine ⟨g + g', fun i => ⟨(polynomialValues P w).add_mem (hg i).1 (hg' i).1, ?_⟩, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg i).2 (hg' i).2)
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma isIntegralPolyCombination_mul_left {c l : H} (hc : c ∈ polynomialValues P w) (hc1 : ‖c‖ ≤ 1) (hl : IsIntegralPolyCombination P w b l) : IsIntegralPolyCombination P w b (c * l) := by
  obtain ⟨g, hg, rfl⟩ := hl
  refine ⟨fun i => c * g i, fun i => ⟨(polynomialValues P w).mul_mem hc (hg i).1, ?_⟩, ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ hc1 (norm_nonneg _) (hg i).2
  · rw [Finset.mul_sum]; simp only [mul_assoc]

lemma isApproxByIntegralCombination_of_isIntegralPoly (hδ : 0 ≤ δ) {l : H} (hl : IsIntegralPolyCombination P w b l) : IsApproxByIntegralCombination P w b δ l := ⟨l, hl, by simpa using hδ⟩

lemma isApproxByIntegralCombination_add {z z' : H} (h : IsApproxByIntegralCombination P w b δ z) (h' : IsApproxByIntegralCombination P w b δ z') : IsApproxByIntegralCombination P w b δ (z + z') := by
  obtain ⟨l, hl, hz⟩ := h
  obtain ⟨l', hl', hz'⟩ := h'
  refine ⟨l + l', isIntegralPolyCombination_add hl hl', ?_⟩
  have : z + z' - (l + l') = (z - l) + (z' - l') := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz hz')

lemma isApproxByIntegralCombination_add_of_norm_le {z e : H} (h : IsApproxByIntegralCombination P w b δ z) (he : ‖e‖ ≤ δ) : IsApproxByIntegralCombination P w b δ (z + e) := by
  obtain ⟨l, hl, hz⟩ := h
  refine ⟨l, hl, ?_⟩
  have : z + e - l = (z - l) + e := by ring
  rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz he)

lemma isApproxByIntegralCombination_mul_left {c z : H} (hc : c ∈ polynomialValues P w) (hc1 : ‖c‖ ≤ 1) (h : IsApproxByIntegralCombination P w b δ z) :
    IsApproxByIntegralCombination P w b δ (c * z) := by
  obtain ⟨l, hl, hz⟩ := h
  refine ⟨c * l, isIntegralPolyCombination_mul_left hc hc1 hl, ?_⟩
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hz

lemma isApproxByIntegralCombination_sum (hδ : 0 ≤ δ) {ι : Type*} (t : Finset ι) (z : ι → H) (h : ∀ i ∈ t, IsApproxByIntegralCombination P w b δ (z i)) :
    IsApproxByIntegralCombination P w b δ (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isApproxByIntegralCombination_of_isIntegralPoly hδ isIntegralPolyCombination_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isApproxByIntegralCombination_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (hδ : 0 ≤ δ) (hb : ∀ i, ‖b i‖ ≤ 1) (hbb : ∀ i j, IsApproxByIntegralCombination P w b δ (b i * b j))
include hδ hbb

lemma isApproxByIntegralCombination_basis_mul {l : H} (hl : IsIntegralPolyCombination P w b l) (i : Fin s) : IsApproxByIntegralCombination P w b δ (b i * l) := by
  obtain ⟨g, hg, rfl⟩ := hl
  rw [Finset.mul_sum]
  refine isApproxByIntegralCombination_sum hδ _ _ fun j _ => ?_
  rw [show b i * (g j * b j) = g j * (b i * b j) by ring]
  exact isApproxByIntegralCombination_mul_left (hg j).1 (hg j).2 (hbb i j)

lemma isApproxByIntegralCombination_mul_of_isIntegralPoly {l l' : H} (hl : IsIntegralPolyCombination P w b l) (hl' : IsIntegralPolyCombination P w b l') : IsApproxByIntegralCombination P w b δ (l * l') := by
  obtain ⟨g, hg, rfl⟩ := hl
  rw [Finset.sum_mul]
  refine isApproxByIntegralCombination_sum hδ _ _ fun i _ => ?_
  rw [mul_assoc]
  exact isApproxByIntegralCombination_mul_left (hg i).1 (hg i).2 (isApproxByIntegralCombination_basis_mul hδ hbb hl' i)

include hb in
lemma isApproxByIntegralCombination_mul {z z' : H} (h : IsApproxByIntegralCombination P w b δ z) (h' : IsApproxByIntegralCombination P w b δ z') (hz' : ‖z'‖ ≤ 1) :
    IsApproxByIntegralCombination P w b δ (z * z') := by
  obtain ⟨l, hl, hz⟩ := h
  obtain ⟨l', hl', hzl'⟩ := h'
  have e : z * z' = l * l' + (l * (z' - l') + (z - l) * z') := by ring
  rw [e]
  refine isApproxByIntegralCombination_add_of_norm_le (isApproxByIntegralCombination_mul_of_isIntegralPoly hδ hbb hl hl') ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegralPolyCombination hb hl)).trans hzl'
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hz').trans hz

include hb in
lemma isApproxByIntegralCombination_pow {z : H} (hz : IsApproxByIntegralCombination P w b δ z) (hz1 : ‖z‖ ≤ 1) (h1 : IsApproxByIntegralCombination P w b δ 1) (n : ℕ) :
    IsApproxByIntegralCombination P w b δ (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ]; exact isApproxByIntegralCombination_mul hδ hb hbb ih hz hz1

include hb in
lemma isApproxByIntegralCombination_prod_pow {r : ℕ} {X : Fin r → H} (hX : ∀ l, IsApproxByIntegralCombination P w b δ (X l)) (hX1 : ∀ l, ‖X l‖ ≤ 1)
    (h1 : IsApproxByIntegralCombination P w b δ 1) (d : Fin r → ℕ) (t : Finset (Fin r)) :
    IsApproxByIntegralCombination P w b δ (∏ i ∈ t, X i ^ d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    refine isApproxByIntegralCombination_mul hδ hb hbb (isApproxByIntegralCombination_pow hδ hb hbb (hX a) (hX1 a) h1 _) ih ?_
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hX1 i)

include hb in
lemma isApproxByIntegralCombination_eval₂ {r : ℕ} {X : Fin r → H} (hX : ∀ l, IsApproxByIntegralCombination P w b δ (X l)) (hX1 : ∀ l, ‖X l‖ ≤ 1)
    (h1 : IsApproxByIntegralCombination P w b δ 1) (A : MvPolynomial (Fin r) P) (hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1) :
    IsApproxByIntegralCombination P w b δ (MvPolynomial.eval₂ P.subtype X A) := by
  rw [MvPolynomial.eval₂_eq']
  refine isApproxByIntegralCombination_sum hδ _ _ fun I _ => ?_
  exact isApproxByIntegralCombination_mul_left (mem_polynomialValues_of_mem (A.coeff I).2) (hA I)
    (isApproxByIntegralCombination_prod_pow hδ hb hbb hX hX1 h1 (fun i => I i) Finset.univ)

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m s r : ℕ}
  {P : Subfield H} {w : Fin m → H} {b : Fin s → H} {δ : ℝ}

lemma polynomialValues_le_tateClosure {X : Fin r → H} (hwT : ∀ i, w i ∈ tateClosure P X) : polynomialValues P w ≤ tateClosure P X := by
  rintro _ ⟨A, rfl⟩
  exact MvPolynomial.eval₂_mem (fun I _ => Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues_le_tateClosure (mem_polynomialValues_of_mem (A.coeff I).2)) fun i => hwT i

lemma isApproxByIntegralCombination_of_mem_tateClosure {X : Fin r → H} (hG : IsGaussVariables P X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (h1 : IsApproxByIntegralCombination P w b δ 1) (hX : ∀ l, IsApproxByIntegralCombination P w b δ (X l))
    (hbb : ∀ i j, IsApproxByIntegralCombination P w b δ (b i * b j)) {y : H} (hy : y ∈ tateClosure P X) (hy1 : ‖y‖ ≤ 1) :
    IsApproxByIntegralCombination P w b δ y := by
  rw [← SetLike.mem_coe, coe_tateClosure_eq_closure, Metric.mem_closure_iff] at hy
  obtain ⟨F, ⟨A, rfl⟩, hF⟩ := hy δ hδ0
  rw [dist_eq_norm] at hF
  have hF1 : ‖MvPolynomial.eval₂ P.subtype X A‖ ≤ 1 := by
    have e : MvPolynomial.eval₂ P.subtype X A = y + (MvPolynomial.eval₂ P.subtype X A - y) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_sub_rev]; exact hF.le.trans hδ1
  have hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1 := fun I => (norm_coeff_le_norm_eval₂_of_isGaussVariables hG A I).trans hF1
  have hg := isApproxByIntegralCombination_eval₂ hδ0.le hb hbb hX hG.1 h1 A hA
  have e : y = MvPolynomial.eval₂ P.subtype X A + (y - MvPolynomial.eval₂ P.subtype X A) := by ring
  rw [e]
  exact isApproxByIntegralCombination_add_of_norm_le hg hF.le

variable [CompleteSpace H]

theorem exists_sum_mul_eq_of_mem_tateClosure_of_norm_le_one {X : Fin r → H} (hG : IsGaussVariables P X) (hwT : ∀ i, w i ∈ tateClosure P X)
    (hbT : ∀ i, b i ∈ tateClosure P X) (hb : ∀ i, ‖b i‖ ≤ 1) {π : H} (hπ : π ∈ P) (hπδ : ‖π‖ = δ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h1 : IsApproxByIntegralCombination P w b δ 1) (hX : ∀ l, IsApproxByIntegralCombination P w b δ (X l))
    (hbb : ∀ i j, IsApproxByIntegralCombination P w b δ (b i * b j)) (y₀ : H) (hy₀ : y₀ ∈ tateClosure P X) (hy₀1 : ‖y₀‖ ≤ 1) :
    ∃ c : Fin s → H, (∀ i, c i ∈ tateClosure P w ∧ ‖c i‖ ≤ 1) ∧ y₀ = ∑ i, c i * b i := by
  have hπ0 : π ≠ 0 := by intro h; rw [h, norm_zero] at hπδ; linarith
  have hstep : ∀ y : {y : H // y ∈ tateClosure P X ∧ ‖y‖ ≤ 1}, ∃ (g : Fin s → H)
      (y' : {y : H // y ∈ tateClosure P X ∧ ‖y‖ ≤ 1}),
      (∀ i, g i ∈ polynomialValues P w ∧ ‖g i‖ ≤ 1) ∧ y.1 = ∑ i, g i * b i + π * y'.1 := by
    intro ⟨y, hyT, hy1⟩
    obtain ⟨l, ⟨g, hg, rfl⟩, hl⟩ := isApproxByIntegralCombination_of_mem_tateClosure hG hδ0 hδ1.le hb h1 hX hbb hyT hy1
    have hlT : ∑ i, g i * b i ∈ tateClosure P X :=
      Subring.sum_mem _ fun i _ => Subring.mul_mem _ (polynomialValues_le_tateClosure hwT (hg i).1) (hbT i)
    refine ⟨g, ⟨π⁻¹ * (y - ∑ i, g i * b i), Subring.mul_mem _
      (Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues_le_tateClosure (mem_polynomialValues_of_mem (P.inv_mem hπ))) (Subring.sub_mem _ hyT hlT), ?_⟩, hg, ?_⟩
    · rw [norm_mul, norm_inv, hπδ, inv_mul_le_iff₀ hδ0, mul_one]; exact hl
    · simp only; field_simp; ring
  choose G Y hG' hY using hstep
  let seq : ℕ → {y : H // y ∈ tateClosure P X ∧ ‖y‖ ≤ 1} := fun n => Nat.rec ⟨y₀, hy₀, hy₀1⟩ (fun _ z => Y z) n
  have hseq : ∀ n, seq (n + 1) = Y (seq n) := fun n => rfl
  set t : Fin s → ℕ → H := fun i k => π ^ k * G (seq k) i with ht
  have hnorm : ∀ i k, ‖t i k‖ ≤ δ ^ k := fun i k => by
    rw [ht, norm_mul, norm_pow, hπδ]
    exact mul_le_of_le_one_right (by positivity) (hG' (seq k) i).2
  have hsum : ∀ i, Summable (t i) := fun i =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one hδ0.le hδ1) (hnorm i)
  have hpart : ∀ N, y₀ = ∑ i, (∑ k ∈ Finset.range N, t i k) * b i + π ^ N * (seq N).1 := by
    intro N
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      rw [ih, hY (seq N), ← hseq]
      simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, ht, pow_succ]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      ring
  refine ⟨fun i => ∑' k, t i k, fun i => ⟨?_, ?_⟩, ?_⟩
  · refine (isClosed_tateClosure).mem_of_tendsto (hsum i).hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    refine Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues_le_tateClosure (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (Subring.pow_mem _ (mem_polynomialValues_of_mem hπ) _)
      (hG' (seq k) i).1)
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le zero_le_one fun k =>
      (hnorm i k).trans (pow_le_one₀ hδ0.le hδ1.le)
  · have hT : Tendsto (fun N => ∑ i, (∑ k ∈ Finset.range N, t i k) * b i) atTop
        (𝓝 (∑ i, (∑' k, t i k) * b i)) :=
      tendsto_finsetSum _ fun i _ => ((hsum i).hasSum.tendsto_sum_nat).mul_const _
    have hR : Tendsto (fun N => π ^ N * (seq N).1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1)
      rw [norm_mul, norm_pow, hπδ]
      exact mul_le_of_le_one_right (by positivity) (seq N).2.2
    have hT' : Tendsto (fun N => ∑ i, (∑ k ∈ Finset.range N, t i k) * b i) atTop (𝓝 y₀) := by
      have : (fun N => ∑ i, (∑ k ∈ Finset.range N, t i k) * b i) =
          fun N => y₀ - π ^ N * (seq N).1 := by
        funext N; rw [hpart N]; ring
      rw [this]; simpa using (tendsto_const_nhds (x := y₀)).sub hR
    exact tendsto_nhds_unique hT' hT

theorem exists_sum_mul_eq_of_mem_tateClosure {X : Fin r → H} (hPv : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ P, ‖c‖ = ρ) (hG : IsGaussVariables P X)
    (hwT : ∀ i, w i ∈ tateClosure P X) (hbT : ∀ i, b i ∈ tateClosure P X) (hb : ∀ i, ‖b i‖ ≤ 1)
    (h1 : ∃ l, IsIntegralPolyCombination P w b l ∧ ‖1 - l‖ < 1) (hX : ∀ i, ∃ l, IsIntegralPolyCombination P w b l ∧ ‖X i - l‖ < 1)
    (hbb : ∀ i j, ∃ l, IsIntegralPolyCombination P w b l ∧ ‖b i * b j - l‖ < 1) :
    ∀ y ∈ tateClosure P X, ∃ c : Fin s → H, (∀ i, c i ∈ tateClosure P w ∧ ‖c i‖ ≤ ‖y‖) ∧ y = ∑ i, c i * b i := by
  classical
  let z : Unit ⊕ Fin r ⊕ (Fin s × Fin s) → H := fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl l) => X l
    | Sum.inr (Sum.inr ij) => b ij.1 * b ij.2
  have hz : ∀ i, ∃ l, IsIntegralPolyCombination P w b l ∧ ‖z i - l‖ < 1 := by
    rintro (_ | l | ij)
    · exact h1
    · exact hX l
    · exact hbb ij.1 ij.2
  choose L hL hLz using hz
  set e := fun i => ‖z i - L i‖
  set δ := max (1/2 : ℝ) (Finset.univ.sup' ⟨Sum.inl (), Finset.mem_univ _⟩ e) with hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt (by norm_num) ((Finset.sup'_lt_iff _).2 fun i _ => hLz i)
  have hgood : ∀ i, IsApproxByIntegralCombination P w b δ (z i) := fun i =>
    ⟨L i, hL i, (Finset.le_sup' e (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  obtain ⟨π, hπ, hπδ⟩ := hPv δ hδ0.le
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨0, fun i => ⟨(tateClosure P w).zero_mem, by simp⟩, by simp [hy0]⟩
  obtain ⟨l, hl, hly⟩ := hPv ‖y‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by intro h; rw [h, norm_zero] at hly; exact hy0 (norm_eq_zero.1 hly.symm)
  have hy' : l⁻¹ * y ∈ tateClosure P X := Subring.mul_mem _ (Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues_le_tateClosure (mem_polynomialValues_of_mem (P.inv_mem hl))) hy
  have hy'1 : ‖l⁻¹ * y‖ ≤ 1 := by rw [norm_mul, norm_inv, hly, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  obtain ⟨c, hc, hyc⟩ := exists_sum_mul_eq_of_mem_tateClosure_of_norm_le_one hG hwT hbT hb hπ hπδ hδ0 hδ1 (hgood (Sum.inl ()))
    (fun l => hgood (Sum.inr (Sum.inl l))) (fun i j => hgood (Sum.inr (Sum.inr (i, j)))) _ hy' hy'1
  refine ⟨fun i => l * c i, fun i => ⟨Subring.mul_mem _ (Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues_le_tateClosure (mem_polynomialValues_of_mem hl)) (hc i).1, ?_⟩, ?_⟩
  · rw [norm_mul, hly]; exact mul_le_of_le_one_right (norm_nonneg _) (hc i).2
  · have : y = l * (l⁻¹ * y) := by field_simp
    rw [this, hyc, Finset.mul_sum]
    simp only [mul_assoc]

end
end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
