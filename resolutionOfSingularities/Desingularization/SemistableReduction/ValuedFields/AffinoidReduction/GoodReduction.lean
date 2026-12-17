import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraPowerBounded
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m s : ℕ}
  (P : Subfield H) (w : Fin m → H) (b : Fin s → H) (δ : ℝ)

def IsInSupport (l : H) : Prop := ∃ g : Fin s → H, (∀ i, g i ∈ powerSeries P w ∧ ‖g i‖ ≤ 1) ∧ l = ∑ i, g i * b i

def IsAdmissible (z : H) : Prop := ∃ l, IsInSupport P w b l ∧ ‖z - l‖ ≤ δ

variable {P w b δ}

lemma norm_le_one_of_mem_unitBall (hb : ∀ i, ‖b i‖ ≤ 1) {l : H} (hl : IsInSupport P w b l) : ‖l‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := hl
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hg i).2 (norm_nonneg _) (hb i)

lemma zero_mem_unitBall : IsInSupport P w b 0 := ⟨0, fun _ => ⟨(powerSeries P w).zero_mem, by simp⟩, by simp⟩

lemma add_mem_unitBall {l l' : H} (hl : IsInSupport P w b l) (hl' : IsInSupport P w b l') : IsInSupport P w b (l + l') := by
  obtain ⟨g, hg, rfl⟩ := hl
  obtain ⟨g', hg', rfl⟩ := hl'
  refine ⟨g + g', fun i => ⟨(powerSeries P w).add_mem (hg i).1 (hg' i).1, ?_⟩, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg i).2 (hg' i).2)
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma mul_mem_unitBall {c l : H} (hc : c ∈ powerSeries P w) (hc1 : ‖c‖ ≤ 1) (hl : IsInSupport P w b l) :
    IsInSupport P w b (c * l) := by
  obtain ⟨g, hg, rfl⟩ := hl
  refine ⟨fun i => c * g i, fun i => ⟨(powerSeries P w).mul_mem hc (hg i).1, ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_le_one₀ hc1 (norm_nonneg _) (hg i).2
  · rw [Finset.mul_sum]
    simp only [mul_assoc]

lemma hasGoodReduction_of_mem_unitBall (hδ : 0 ≤ δ) {l : H} (hl : IsInSupport P w b l) : IsAdmissible P w b δ l :=
  ⟨l, hl, by simpa using hδ⟩

lemma hasGoodReduction_add {z z' : H} (h : IsAdmissible P w b δ z) (h' : IsAdmissible P w b δ z') :
    IsAdmissible P w b δ (z + z') := by
  obtain ⟨l, hl, hz⟩ := h
  obtain ⟨l', hl', hz'⟩ := h'
  refine ⟨l + l', add_mem_unitBall hl hl', ?_⟩
  have e : z + z' - (l + l') = (z - l) + (z' - l') := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz hz')

lemma hasGoodReduction_add_of_norm_lt {z e : H} (h : IsAdmissible P w b δ z) (he : ‖e‖ ≤ δ) : IsAdmissible P w b δ (z + e) := by
  obtain ⟨l, hl, hz⟩ := h
  refine ⟨l, hl, ?_⟩
  have e' : z + e - l = (z - l) + e := by ring
  rw [e']
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz he)

lemma hasGoodReduction_mul_left {c z : H} (hc : c ∈ powerSeries P w) (hc1 : ‖c‖ ≤ 1) (h : IsAdmissible P w b δ z) :
    IsAdmissible P w b δ (c * z) := by
  obtain ⟨l, hl, hz⟩ := h
  refine ⟨c * l, mul_mem_unitBall hc hc1 hl, ?_⟩
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans hz

lemma hasGoodReduction_sum (hδ : 0 ≤ δ) {ι : Type*} (t : Finset ι) (z : ι → H)
    (h : ∀ i ∈ t, IsAdmissible P w b δ (z i)) :
    IsAdmissible P w b δ (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasGoodReduction_of_mem_unitBall hδ zero_mem_unitBall
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hasGoodReduction_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (hδ : 0 ≤ δ) (hb : ∀ i, ‖b i‖ ≤ 1) (hbb : ∀ i j, IsAdmissible P w b δ (b i * b j))
include hδ hbb

lemma hasGoodReduction_const_mul {l : H} (hl : IsInSupport P w b l) (i : Fin s) : IsAdmissible P w b δ (b i * l) := by
  obtain ⟨g, hg, rfl⟩ := hl
  rw [Finset.mul_sum]
  refine hasGoodReduction_sum hδ _ _ fun j _ => ?_
  rw [show b i * (g j * b j) = g j * (b i * b j) by ring]
  exact hasGoodReduction_mul_left (hg j).1 (hg j).2 (hbb i j)

lemma hasGoodReduction_mul_of_mem_unitBall {l l' : H} (hl : IsInSupport P w b l) (hl' : IsInSupport P w b l') :
    IsAdmissible P w b δ (l * l') := by
  obtain ⟨g, hg, rfl⟩ := hl
  rw [Finset.sum_mul]
  refine hasGoodReduction_sum hδ _ _ fun i _ => ?_
  rw [mul_assoc]
  exact hasGoodReduction_mul_left (hg i).1 (hg i).2 (hasGoodReduction_const_mul hδ hbb hl' i)

include hb in
lemma hasGoodReduction_mul {z z' : H} (h : IsAdmissible P w b δ z) (h' : IsAdmissible P w b δ z') (hz' : ‖z'‖ ≤ 1) :
    IsAdmissible P w b δ (z * z') := by
  obtain ⟨l, hl, hz⟩ := h
  obtain ⟨l', hl', hzl'⟩ := h'
  have e : z * z' = l * l' + (l * (z' - l') + (z - l) * z') := by ring
  rw [e]
  refine hasGoodReduction_add_of_norm_lt (hasGoodReduction_mul_of_mem_unitBall hδ hbb hl hl') ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_unitBall hb hl)).trans hzl'
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz').trans hz

include hb in
lemma hasGoodReduction_pow {z : H} (hz : IsAdmissible P w b δ z) (hz1 : ‖z‖ ≤ 1) (h1 : IsAdmissible P w b δ 1) (n : ℕ) :
    IsAdmissible P w b δ (z ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact hasGoodReduction_mul hδ hb hbb ih hz hz1

include hb in
lemma hasGoodReduction_prod {r : ℕ} {X : Fin r → H} (hX : ∀ l, IsAdmissible P w b δ (X l)) (hX1 : ∀ l, ‖X l‖ ≤ 1)
    (h1 : IsAdmissible P w b δ 1) (d : Fin r → ℕ) (t : Finset (Fin r)) :
    IsAdmissible P w b δ (∏ i ∈ t, X i ^ d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    refine hasGoodReduction_mul hδ hb hbb (hasGoodReduction_pow hδ hb hbb (hX a) (hX1 a) h1 _) ih ?_
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hX1 i)

include hb in
lemma hasGoodReduction_polynomial {r : ℕ} {X : Fin r → H} (hX : ∀ l, IsAdmissible P w b δ (X l)) (hX1 : ∀ l, ‖X l‖ ≤ 1)
    (h1 : IsAdmissible P w b δ 1) (A : MvPolynomial (Fin r) P) (hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1) :
    IsAdmissible P w b δ (MvPolynomial.eval₂ P.subtype X A) := by
  rw [MvPolynomial.eval₂_eq']
  refine hasGoodReduction_sum hδ _ _ fun I _ => ?_
  exact hasGoodReduction_mul_left (C_mem_powerBounded (A.coeff I).2) (hA I)
    (hasGoodReduction_prod hδ hb hbb hX hX1 h1 (fun i => I i) Finset.univ)

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m s r : ℕ}
  {P : Subfield H} {w : Fin m → H} {b : Fin s → H} {δ : ℝ}

lemma subalgebra_le_tateAlgebra_of_norm_le {X : Fin r → H} (hwT : ∀ i, w i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X) : powerSeries P w ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X := by
  rintro _ ⟨A, rfl⟩
  exact MvPolynomial.eval₂_mem (fun I _ => powerBounded_le_tateAlgebra (C_mem_powerBounded (A.coeff I).2)) fun i => hwT i

lemma hasGoodReduction_of_mem_tateAlgebra {X : Fin r → H} (hG : GaussLemma P X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : ∀ i, ‖b i‖ ≤ 1) (h1 : IsAdmissible P w b δ 1) (hX : ∀ l, IsAdmissible P w b δ (X l))
    (hbb : ∀ i j, IsAdmissible P w b δ (b i * b j)) {y : H} (hy : y ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X) (hy1 : ‖y‖ ≤ 1) :
    IsAdmissible P w b δ y := by
  rw [← SetLike.mem_coe, coe_tateAlgebra, Metric.mem_closure_iff] at hy
  obtain ⟨F, ⟨A, rfl⟩, hF⟩ := hy δ hδ0
  rw [dist_eq_norm] at hF
  have hF1 : ‖MvPolynomial.eval₂ P.subtype X A‖ ≤ 1 := by
    have e : MvPolynomial.eval₂ P.subtype X A = y + (MvPolynomial.eval₂ P.subtype X A - y) := by
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_sub_rev]
    exact hF.le.trans hδ1
  have hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1 := fun I => (gaussNorm_polynomial hG A I).trans hF1
  have hg := hasGoodReduction_polynomial hδ0.le hb hbb hX hG.1 h1 A hA
  have e : y = MvPolynomial.eval₂ P.subtype X A + (y - MvPolynomial.eval₂ P.subtype X A) := by
    ring
  rw [e]
  exact hasGoodReduction_add_of_norm_lt hg hF.le

variable [CompleteSpace H]

theorem exists_decomposition_of_isUnit {X : Fin r → H} (hG : GaussLemma P X) (hwT : ∀ i, w i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X)
    (hbT : ∀ i, b i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X) (hb : ∀ i, ‖b i‖ ≤ 1) {π : H} (hπ : π ∈ P) (hπδ : ‖π‖ = δ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h1 : IsAdmissible P w b δ 1) (hX : ∀ l, IsAdmissible P w b δ (X l))
    (hbb : ∀ i j, IsAdmissible P w b δ (b i * b j)) (y₀ : H) (hy₀ : y₀ ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X) (hy₀1 : ‖y₀‖ ≤ 1) :
    ∃ c : Fin s → H, (∀ i, c i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P w ∧ ‖c i‖ ≤ 1) ∧ y₀ = ∑ i, c i * b i := by
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, norm_zero] at hπδ
    linarith
  have hstep : ∀ y : {y : H // y ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X ∧ ‖y‖ ≤ 1}, ∃ (g : Fin s → H)
      (y' : {y : H // y ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X ∧ ‖y‖ ≤ 1}),
      (∀ i, g i ∈ powerSeries P w ∧ ‖g i‖ ≤ 1) ∧ y.1 = ∑ i, g i * b i + π * y'.1 := by
    intro ⟨y, hyT, hy1⟩
    obtain ⟨l, ⟨g, hg, rfl⟩, hl⟩ := hasGoodReduction_of_mem_tateAlgebra hG hδ0 hδ1.le hb h1 hX hbb hyT hy1
    have hlT : ∑ i, g i * b i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X :=
      Subring.sum_mem _ fun i _ => Subring.mul_mem _ (subalgebra_le_tateAlgebra_of_norm_le hwT (hg i).1) (hbT i)
    refine ⟨g, ⟨π⁻¹ * (y - ∑ i, g i * b i), Subring.mul_mem _
      (powerBounded_le_tateAlgebra (C_mem_powerBounded (P.inv_mem hπ))) (Subring.sub_mem _ hyT hlT), ?_⟩, hg, ?_⟩
    · rw [norm_mul, norm_inv, hπδ, inv_mul_le_iff₀ hδ0, mul_one]
      exact hl
    · simp only
      field_simp
      ring
  choose G Y hG' hY using hstep
  let seq : ℕ → {y : H // y ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X ∧ ‖y‖ ≤ 1} :=
    fun n => Nat.rec ⟨y₀, hy₀, hy₀1⟩ (fun _ z => Y z) n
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
  · refine (isClosed_tateAlgebra).mem_of_tendsto (hsum i).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N => ?_)
    exact powerBounded_le_tateAlgebra (Subring.sum_mem _ fun k _ =>
      Subring.mul_mem _ (Subring.pow_mem _ (C_mem_powerBounded hπ) _) (hG' (seq k) i).1)
  · exact SeriesComposition.norm_tsum_le_of_le zero_le_one fun k =>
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
      have hf : (fun N => ∑ i, (∑ k ∈ Finset.range N, t i k) * b i) =
          fun N => y₀ - π ^ N * (seq N).1 := by
        funext N
        rw [hpart N]
        ring
      rw [hf]
      simpa using (tendsto_const_nhds (x := y₀)).sub hR
    exact tendsto_nhds_unique hT' hT

theorem exists_decomposition {X : Fin r → H} (hPv : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ P, ‖c‖ = ρ) (hG : GaussLemma P X)
    (hwT : ∀ i, w i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X) (hbT : ∀ i, b i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X) (hb : ∀ i, ‖b i‖ ≤ 1)
    (h1 : ∃ l, IsInSupport P w b l ∧ ‖1 - l‖ < 1) (hX : ∀ i, ∃ l, IsInSupport P w b l ∧ ‖X i - l‖ < 1)
    (hbb : ∀ i j, ∃ l, IsInSupport P w b l ∧ ‖b i * b j - l‖ < 1) :
    ∀ y ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X, ∃ c : Fin s → H, (∀ i, c i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P w ∧ ‖c i‖ ≤ ‖y‖) ∧ y = ∑ i, c i * b i := by
  classical
  let z : Unit ⊕ Fin r ⊕ (Fin s × Fin s) → H := fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl l) => X l
    | Sum.inr (Sum.inr ij) => b ij.1 * b ij.2
  have hz : ∀ i, ∃ l, IsInSupport P w b l ∧ ‖z i - l‖ < 1 := by
    rintro (_ | l | ij)
    · exact h1
    · exact hX l
    · exact hbb ij.1 ij.2
  choose L hL hLz using hz
  set e := fun i => ‖z i - L i‖
  set δ := max (1/2 : ℝ) (Finset.univ.sup' ⟨Sum.inl (), Finset.mem_univ _⟩ e) with hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt (by norm_num) ((Finset.sup'_lt_iff _).2 fun i _ => hLz i)
  have hgood : ∀ i, IsAdmissible P w b δ (z i) := fun i =>
    ⟨L i, hL i, (Finset.le_sup' e (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  obtain ⟨π, hπ, hπδ⟩ := hPv δ hδ0.le
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨0, fun i => ⟨(Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P w).zero_mem, by simp⟩, by simp [hy0]⟩
  obtain ⟨l, hl, hly⟩ := hPv ‖y‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by
    intro h
    rw [h, norm_zero] at hly
    exact hy0 (norm_eq_zero.1 hly.symm)
  have hy' : l⁻¹ * y ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra P X := Subring.mul_mem _ (powerBounded_le_tateAlgebra (C_mem_powerBounded (P.inv_mem hl))) hy
  have hy'1 : ‖l⁻¹ * y‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hly, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  obtain ⟨c, hc, hyc⟩ := exists_decomposition_of_isUnit hG hwT hbT hb hπ hπδ hδ0 hδ1 (hgood (Sum.inl ()))
    (fun l => hgood (Sum.inr (Sum.inl l))) (fun i j => hgood (Sum.inr (Sum.inr (i, j)))) _ hy' hy'1
  refine ⟨fun i => l * c i, fun i => ⟨Subring.mul_mem _ (powerBounded_le_tateAlgebra (C_mem_powerBounded hl)) (hc i).1, ?_⟩, ?_⟩
  · rw [norm_mul, hly]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc i).2
  · have hyl : y = l * (l⁻¹ * y) := by field_simp
    rw [hyl, hyc, Finset.mul_sum]
    simp only [mul_assoc]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
