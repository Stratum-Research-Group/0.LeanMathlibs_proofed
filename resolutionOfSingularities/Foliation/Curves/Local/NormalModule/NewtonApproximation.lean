import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions

open Polynomial Filter
open scoped Topology

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure HenselRootForm (K E : IntermediateField k Ω) (hKE : K ≤ E) (h : E) where
  poly : K[X]
  num : K[X]
  den : K[X]
  η : E
  monic : poly.Monic
  coeff_nonneg : ∀ i, 0 ≤ addVal ((poly.coeff i : K) : Ω)
  eval_zero_pos : 0 < addVal ((poly.eval 0 : K) : Ω)
  nu_derivative_eval_zero : addVal (((derivative poly).eval 0 : K) : Ω) = 0
  eta_pos : 0 < addVal (η : Ω)
  root : poly.eval₂ (IntermediateField.inclusion hKE : K →+* E) η = 0
  den_eval_ne_zero : den.eval₂ (IntermediateField.inclusion hKE : K →+* E) η ≠ 0
  eq_num_div_den : h = num.eval₂ (IntermediateField.inclusion hKE : K →+* E) η /
                den.eval₂ (IntermediateField.inclusion hKE : K →+* E) η

noncomputable def newtonSeq {K : IntermediateField k Ω} (F : K[X]) : ℕ → K
  | 0 => 0
  | n + 1 => newtonSeq F n - F.eval (newtonSeq F n) / (derivative F).eval (newtonSeq F n)

lemma nu_nonneg_iff_norm_le_one (a : Ω) : 0 ≤ addVal a ↔ ‖a‖ ≤ 1 := by
  unfold addVal
  split_ifs with ha
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonneg]
    exact Real.log_nonpos_iff hpos.le

lemma nu_pos_iff_norm_lt_one (a : Ω) : 0 < addVal a ↔ ‖a‖ < 1 := by
  unfold addVal
  split_ifs with ha
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff, neg_pos]
    exact Real.log_neg_iff hpos

lemma nu_eq_zero_iff_norm_eq_one (a : Ω) : addVal a = 0 ↔ ‖a‖ = 1 := by
  rw [le_antisymm_iff, ← not_lt, nu_pos_iff_norm_lt_one, nu_nonneg_iff_norm_le_one, not_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; exact ⟨h.ge, h.le⟩

lemma nu_eq_of_norm_eq {a b : Ω} (h : ‖a‖ = ‖b‖) : addVal a = addVal b := by
  have hab : a = 0 ↔ b = 0 := by rw [← norm_eq_zero, h, norm_eq_zero]
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha, if_pos (hab.1 ha)]
  · rw [if_neg ha, if_neg (fun hb => ha (hab.2 hb)), h]

lemma lt_nu_of_norm_lt_exp {a : Ω} {N : ℝ} (h : ‖a‖ < Real.exp (-N)) : (N : EReal) < addVal a := by
  unfold addVal
  split_ifs with ha
  · exact EReal.coe_lt_top N
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [EReal.coe_lt_coe_iff]
    have := (Real.log_lt_iff_lt_exp hpos).2 h
    linarith

lemma two_mul_nu_le_of_norm_le_sq {a b : Ω} (h : ‖b‖ ≤ ‖a‖ ^ 2) : 2 * addVal a ≤ addVal b := by
  by_cases hb : b = 0
  · simp [addVal, hb]
  have ha : a ≠ 0 := by
    rintro rfl
    exact hb (norm_eq_zero.1 (le_antisymm (by simpa using h) (norm_nonneg _)))
  have hpa : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hpb : 0 < ‖b‖ := norm_pos_iff.2 hb
  unfold addVal
  rw [if_neg ha, if_neg hb, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
    EReal.coe_le_coe_iff]
  have := Real.log_le_log hpb h
  rw [Real.log_pow] at this
  push_cast at this
  linarith

lemma tendsto_nu_nhds_top {α : Type*} {l : Filter α} {g : α → Ω} (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun a => addVal (g a)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro N
  have := hg.norm
  rw [norm_zero] at this
  filter_upwards [this.eventually (gt_mem_nhds (Real.exp_pos (-N)))] with a ha
  exact lt_nu_of_norm_lt_exp ha

lemma eventually_norm_lt_of_tendsto_zero {α : Type*} {l : Filter α} {g : α → Ω} (hg : Tendsto g l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in l, ‖g a‖ < ε := by
  have := hg.norm
  rw [norm_zero] at this
  exact this.eventually (gt_mem_nhds hε)

lemma norm_sub_le_max_ultrametric (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_add_eq_one_of_lt_one {a b : Ω} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [ha]; exact hb.ne'), ha]
  exact max_eq_left hb.le

lemma norm_eval_le_of_coeff_le {p : Polynomial Ω} {B : ℝ} (hB : 0 ≤ B) (hp : ∀ i, ‖p.coeff i‖ ≤ B) {x : Ω}
    (hx : ‖x‖ ≤ 1) : ‖p.eval x‖ ≤ B := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB (fun i _ => ?_)
  rw [norm_mul, norm_pow]
  calc ‖p.coeff i‖ * ‖x‖ ^ i ≤ B * 1 :=
        mul_le_mul (hp i) (pow_le_one₀ (norm_nonneg _) hx) (by positivity) hB
    _ = B := mul_one B

lemma norm_sum_pow_mul_pow_le_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_)
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity) (pow_le_one₀ (norm_nonneg _) hy)

lemma norm_eval_sub_le_of_coeff_le {p : Polynomial Ω} {B : ℝ} (hB : 0 ≤ B) (hp : ∀ i, ‖p.coeff i‖ ≤ B) {x y : Ω}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖p.eval x - p.eval y‖ ≤ B * ‖x - y‖ := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => ?_)
  rw [← mul_sub, ← geom_sum₂_mul, norm_mul, norm_mul]
  calc ‖p.coeff i‖ * (‖∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)‖ * ‖x - y‖)
      ≤ B * (1 * ‖x - y‖) :=
        mul_le_mul (hp i) (mul_le_mul_of_nonneg_right (norm_sum_pow_mul_pow_le_one hx hy i) (norm_nonneg _))
          (by positivity) hB
    _ = B * ‖x - y‖ := by ring

lemma norm_coeff_derivative_le_of_le {p : Polynomial Ω} {B : ℝ} (hp : ∀ i, ‖p.coeff i‖ ≤ B) (i : ℕ) :
    ‖(derivative p).coeff i‖ ≤ B := by
  rw [coeff_derivative, norm_mul]
  have h1 : ‖((i : Ω) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one Ω (i + 1)
    push_cast at this
    exact this
  calc ‖p.coeff (i + 1)‖ * ‖(i : Ω) + 1‖ ≤ B * 1 :=
        mul_le_mul (hp _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hp 0))
    _ = B := mul_one B

lemma exists_one_le_coeff_bound (p : Polynomial Ω) : ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ‖p.coeff i‖ ≤ B := by
  refine ⟨1 + ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖, ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  · have hS : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    by_cases hi : i ≤ p.natDegree
    · have := Finset.single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (_root_.not_le.1 hi), norm_zero]
      linarith

lemma eval_add_eq_taylor_second_order {p : Polynomial Ω} (hp : ∀ i, ‖p.coeff i‖ ≤ 1) {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ c : Ω, ‖c‖ ≤ 1 ∧
      p.eval (x + y) = p.eval x + (derivative p).eval x * y + c * y ^ 2 := by
  let T : Subring Ω := (NormedField.valuation (K := Ω)).integer
  have memT : ∀ z : Ω, z ∈ T ↔ ‖z‖ ≤ 1 := fun z => by
    show NormedField.valuation z ≤ 1 ↔ _
    rw [← NNReal.coe_le_coe]
    rfl
  have hcs : (p.coeffs : Set Ω) ⊆ T := by
    intro z hz
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hz
    exact (memT _).2 (hp n)
  have hq : (p.toSubring T hcs).map T.subtype = p := map_toSubring p T hcs
  have key : ∀ (g : T[X]) (z : T), (g.map T.subtype).eval (z : Ω) = ((g.eval z : T) : Ω) :=
    fun g z => by rw [eval_map]; exact eval₂_at_apply T.subtype z
  set x' : T := ⟨x, (memT x).2 hx⟩
  set y' : T := ⟨y, (memT y).2 hy⟩
  obtain ⟨c, hc⟩ := binomExpansion (p.toSubring T hcs) x' y'
  refine ⟨c, (memT c).1 c.2, ?_⟩
  have e1 : p.eval (x + y) = (((p.toSubring T hcs).eval (x' + y') : T) : Ω) := by
    rw [← key, hq]; rfl
  have e2 : p.eval x = (((p.toSubring T hcs).eval x' : T) : Ω) := by rw [← key, hq]
  have e3 : (derivative p).eval x = (((derivative (p.toSubring T hcs)).eval x' : T) : Ω) := by
    rw [← key, ← derivative_map, hq]
  rw [e1, e2, e3, hc]
  push_cast
  rfl

section Newton

variable {f : Polynomial Ω}

lemma norm_derivative_eval_eq_one (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (hf1 : ‖(derivative f).eval 0‖ = 1) {z : Ω}
    (hz : ‖z‖ < 1) : ‖(derivative f).eval z‖ = 1 := by
  have hL := norm_eval_sub_le_of_coeff_le zero_le_one (norm_coeff_derivative_le_of_le hf) hz.le
    (by simp : ‖(0 : Ω)‖ ≤ 1)
  rw [sub_zero, one_mul] at hL
  have : (derivative f).eval z = (derivative f).eval 0 + ((derivative f).eval z - (derivative f).eval 0) := by ring
  rw [this]
  exact norm_add_eq_one_of_lt_one hf1 (lt_of_le_of_lt hL hz)

lemma newtonStep_norm_lt_one_and_eval_le_sq (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (hf1 : ‖(derivative f).eval 0‖ = 1) {x : Ω}
    (hx : ‖x‖ < 1) (hfx : ‖f.eval x‖ < 1) :
    ‖x - f.eval x / (derivative f).eval x‖ < 1 ∧
      ‖f.eval (x - f.eval x / (derivative f).eval x)‖ ≤ ‖f.eval x‖ ^ 2 := by
  have hu := norm_derivative_eval_eq_one hf hf1 hx
  have hu0 : (derivative f).eval x ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
  set δ := -(f.eval x / (derivative f).eval x) with hδdef
  have hδ : ‖δ‖ = ‖f.eval x‖ := by rw [hδdef, norm_neg, norm_div, hu, div_one]
  have hxδ : x - f.eval x / (derivative f).eval x = x + δ := by rw [hδdef]; ring
  obtain ⟨c, hc, hT⟩ := eval_add_eq_taylor_second_order hf hx.le (hδ ▸ hfx.le)
  rw [hxδ]
  constructor
  · calc ‖x + δ‖ ≤ max ‖x‖ ‖δ‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt hx (hδ ▸ hfx)
  · have h0 : f.eval x + (derivative f).eval x * δ = 0 := by
      rw [hδdef]; field_simp; ring
    rw [hT, h0, zero_add, norm_mul, norm_pow, hδ]
    calc ‖c‖ * ‖f.eval x‖ ^ 2 ≤ 1 * ‖f.eval x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ‖f.eval x‖ ^ 2 := one_mul _

lemma norm_root_sub_eq_norm_eval (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (hf1 : ‖(derivative f).eval 0‖ = 1) {η : Ω}
    (hη : ‖η‖ < 1) (hroot : f.eval η = 0) {x : Ω} (hx : ‖x‖ < 1) :
    ‖η - x‖ = ‖f.eval x‖ := by
  set y := x - η with hy
  have hy1 : ‖y‖ < 1 := lt_of_le_of_lt (norm_sub_le_max_ultrametric x η) (max_lt hx hη)
  obtain ⟨c, hc, hT⟩ := eval_add_eq_taylor_second_order hf hη.le hy1.le
  have hxy : η + y = x := by rw [hy]; ring
  rw [hxy, hroot, zero_add] at hT
  have hfac : f.eval x = y * ((derivative f).eval η + c * y) := by rw [hT]; ring
  have hcy : ‖c * y‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy1
  rw [hfac, norm_mul, norm_add_eq_one_of_lt_one (norm_derivative_eval_eq_one hf hf1 hη) hcy, mul_one, hy, norm_sub_rev]

lemma norm_eval_newtonSeq_iterate_le_pow_two_pow (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (hf1 : ‖(derivative f).eval 0‖ = 1)
    (hf0 : ‖f.eval 0‖ < 1) (x : ℕ → Ω) (hx0 : x 0 = 0)
    (hxs : ∀ n, x (n + 1) = x n - f.eval (x n) / (derivative f).eval (x n)) (n : ℕ) :
    ‖x n‖ < 1 ∧ ‖f.eval (x n)‖ ≤ ‖f.eval 0‖ ^ (2 ^ n) := by
  induction n with
  | zero => simp [hx0]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hlt : ‖f.eval (x n)‖ < 1 :=
      lt_of_le_of_lt h2 (pow_lt_one₀ (norm_nonneg _) hf0 (by positivity))
    obtain ⟨s1, s2⟩ := newtonStep_norm_lt_one_and_eval_le_sq hf hf1 h1 hlt
    rw [hxs n]
    refine ⟨s1, s2.trans ?_⟩
    calc ‖f.eval (x n)‖ ^ 2 ≤ (‖f.eval 0‖ ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = ‖f.eval 0‖ ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

lemma pow_two_pow_le_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) : r ^ (2 ^ n) ≤ r ^ n :=
  pow_le_pow_of_le_one hr0 hr.le (Nat.lt_two_pow_self).le

lemma tendsto_zero_of_le_pow_two_pow {a : ℕ → Ω} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {C : ℝ} (hCn : 0 ≤ C)
    (h : ∀ n, ‖a n‖ ≤ C * r ^ (2 ^ n)) : Tendsto a atTop (𝓝 0) := by
  have hC : Tendsto (fun n : ℕ => C * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul C
  refine squeeze_zero_norm' ?_ hC
  exact Eventually.of_forall (fun n =>
    (h n).trans (mul_le_mul_of_nonneg_left (pow_two_pow_le_pow hr0 hr n) hCn))

end Newton

section Casts

variable {K : IntermediateField k Ω}

lemma coe_eval_eq_eval_map (p : K[X]) (a : K) :
    ((p.eval a : K) : Ω) = (p.map (algebraMap K Ω)).eval (a : Ω) := by
  rw [eval_map]; exact (eval₂_at_apply (algebraMap K Ω) a).symm

lemma coe_newtonSeq_zero (F : K[X]) : ((newtonSeq F 0 : K) : Ω) = 0 := by simp [newtonSeq]

lemma coe_newtonSeq_succ (F : K[X]) (n : ℕ) :
    ((newtonSeq F (n + 1) : K) : Ω) = (newtonSeq F n : Ω) -
      (F.map (algebraMap K Ω)).eval (newtonSeq F n : Ω) /
        (derivative (F.map (algebraMap K Ω))).eval (newtonSeq F n : Ω) := by
  rw [derivative_map, ← coe_eval_eq_eval_map, ← coe_eval_eq_eval_map, newtonSeq]
  push_cast
  rfl

end Casts

lemma tendsto_derivative_correction_seq {f fθ f'θ : Polynomial Ω} {B r : ℝ} (hB : 1 ≤ B) (hr0 : 0 ≤ r) (hr : r < 1)
    (hf : ∀ i, ‖f.coeff i‖ ≤ 1) (hfθ : ∀ i, ‖fθ.coeff i‖ ≤ B) (hf'θ : ∀ i, ‖f'θ.coeff i‖ ≤ B)
    {η τ : Ω} (hη : ‖η‖ < 1) (hη1 : ‖(derivative f).eval η‖ = 1)
    (hτ : fθ.eval η + (derivative f).eval η * τ = 0)
    (x t : ℕ → Ω) (hx : ∀ n, ‖x n‖ < 1) (hu : ∀ n, ‖(derivative f).eval (x n)‖ = 1)
    (he : ∀ n, ‖f.eval (x n)‖ ≤ r ^ (2 ^ n)) (hd : ∀ n, ‖η - x n‖ = ‖f.eval (x n)‖)
    (ht0 : t 0 = 0)
    (hts : ∀ n, t (n + 1) = t n - (fθ.eval (x n) + (derivative f).eval (x n) * t n
        - f.eval (x n) / (derivative f).eval (x n) *
          (f'θ.eval (x n) + (derivative (derivative f)).eval (x n) * t n)) /
        (derivative f).eval (x n)) :
    Tendsto t atTop (𝓝 τ) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hu0 : ∀ n, (derivative f).eval (x n) ≠ 0 := fun n => norm_ne_zero_iff.1 (by rw [hu n]; norm_num)
  have hη0 : (derivative f).eval η ≠ 0 := norm_ne_zero_iff.1 (by rw [hη1]; norm_num)
  have he1 : ∀ n, ‖f.eval (x n)‖ ≤ 1 := fun n =>
    (he n).trans (pow_le_one₀ hr0 hr.le)
  have hf' : ∀ i, ‖(derivative f).coeff i‖ ≤ 1 := norm_coeff_derivative_le_of_le hf
  have hf'' : ∀ i, ‖(derivative (derivative f)).coeff i‖ ≤ 1 := norm_coeff_derivative_le_of_le hf'

  have hW : ∀ n, ‖t n‖ ≤ B →
      ‖f'θ.eval (x n) + (derivative (derivative f)).eval (x n) * t n‖ ≤ B := by
    intro n htn
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_eval_le_of_coeff_le hB0 hf'θ (hx n).le) ?_)
    rw [norm_mul]
    calc ‖(derivative (derivative f)).eval (x n)‖ * ‖t n‖ ≤ 1 * B :=
          mul_le_mul (norm_eval_le_of_coeff_le zero_le_one hf'' (hx n).le) htn (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have key : ∀ n, t (n + 1) = -(fθ.eval (x n)) / (derivative f).eval (x n) +
      f.eval (x n) / (derivative f).eval (x n) *
        (f'θ.eval (x n) + (derivative (derivative f)).eval (x n) * t n) / (derivative f).eval (x n) := by
    intro n
    rw [hts n]
    field_simp [hu0 n]
    ring
  have hsecond : ∀ n, ‖t n‖ ≤ B → ‖f.eval (x n) / (derivative f).eval (x n) *
        (f'θ.eval (x n) + (derivative (derivative f)).eval (x n) * t n) / (derivative f).eval (x n)‖
        ≤ B * ‖f.eval (x n)‖ := by
    intro n htn
    rw [norm_div, norm_mul, norm_div, hu n, div_one, div_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hW n htn) (norm_nonneg _)
  have ht : ∀ n, ‖t n‖ ≤ B := by
    intro n
    induction n with
    | zero => rw [ht0, norm_zero]; exact hB0
    | succ n ih =>
      rw [key n]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_div, norm_neg, hu n, div_one]; exact norm_eval_le_of_coeff_le hB0 hfθ (hx n).le
      · refine (hsecond n ih).trans ?_
        calc B * ‖f.eval (x n)‖ ≤ B * 1 := mul_le_mul_of_nonneg_left (he1 n) hB0
          _ = B := mul_one B
  have hτ' : τ = -(fθ.eval η) / (derivative f).eval η := by
    rw [eq_div_iff hη0]; linear_combination hτ
  have hdiff : ∀ n, ‖t (n + 1) - τ‖ ≤ B * r ^ (2 ^ n) := by
    intro n
    have hsplit : t (n + 1) - τ =
        (fθ.eval η * ((derivative f).eval (x n) - (derivative f).eval η) +
          (derivative f).eval η * (fθ.eval η - fθ.eval (x n))) /
            ((derivative f).eval η * (derivative f).eval (x n)) +
        f.eval (x n) / (derivative f).eval (x n) *
          (f'θ.eval (x n) + (derivative (derivative f)).eval (x n) * t n) / (derivative f).eval (x n) := by
      rw [key n, hτ']
      field_simp [hu0 n, hη0]
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_div, norm_mul ((derivative f).eval η), hη1, hu n, one_mul, div_one]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        have h1 := norm_eval_sub_le_of_coeff_le zero_le_one hf' (hx n).le hη.le
        rw [one_mul, norm_sub_rev (x n) η, hd n] at h1
        calc ‖fθ.eval η‖ * ‖(derivative f).eval (x n) - (derivative f).eval η‖ ≤ B * ‖f.eval (x n)‖ :=
              mul_le_mul (norm_eval_le_of_coeff_le hB0 hfθ hη.le) h1 (norm_nonneg _) hB0
          _ ≤ B * r ^ (2 ^ n) := mul_le_mul_of_nonneg_left (he n) hB0
      · rw [norm_mul, hη1, one_mul]
        have h2 := norm_eval_sub_le_of_coeff_le hB0 hfθ hη.le (hx n).le
        rw [hd n] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (he n) hB0)
    · exact (hsecond n (ht n)).trans (mul_le_mul_of_nonneg_left (he n) hB0)
  have hT : Tendsto (fun n => t (n + 1) - τ) atTop (𝓝 0) :=
    tendsto_zero_of_le_pow_two_pow hr0 hr hB0 hdiff
  have hT' : Tendsto (fun n => t (n + 1)) atTop (𝓝 τ) := tendsto_sub_nhds_zero_iff.1 hT
  exact (tendsto_add_atTop_iff_nat 1).1 hT'

section Deriv

variable {K E : IntermediateField k Ω} (hKE : K ≤ E)

noncomputable def derivCoeffPoly (θ : Derivation k E E) (p : K[X]) : Polynomial Ω :=
  p.sum (fun n a => monomial n (((θ (IntermediateField.inclusion hKE a)) : E) : Ω))

lemma derivCoeffPoly_add (θ : Derivation k E E) (p q : K[X]) :
    derivCoeffPoly hKE θ (p + q) = derivCoeffPoly hKE θ p + derivCoeffPoly hKE θ q :=
  sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [_root_.map_add])

lemma derivCoeffPoly_monomial (θ : Derivation k E E) (n : ℕ) (a : K) :
    derivCoeffPoly hKE θ (monomial n a) = monomial n (((θ (IntermediateField.inclusion hKE a)) : E) : Ω) :=
  sum_monomial_index _ _ (by simp)

lemma coeff_derivCoeffPoly (θ : Derivation k E E) (p : K[X]) (i : ℕ) :
    (derivCoeffPoly hKE θ p).coeff i = ((θ (IntermediateField.inclusion hKE (p.coeff i)) : E) : Ω) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [derivCoeffPoly_add, coeff_add, hp, hq, coeff_add]; simp [_root_.map_add]
  | monomial n a =>
    rw [derivCoeffPoly_monomial, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs <;> simp

lemma coe_eval₂_inclusion (p : K[X]) (z : E) :
    ((p.eval₂ (IntermediateField.inclusion hKE : K →+* E) z : E) : Ω) =
      (p.map (algebraMap K Ω)).eval (z : Ω) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, IntermediateField.coe_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a =>
    rw [eval₂_monomial, Polynomial.map_monomial, eval_monomial]
    push_cast
    rfl

lemma derivation_eval₂_eq (θ : Derivation k E E) (p : K[X]) (z : E) :
    ((θ (p.eval₂ (IntermediateField.inclusion hKE : K →+* E) z) : E) : Ω) =
      (derivCoeffPoly hKE θ p).eval (z : Ω) +
        (derivative (p.map (algebraMap K Ω))).eval (z : Ω) * ((θ z : E) : Ω) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, _root_.map_add, IntermediateField.coe_add, hp, hq, derivCoeffPoly_add, Polynomial.map_add,
      derivative_add, eval_add, eval_add]
    ring
  | monomial n a =>
    rw [eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivCoeffPoly_monomial,
      Polynomial.map_monomial, derivative_monomial, eval_monomial, eval_monomial]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    have ha : ((IntermediateField.inclusion hKE a : E) : Ω) = algebraMap K Ω a := rfl
    rw [ha]
    ring

lemma derivation_div_eq (θ : Derivation k E E) (a b : E) (hb : b ≠ 0) :
    θ (a / b) = (θ a - a / b * θ b) / b := by
  have h1 : θ a = a / b * θ b + b * θ (a / b) := by
    conv_lhs => rw [show a = a / b * b from (div_mul_cancel₀ a hb).symm]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [eq_div_iff hb]
  linear_combination (-1 : E) * h1

end Deriv

theorem newtonSeq_converges_to_root (K : IntermediateField k Ω) (F : K[X]) (η : Ω)
    (hFmonic : F.Monic) (hFint : ∀ i, 0 ≤ addVal ((F.coeff i : K) : Ω))
    (hF0 : 0 < addVal ((F.eval 0 : K) : Ω)) (hF'0 : addVal (((derivative F).eval 0 : K) : Ω) = 0)
    (hη : 0 < addVal η) (hroot : aeval η F = 0) :
    (∀ n, addVal (((derivative F).eval (newtonSeq F n) : K) : Ω) = 0) ∧
    (∀ n, 2 * addVal ((F.eval (newtonSeq F n) : K) : Ω) ≤ addVal ((F.eval (newtonSeq F (n + 1)) : K) : Ω)) ∧
    (∀ n, addVal (η - (newtonSeq F n : Ω)) = addVal ((F.eval (newtonSeq F n) : K) : Ω)) ∧
    Tendsto (fun n => addVal (η - (newtonSeq F n : Ω))) atTop (𝓝 ⊤) := by
  set f := F.map (algebraMap K Ω) with hfdef
  have hf : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact (nu_nonneg_iff_norm_le_one _).1 (hFint i)
  have hf0 : ‖f.eval 0‖ < 1 := by
    have := (nu_pos_iff_norm_lt_one _).1 hF0
    rwa [coe_eval_eq_eval_map, IntermediateField.coe_zero] at this
  have hf1 : ‖(derivative f).eval 0‖ = 1 := by
    have := (nu_eq_zero_iff_norm_eq_one _).1 hF'0
    rwa [coe_eval_eq_eval_map, IntermediateField.coe_zero, ← derivative_map] at this
  have hηΩ : ‖η‖ < 1 := (nu_pos_iff_norm_lt_one _).1 hη
  have hrootΩ : f.eval η = 0 := by rw [hfdef, eval_map, ← aeval_def, hroot]
  set x : ℕ → Ω := fun n => ((newtonSeq F n : K) : Ω) with hxdef
  have hx0 : x 0 = 0 := coe_newtonSeq_zero F
  have hxs : ∀ n, x (n + 1) = x n - f.eval (x n) / (derivative f).eval (x n) :=
    fun n => coe_newtonSeq_succ F n
  have core := norm_eval_newtonSeq_iterate_le_pow_two_pow hf hf1 hf0 x hx0 hxs
  have hd : ∀ n, ‖η - x n‖ = ‖f.eval (x n)‖ := fun n =>
    norm_root_sub_eq_norm_eval hf hf1 hηΩ hrootΩ (core n).1
  have hFx : ∀ n, ((F.eval (newtonSeq F n) : K) : Ω) = f.eval (x n) := fun n => coe_eval_eq_eval_map F _
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · rw [nu_eq_zero_iff_norm_eq_one, coe_eval_eq_eval_map, ← derivative_map]
    exact norm_derivative_eval_eq_one hf hf1 (core n).1
  · rw [hFx, hFx]
    apply two_mul_nu_le_of_norm_le_sq
    have hlt : ‖f.eval (x n)‖ < 1 :=
      lt_of_le_of_lt (core n).2 (pow_lt_one₀ (norm_nonneg _) hf0 (by positivity))
    rw [hxs n]
    exact (newtonStep_norm_lt_one_and_eval_le_sq hf hf1 (core n).1 hlt).2
  · rw [hFx]; exact nu_eq_of_norm_eq (hd n)
  · have : Tendsto (fun n => η - x n) atTop (𝓝 0) :=
      tendsto_zero_of_le_pow_two_pow (norm_nonneg _) hf0 zero_le_one (fun n => by
        rw [hd n, one_mul]; exact (core n).2)
    exact tendsto_nu_nhds_top this

theorem exists_approx_of_henselRootForm (K E : IntermediateField k Ω) (hKE : K ≤ E) (h : E) (hf : HenselRootForm K E hKE h)
    (Θ : Finset (Derivation k E E)) (N : ℝ) :
    ∃ h' : K, (N : EReal) < addVal ((h' : Ω) - (h : Ω)) ∧
      ∀ θ ∈ Θ, (N : EReal) < addVal ((θ (IntermediateField.inclusion hKE h' - h) : E) : Ω) := by
  classical
  obtain ⟨F, P, Q, η, -, hFint, hF0, hF'0, hη, hroot, hden, heq⟩ := hf
  set f := F.map (algebraMap K Ω) with hfdef
  have hf : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact (nu_nonneg_iff_norm_le_one _).1 (hFint i)
  have hf0 : ‖f.eval 0‖ < 1 := by
    have := (nu_pos_iff_norm_lt_one _).1 hF0
    rwa [coe_eval_eq_eval_map, IntermediateField.coe_zero] at this
  have hf1 : ‖(derivative f).eval 0‖ = 1 := by
    have := (nu_eq_zero_iff_norm_eq_one _).1 hF'0
    rwa [coe_eval_eq_eval_map, IntermediateField.coe_zero, ← derivative_map] at this
  have hηΩ : ‖(η : Ω)‖ < 1 := (nu_pos_iff_norm_lt_one _).1 hη
  have hrootΩ : f.eval (η : Ω) = 0 := by rw [hfdef, ← coe_eval₂_inclusion hKE, hroot]; rfl
  set x : ℕ → Ω := fun n => ((newtonSeq F n : K) : Ω) with hxdef
  have hx0 : x 0 = 0 := coe_newtonSeq_zero F
  have hxs : ∀ n, x (n + 1) = x n - f.eval (x n) / (derivative f).eval (x n) :=
    fun n => coe_newtonSeq_succ F n
  have core := norm_eval_newtonSeq_iterate_le_pow_two_pow hf hf1 hf0 x hx0 hxs
  have hd : ∀ n, ‖(η : Ω) - x n‖ = ‖f.eval (x n)‖ := fun n =>
    norm_root_sub_eq_norm_eval hf hf1 hηΩ hrootΩ (core n).1
  have hxT : Tendsto x atTop (𝓝 (η : Ω)) := by
    have h1 : Tendsto (fun n => (η : Ω) - x n) atTop (𝓝 0) :=
      tendsto_zero_of_le_pow_two_pow (norm_nonneg _) hf0 zero_le_one (fun n => by
        rw [hd n, one_mul]; exact (core n).2)
    simpa using h1.const_sub (η : Ω)
  set ι : K →+* E := (IntermediateField.inclusion hKE : K →+* E) with hι
  have hcoeι : ∀ a : K, ((ι a : E) : Ω) = (a : Ω) := fun a => rfl
  have hθT : ∀ θ : Derivation k E E,
      Tendsto (fun n => ((θ (ι (newtonSeq F n)) : E) : Ω)) atTop (𝓝 ((θ η : E) : Ω)) := by
    intro θ
    obtain ⟨B1, hB1, hb1⟩ := exists_one_le_coeff_bound (derivCoeffPoly hKE θ F)
    obtain ⟨B2, hB2, hb2⟩ := exists_one_le_coeff_bound (derivCoeffPoly hKE θ (derivative F))
    refine tendsto_derivative_correction_seq (f := f) (fθ := derivCoeffPoly hKE θ F) (f'θ := derivCoeffPoly hKE θ (derivative F))
      (B := max B1 B2) (le_max_of_le_left hB1) (norm_nonneg _) hf0 hf
      (fun i => (hb1 i).trans (le_max_left _ _)) (fun i => (hb2 i).trans (le_max_right _ _))
      hηΩ (norm_derivative_eval_eq_one hf hf1 hηΩ) ?_ x _ (fun n => (core n).1)
      (fun n => norm_derivative_eval_eq_one hf hf1 (core n).1) (fun n => (core n).2) hd ?_ ?_
    · have := derivation_eval₂_eq hKE θ F η
      rw [hroot, _root_.map_zero, IntermediateField.coe_zero] at this
      exact this.symm
    · simp [newtonSeq]
    · intro n
      have hcast : ((ι ((derivative F).eval (newtonSeq F n)) : E) : Ω) = (derivative f).eval (x n) := by
        rw [hcoeι, coe_eval_eq_eval_map, derivative_map]
      have hu0 : ι ((derivative F).eval (newtonSeq F n)) ≠ 0 := by
        intro h0
        have h1 := norm_derivative_eval_eq_one hf hf1 (core n).1
        rw [← hcast, h0] at h1
        simp at h1
      have hs : ι (newtonSeq F (n + 1)) = ι (newtonSeq F n) -
          F.eval₂ ι (ι (newtonSeq F n)) / (derivative F).eval₂ ι (ι (newtonSeq F n)) := by
        rw [newtonSeq, _root_.map_sub, map_div₀, eval₂_at_apply, eval₂_at_apply]
      rw [hs, _root_.map_sub, derivation_div_eq θ _ _ (by rwa [eval₂_at_apply])]
      push_cast
      rw [derivation_eval₂_eq hKE θ F, derivation_eval₂_eq hKE θ (derivative F), coe_eval₂_inclusion hKE, coe_eval₂_inclusion hKE,
        ← derivative_map]
      rfl

  set p := P.map (algebraMap K Ω) with hpdef
  set q := Q.map (algebraMap K Ω) with hqdef
  have hq0 : q.eval (η : Ω) ≠ 0 := by
    rw [hqdef, ← coe_eval₂_inclusion hKE]
    intro h0; apply hden; exact_mod_cast h0
  have hpT : Tendsto (fun n => p.eval (x n)) atTop (𝓝 (p.eval (η : Ω))) :=
    (p.continuous.tendsto _).comp hxT
  have hqT : Tendsto (fun n => q.eval (x n)) atTop (𝓝 (q.eval (η : Ω))) :=
    (q.continuous.tendsto _).comp hxT
  set hs : ℕ → K := fun n => P.eval (newtonSeq F n) / Q.eval (newtonSeq F n) with hsdef
  have hsΩ : ∀ n, ((hs n : K) : Ω) = p.eval (x n) / q.eval (x n) := fun n => by
    simp only [hsdef]; push_cast; rw [coe_eval_eq_eval_map, coe_eval_eq_eval_map]
  have hhΩ : (h : Ω) = p.eval (η : Ω) / q.eval (η : Ω) := by
    rw [heq]; push_cast; rw [coe_eval₂_inclusion hKE, coe_eval₂_inclusion hKE]
  have hval : Tendsto (fun n => ((hs n : K) : Ω) - (h : Ω)) atTop (𝓝 0) := by
    have h1 := (hpT.div hqT hq0).sub_const (h : Ω)
    rw [← hhΩ, sub_self] at h1
    exact h1.congr (fun n => by rw [hsΩ n]; rfl)
  have hder : ∀ θ : Derivation k E E,
      Tendsto (fun n => ((θ (ι (hs n) - h) : E) : Ω)) atTop (𝓝 0) := by
    intro θ
    let G : Ω → Ω → Ω := fun y s => ((derivCoeffPoly hKE θ P).eval y + (derivative p).eval y * s -
      p.eval y / q.eval y * ((derivCoeffPoly hKE θ Q).eval y + (derivative q).eval y * s)) / q.eval y
    have hGT : Tendsto (fun n => G (x n) ((θ (ι (newtonSeq F n)) : E) : Ω)) atTop
        (𝓝 (G η ((θ η : E) : Ω))) := by
      have c := fun (r : Polynomial Ω) => ((r.continuous.tendsto (η : Ω)).comp hxT)
      exact (((c _).add ((c _).mul (hθT θ))).sub
        ((hpT.div hqT hq0).mul ((c _).add ((c _).mul (hθT θ))))).div hqT hq0
    have hθh : ((θ h : E) : Ω) = G η ((θ η : E) : Ω) := by
      rw [heq, derivation_div_eq θ _ _ hden]
      push_cast
      rw [derivation_eval₂_eq hKE θ P, derivation_eval₂_eq hKE θ Q, coe_eval₂_inclusion hKE, coe_eval₂_inclusion hKE]
    have hev : ∀ᶠ n in atTop, ((θ (ι (hs n)) : E) : Ω) = G (x n) ((θ (ι (newtonSeq F n)) : E) : Ω) := by
      filter_upwards [hqT.eventually_ne hq0] with n hn
      have hb : Q.eval₂ ι (ι (newtonSeq F n)) ≠ 0 := by
        intro h0; apply hn
        have h3 := coe_eval₂_inclusion hKE Q (ι (newtonSeq F n))
        rw [h0, IntermediateField.coe_zero] at h3
        exact h3.symm
      have hsι : ι (hs n) = P.eval₂ ι (ι (newtonSeq F n)) / Q.eval₂ ι (ι (newtonSeq F n)) := by
        simp only [hsdef]; rw [map_div₀, eval₂_at_apply, eval₂_at_apply]
      rw [hsι, derivation_div_eq θ _ _ hb]
      push_cast
      rw [derivation_eval₂_eq hKE θ P, derivation_eval₂_eq hKE θ Q, coe_eval₂_inclusion hKE, coe_eval₂_inclusion hKE]
      rfl
    have h2 := (hGT.congr' (hev.mono fun n hn => hn.symm)).sub_const ((θ h : E) : Ω)
    rw [← hθh, sub_self] at h2
    refine h2.congr (fun n => ?_)
    rw [_root_.map_sub]
    exact (AddSubgroupClass.coe_sub _ _).symm
  have hε := Real.exp_pos (-N)
  have hall : ∀ᶠ n in atTop, ‖((hs n : K) : Ω) - (h : Ω)‖ < Real.exp (-N) ∧
      ∀ θ ∈ Θ, ‖((θ (ι (hs n) - h) : E) : Ω)‖ < Real.exp (-N) :=
    (eventually_norm_lt_of_tendsto_zero hval hε).and
      ((Filter.eventually_all_finset Θ).2 (fun θ _ => eventually_norm_lt_of_tendsto_zero (hder θ) hε))
  obtain ⟨n, h1, h2⟩ := hall.exists
  exact ⟨hs n, lt_nu_of_norm_lt_exp h1, fun θ hθ => lt_nu_of_norm_lt_exp (h2 θ hθ)⟩

theorem henselRootForm_nonempty_example : Nonempty (HenselRootForm (k := ℚ) (Ω := ℚ_[2]) ⊥ ⊤ bot_le
    (⟨2, trivial⟩ : (⊤ : IntermediateField ℚ ℚ_[2]))) := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  have h2lt : ‖(2 : ℚ_[2])‖ < 1 := by rw [h2]; norm_num
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    rw [show (3 : ℚ_[2]) = 1 + 2 by norm_num]
    exact norm_add_eq_one_of_lt_one norm_one h2lt
  have hc : ∀ z : ℤ, (((Int.castRingHom (⊥ : IntermediateField ℚ ℚ_[2])) z :
      (⊥ : IntermediateField ℚ ℚ_[2])) : ℚ_[2]) = (z : ℚ_[2]) := fun z => by
    rw [eq_intCast]; norm_cast
  have e2 : (((2 : (⊥ : IntermediateField ℚ ℚ_[2])) : ℚ_[2])) = 2 := by norm_cast
  have e3 : (((3 : (⊥ : IntermediateField ℚ ℚ_[2])) : ℚ_[2])) = 3 := rfl
  let F : (⊥ : IntermediateField ℚ ℚ_[2])[X] :=
    (X ^ 2 - C 3 * X + C 2 : ℤ[X]).map (Int.castRingHom _)
  refine ⟨⟨F, X, 1, ⟨2, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply Monic.map; monicity!
  · intro i
    rw [nu_nonneg_iff_norm_le_one, coeff_map, hc]
    exact Padic.norm_int_le_one _
  · rw [nu_pos_iff_norm_lt_one]; simp [F]; norm_cast at h2lt ⊢
  · rw [nu_eq_zero_iff_norm_eq_one]; simp [F, e3, h3]
  · rw [nu_pos_iff_norm_lt_one]; simpa using h2lt
  · simp [F]; apply Subtype.ext; simp
    have e3' : (((3 : (⊤ : IntermediateField ℚ ℚ_[2])) : ℚ_[2])) = 3 := rfl
    have e2' : (((2 : (⊤ : IntermediateField ℚ ℚ_[2])) : ℚ_[2])) = 2 := rfl
    rw [e3', e2']; norm_num
  · simp
  · simp

end Foliation.Curves.Local.NormalModule
