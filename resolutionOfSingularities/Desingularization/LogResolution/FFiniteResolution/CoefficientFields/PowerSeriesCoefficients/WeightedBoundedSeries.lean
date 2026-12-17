import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RootOfUnityAverage
open scoped NNReal
open PowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (r : ℝ≥0)

def IsWeightedBounded (a : ℝ≥0) (F : PowerSeries Ω) : Prop := ∀ i, w (coeff i F) * r ^ i ≤ a

def IsWeightedStrictlyBounded (a : ℝ≥0) (F : PowerSeries Ω) : Prop := ∀ i, w (coeff i F) * r ^ i < a

variable {w r}
theorem valuation_coeff_mul_coeff_mul_pow_eq (F G : PowerSeries Ω) {a b n : ℕ} (h : a + b = n) :
    w (coeff a F * coeff b G) * r ^ n = (w (coeff a F) * r ^ a) * (w (coeff b G) * r ^ b) := by
  rw [map_mul, ← h, pow_add]; ring

theorem valuation_sum_mul_pow_le_and_lt (hr : 0 < r) {ι : Type*} (s : Finset ι) (f : ι → Ω) (n : ℕ) {a : ℝ≥0} :
    ((∀ i ∈ s, w (f i) * r ^ n ≤ a) → w (∑ i ∈ s, f i) * r ^ n ≤ a) ∧
    (0 < a → (∀ i ∈ s, w (f i) * r ^ n < a) → w (∑ i ∈ s, f i) * r ^ n < a) := by
  have hp : 0 < r ^ n := pow_pos hr n
  refine ⟨fun h => ?_, fun ha h => ?_⟩
  · rw [← le_div_iff₀ hp]; exact w.map_sum_le fun i hi => (le_div_iff₀ hp).2 (h i hi)
  · rw [← lt_div_iff₀ hp]; exact w.map_sum_lt (div_pos ha hp).ne' fun i hi => (lt_div_iff₀ hp).2 (h i hi)

theorem IsWeightedBounded.mul (hr : 0 < r) {a b : ℝ≥0} {F G : PowerSeries Ω} (hF : IsWeightedBounded w r a F) (hG : IsWeightedBounded w r b G) :
    IsWeightedBounded w r (a * b) (F * G) := fun n => by
  rw [coeff_mul]
  refine (valuation_sum_mul_pow_le_and_lt hr _ _ n).1 fun x hx => ?_
  rw [valuation_coeff_mul_coeff_mul_pow_eq F G (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)]; exact mul_le_mul' (hF _) (hG _)

theorem IsWeightedStrictlyBounded.mul (hr : 0 < r) {a : ℝ≥0} {F G : PowerSeries Ω} (hF : IsWeightedStrictlyBounded w r a F) (hG : IsWeightedBounded w r 1 G) :
    IsWeightedStrictlyBounded w r a (F * G) := fun n => by
  rw [coeff_mul]
  refine (valuation_sum_mul_pow_le_and_lt hr _ _ n).2 (zero_le.trans_lt (hF 0)) fun x hx => ?_
  rw [valuation_coeff_mul_coeff_mul_pow_eq F G (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)]
  exact (mul_le_of_le_one_right zero_le (hG _)).trans_lt (hF _)

theorem IsWeightedBounded.add {a : ℝ≥0} {F G : PowerSeries Ω} (hF : IsWeightedBounded w r a F) (hG : IsWeightedBounded w r a G) : IsWeightedBounded w r a (F + G) := fun n => by
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]; exact max_le (hF n) (hG n)

theorem IsWeightedStrictlyBounded.add {a : ℝ≥0} {F G : PowerSeries Ω} (hF : IsWeightedStrictlyBounded w r a F) (hG : IsWeightedStrictlyBounded w r a G) : IsWeightedStrictlyBounded w r a (F + G) := fun n => by
  rw [map_add]
  refine (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans_lt ?_
  rw [max_mul_of_nonneg _ _ zero_le]; exact max_lt (hF n) (hG n)

theorem IsWeightedStrictlyBounded.neg {a : ℝ≥0} {F : PowerSeries Ω} (hF : IsWeightedStrictlyBounded w r a F) : IsWeightedStrictlyBounded w r a (-F) := fun n => by
  rw [map_neg, Valuation.map_neg]; exact hF n

theorem isWeightedBounded_one_of_isCoeffBounded (hr1 : r < 1) {F : PowerSeries Ω} (hF : IsCoeffBounded w F) : IsWeightedBounded w r 1 F := fun n =>
  mul_le_one' (hF n) (pow_le_one' hr1.le n)

theorem eq_zero_of_forall_isWeightedStrictlyBounded (hr : 0 < r) {F : PowerSeries Ω} (h : ∀ ε : ℝ≥0, 0 < ε → IsWeightedStrictlyBounded w r ε F) : F = 0 := by
  ext n
  by_contra hn
  have : 0 < w (coeff n F) * r ^ n := mul_pos ((Valuation.pos_iff w).2 (by simpa using hn)) (pow_pos hr n)
  exact lt_irrefl _ (h _ this n)

theorem exists_isWeightedStrictlyBounded_of_valuation_lt (R : Subring Ω) (U : Ω) (hr : 0 < w U) (hr1 : w U < 1) (φ : R →+* PowerSeries Ω) (hb : ∀ g, IsCoeffBounded w (φ g))
    (hT : ∀ g : R, HasValueAt w U (φ g) g) (hc0 : ∃ c : ℝ≥0, c < 1 ∧ ∀ x : R, w (x : Ω) < 1 → w (x : Ω) ≤ c)
    (hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ k)
    (ε : ℝ≥0) (hε : 0 < ε) : ∃ η : ℝ≥0, 0 < η ∧ ∀ g : R, w (g : Ω) < η → IsWeightedStrictlyBounded w (w U) ε (φ g) := by
  obtain ⟨c, hc1, hc⟩ := hc0
  set ρ := max c (w U) with hρ
  have hρ1 : ρ < 1 := max_lt hc1 hr1
  let J : ℝ≥0 → Ideal R := fun a =>
    { carrier := {g | IsWeightedBounded w (w U) a (φ g)}
      zero_mem' := fun n => by simp
      add_mem' := fun hx hy => by simpa only [Set.mem_setOf_eq, map_add] using IsWeightedBounded.add hx hy
      smul_mem' := fun x y hy => by
        simpa only [Set.mem_setOf_eq, smul_eq_mul, map_mul, one_mul] using IsWeightedBounded.mul hr (isWeightedBounded_one_of_isCoeffBounded hr1 (hb x)) hy }
  have hge : ∀ (g : R) n, w (coeff (n + 1) (φ g)) * w U ^ (n + 1) ≤ w U := fun g n => by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_left zero_le (mul_le_one' (hb g _) (pow_le_one' hr1.le n))
  have h1 : Ideal.span {x : R | w (x : Ω) < 1} ≤ J ρ := Ideal.span_le.2 fun x hx n => by
    rcases n with _ | n
    · obtain ⟨M, hM⟩ := hT x (w U) hr
      have hM' := hM (M + 1) (Nat.le_succ M)
      rw [Finset.sum_range_succ'] at hM'
      have e : coeff 0 (φ x) = x - ((x : Ω) - (∑ i ∈ Finset.range M, coeff (i + 1) (φ x) * U ^ (i + 1) +
          coeff 0 (φ x) * U ^ 0)) - ∑ i ∈ Finset.range M, coeff (i + 1) (φ x) * U ^ (i + 1) := by ring
      rw [pow_zero, mul_one, e]
      refine w.map_sub_le (w.map_sub_le ((hc x hx).trans (le_max_left _ _)) (hM'.le.trans (le_max_right _ _)))
        (w.map_sum_le fun i _ => ?_)
      rw [map_mul, map_pow]; exact (hge x i).trans (le_max_right _ _)
    · exact (hge x n).trans (le_max_right _ _)
  have hN : ∀ N, Ideal.span {x : R | w (x : Ω) < 1} ^ N ≤ J (ρ ^ N) := fun N => by
    induction N with
    | zero => intro x _; rw [pow_zero]; exact isWeightedBounded_one_of_isCoeffBounded hr1 (hb x)
    | succ N ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_le.2 fun x hx y hy => by
        show IsWeightedBounded w (w U) _ (φ (x * y))
        rw [map_mul]; exact IsWeightedBounded.mul hr (ih hx) (h1 hy)
  obtain ⟨N, hN'⟩ := NNReal.exists_pow_lt_of_lt_one hε hρ1
  obtain ⟨η, hη, h⟩ := hinj N
  exact ⟨η, hη, fun g hg n => (hN N (h g hg) n).trans_lt hN'⟩

theorem exists_valuation_sub_lt_of_mem_adicCompletion {R : Subring Ω} {g : Ω} (hg : g ∈ adicCompletion w R) (η : ℝ≥0) (hη : 0 < η) : ∃ x : R, w (g - x) < η := by
  obtain ⟨s, -, hs⟩ := hg
  obtain ⟨N, hN⟩ := hs η hη
  exact ⟨s N, hN N le_rfl⟩

theorem exists_extend_completionSubring (hΩ : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) (hRw : ∀ x : R, w (x : Ω) ≤ 1) (U : Ω) (hr : 0 < w U)
    (hr1 : w U < 1) (φ : R →+* PowerSeries Ω) (hb : ∀ g, IsCoeffBounded w (φ g)) (hT : ∀ g : R, HasValueAt w U (φ g) g)
    (hc : ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : R, w (g : Ω) < η → IsWeightedStrictlyBounded w (w U) ε (φ g)) :
    ∃ τ : AdicCompletionMembership.completionSubring w R hRw →+* PowerSeries Ω,
      (∀ g : AdicCompletionMembership.completionSubring w R hRw, ∀ ε : ℝ≥0, 0 < ε → ∃ x : R, w ((g : Ω) - x) < ε ∧ IsWeightedStrictlyBounded w (w U) ε (τ g - φ x)) ∧
      (∀ (g : AdicCompletionMembership.completionSubring w R hRw) (x : R), (x : Ω) = g → τ g = φ x) ∧ (∀ g, HasValueAt w U (τ g) g) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : AdicCompletionMembership.completionSubring w R hRw, w (g : Ω) < η → IsWeightedStrictlyBounded w (w U) ε (τ g) := by
  let L : Ω → PowerSeries Ω → Prop := fun g F => ∀ ε : ℝ≥0, 0 < ε → ∃ x : R, w (g - x) < ε ∧ IsWeightedStrictlyBounded w (w U) ε (F - φ x)
  have hsub : ∀ {g : Ω} {x y : R} {η : ℝ≥0}, w (g - x) < η → w (g - y) < η → w ((x - y : R) : Ω) < η := by
    intro g x y η hx hy
    have e : ((x - y : R) : Ω) = (g - y) - (g - x) := by push_cast; ring
    rw [e]; exact w.map_sub_lt hy hx
  have huniq : ∀ g F G, L g F → L g G → F = G := fun g F G hF hG => sub_eq_zero.1 (eq_zero_of_forall_isWeightedStrictlyBounded hr fun ε hε => by
    obtain ⟨η, hη, h⟩ := hc ε hε
    obtain ⟨x, hx, hx'⟩ := hF _ (lt_min hε hη)
    obtain ⟨y, hy, hy'⟩ := hG _ (lt_min hε hη)
    have e : F - G = (F - φ x) + (φ (x - y) + -(G - φ y)) := by rw [map_sub]; ring
    rw [e]
    exact IsWeightedStrictlyBounded.add (fun n => (hx' n).trans_le (min_le_left _ _)) (IsWeightedStrictlyBounded.add (h _ ((hsub hx hy).trans_le (min_le_right _ _)))
      (IsWeightedStrictlyBounded.neg fun n => (hy' n).trans_le (min_le_left _ _))))
  have hex : ∀ g : AdicCompletionMembership.completionSubring w R hRw, ∃ F, L g F := fun g => by
    obtain ⟨s, -, hs⟩ := g.2
    have hcau : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, IsWeightedStrictlyBounded w (w U) ε (φ (s m) - φ (s n)) := fun ε hε => by
      obtain ⟨η, hη, h⟩ := hc ε hε
      obtain ⟨N, hN⟩ := hs η hη
      exact ⟨N, fun m hm n hn => by rw [← map_sub]; exact h _ (hsub (hN m hm) (hN n hn))⟩
    have : ∀ i, ∃ y, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (coeff i (φ (s n)) - y) < ε := fun i =>
      hΩ _ fun ε hε => by
        obtain ⟨N, hN⟩ := hcau (ε * w U ^ i) (mul_pos hε (pow_pos hr i))
        exact ⟨N, fun m hm n hn => by
          have := hN m hm n hn i
          rw [map_sub] at this
          exact lt_of_mul_lt_mul_right this zero_le⟩
    choose y hy using this
    refine ⟨mk y, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hcau ε hε
    obtain ⟨N', hN'⟩ := hs ε hε
    refine ⟨s (max N N'), hN' _ (le_max_right _ _), fun i => ?_⟩
    obtain ⟨M, hM⟩ := hy i ε hε
    have h1 := hN (max M N) (le_max_right _ _) (max N N') (le_max_left _ _) i
    have h2 := hM (max M N) (le_max_left _ _)
    have e : coeff i (mk y - φ (s (max N N'))) = coeff i (φ (s (max M N)) - φ (s (max N N'))) -
        (coeff i (φ (s (max M N))) - y i) := by simp only [map_sub, coeff_mk]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right (w.map_sub _ _) zero_le).trans_lt ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_lt h1 ((mul_le_of_le_one_right zero_le (pow_le_one' hr1.le i)).trans_lt h2)
  choose T hTL using hex
  have hR : ∀ x : R, L x (φ x) := fun x ε hε => ⟨x, by simpa using hε, fun n => by simpa using hε⟩
  have hT1 : ∀ g, IsWeightedBounded w (w U) 1 (T g) := fun g => by
    obtain ⟨x, -, hx⟩ := hTL g 1 one_pos
    have := IsWeightedBounded.add (fun n => (hx n).le) (isWeightedBounded_one_of_isCoeffBounded hr1 (hb x))
    rwa [sub_add_cancel] at this
  have hle : ∀ g : AdicCompletionMembership.completionSubring w R hRw, w (g : Ω) ≤ 1 := fun g => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hRw g.2
  let τ : AdicCompletionMembership.completionSubring w R hRw →+* PowerSeries Ω := RingHom.mk'
    { toFun := T
      map_one' := huniq 1 _ _ (hTL 1) (by simpa using hR 1)
      map_mul' := fun f g => huniq _ _ _ (hTL (f * g)) fun ε hε => by
        obtain ⟨x, hx, hx'⟩ := hTL f ε hε
        obtain ⟨y, hy, hy'⟩ := hTL g ε hε
        refine ⟨x * y, ?_, ?_⟩
        · have e : ((f * g : AdicCompletionMembership.completionSubring w R hRw) : Ω) - (x * y : R) = (f - x) * g + x * (g - y) := by
            push_cast; ring
          rw [e]
          refine w.map_add_lt ?_ ?_ <;> rw [map_mul]
          · exact (mul_le_of_le_one_right zero_le (hle g)).trans_lt hx
          · exact (mul_le_of_le_one_left zero_le (hRw x)).trans_lt hy
        · have e : T f * T g - φ (x * y) = (T f - φ x) * T g + (T g - φ y) * φ x := by rw [map_mul]; ring
          rw [e]; exact (hx'.mul hr (hT1 g)).add (hy'.mul hr (isWeightedBounded_one_of_isCoeffBounded hr1 (hb x))) }
    fun f g => huniq _ _ _ (hTL (f + g)) fun ε hε => by
      obtain ⟨x, hx, hx'⟩ := hTL f ε hε
      obtain ⟨y, hy, hy'⟩ := hTL g ε hε
      refine ⟨x + y, ?_, ?_⟩
      · have e : ((f + g : AdicCompletionMembership.completionSubring w R hRw) : Ω) - (x + y : R) = (f - x) + (g - y) := by push_cast; ring
        rw [e]; exact w.map_add_lt hx hy
      · have e : T f + T g - φ (x + y) = (T f - φ x) + (T g - φ y) := by rw [map_add]; ring
        exact e ▸ hx'.add hy'
  refine ⟨τ, hTL, fun g x hx => huniq _ _ _ (hTL g) (hx ▸ hR x), fun g ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := hTL g ε hε
    obtain ⟨N, hN⟩ := hT x ε hε
    refine ⟨N, fun M hM => ?_⟩
    have e : (g : Ω) - ∑ j ∈ Finset.range M, coeff j (τ g) * U ^ j = (g - x) + (((x : Ω) - ∑ j ∈ Finset.range M,
        coeff j (φ x) * U ^ j) - ∑ j ∈ Finset.range M, coeff j (T g - φ x) * U ^ j) := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; change (g : Ω) - ∑ j ∈ _, coeff j (T g) * U ^ j = _; ring
    rw [e]
    refine w.map_add_lt hx (w.map_sub_lt (hN M hM) (w.map_sum_lt hε.ne' fun j _ => ?_))
    rw [map_mul, map_pow]; exact hx' j
  · obtain ⟨η, hη, h⟩ := hc ε hε
    refine ⟨η, hη, fun g hg => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hTL g _ (lt_min hε hη)
    have hxη : w (x : Ω) < η := by
      have e : (x : Ω) = g - (g - x) := by ring
      rw [e]; exact w.map_sub_lt hg (hx.trans_le (min_le_right _ _))
    have := IsWeightedStrictlyBounded.add (fun n => (hx' n).trans_le (min_le_left _ _)) (h x hxη)
    rwa [sub_add_cancel] at this

theorem exists_pos_mem_span_valuation_lt_one_pow {R : Subring Ω} [IsLocalRing R]
    (hprop : ∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1))
    (h0 : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal R ^ k) (k : ℕ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ k := by
  obtain ⟨ε, hε, h⟩ := h0 k
  exact ⟨ε, hε, fun f hf => Ideal.pow_right_mono (fun x hx => Ideal.subset_span ((hprop x).2.1 hx)) k (h f hf)⟩

theorem exists_lt_one_forall_valuation_le {R : Subring Ω} [IsLocalRing R] [IsNoetherianRing R]
    (hprop : ∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ x : R, w (x : Ω) < 1 → w (x : Ω) ≤ c := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)
  refine ⟨s.sup fun x => w (x : Ω), (Finset.sup_lt_iff one_pos).2 fun x hx =>
    (hprop x).2.1 (hs ▸ Submodule.subset_span hx), fun x hx => ?_⟩
  have hx' := (hprop x).2.2 hx
  rw [← hs] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Finset.le_sup (f := fun x : R => w (x : Ω)) hy
  | zero => simp
  | add y z _ _ hy hz => exact w.map_add_le hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (hprop a).1).trans hy

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage
