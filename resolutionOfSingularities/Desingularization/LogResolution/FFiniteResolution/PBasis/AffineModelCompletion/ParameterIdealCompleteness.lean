import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem CompletionSetting.exists_eq_of_mem_valuationClosure (h : CompletionSetting w i j ι z) {a : Ω} (ha : a ∈ valuationClosure w (Set.range i)) : ∃ s : S, j s = a :=
  (h.range a).2 ha

theorem CompletionSetting.exists_eq_of_tendsTo (h : CompletionSetting w i j ι z) {x : ℕ → S} {a : Ω} (hx : TendsTo w (fun n => j (x n)) a) :
    ∃ s : S, j s = a :=
  h.exists_eq_of_mem_valuationClosure (valuationClosure_valuationClosure_subset (mem_valuationClosure_of_tendsTo (fun n => h.mem_valuationClosure (x n)) hx))

theorem CompletionSetting.exists_lt_one_forall_valuation_le_pow_of_mem (h : CompletionSetting w i j ι z) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ (N : ℕ) (s : S), s ∈ parameterIdeal ι z ^ N → w (j s) ≤ ρ ^ N := by
  refine ⟨Finset.univ.sup (fun k => w (i (z k))), ?_, ?_⟩
  · exact (Finset.sup_lt_iff (by norm_num)).2 fun k _ => h.valuation_param_lt_one k
  set ρ := Finset.univ.sup (fun k => w (i (z k)))
  have h1 : ∀ s ∈ parameterIdeal ι z, w (j s) ≤ ρ := by
    intro s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨k, rfl⟩
      simp only [Function.comp_apply, h.comp]
      exact Finset.le_sup (f := fun k => w (i (z k))) (Finset.mem_univ k)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
    · intro a x _ hx
      rw [smul_eq_mul, map_mul, Valuation.map_mul]
      calc w (j a) * w (j x) ≤ 1 * ρ := mul_le_mul' (h.valuation_image_le_one a) hx
        _ = ρ := one_mul _
  intro N
  induction N with
  | zero => intro s _; simpa using h.valuation_image_le_one s
  | succ N ih =>
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [map_mul, Valuation.map_mul, pow_succ]
      exact mul_le_mul' (ih a ha) (h1 b hb)
    · intro x y hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)

theorem CompletionSetting.tendsTo_zero_of_valuation_le_pow (_h : CompletionSetting w i j ι z) {ρ : ℝ≥0} (hρ : ρ < 1) {y : ℕ → Ω}
    (hy : ∀ k, w (y k) ≤ ρ ^ k) : TendsTo w y 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero]
  exact lt_of_le_of_lt (le_trans (hy n) (pow_le_pow_of_le_one (by positivity) hρ.le hn)) hN

theorem CompletionSetting.exists_tendsTo_of_sub_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) (N : ℕ) (f : ℕ → S)
    (hf : ∀ k, f (k + 1) - f k ∈ parameterIdeal ι z ^ (N + k)) :
    ∃ s ∈ parameterIdeal ι z ^ N, TendsTo w (fun K => j (f K)) (j (f 0 + s)) := by
  classical
  obtain ⟨ρ, hρ, hb⟩ := h.exists_lt_one_forall_valuation_le_pow_of_mem
  have hfg : (parameterIdeal ι z).FG := ⟨Finset.univ.image (ι ∘ z), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  obtain ⟨q, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.FG.pow hfg N)
  have hmem : ∀ k, f (k + 1) - f k ∈ (parameterIdeal ι z ^ k) • Submodule.span S (Set.range g) := by
    intro k
    rw [hg, smul_eq_mul, ← pow_add, add_comm]
    exact hf k
  choose c hc hcs using fun k => (Submodule.mem_ideal_smul_span_iff_exists_sum _ g _).1 (hmem k)
  have hsum : ∀ k, f (k + 1) - f k = ∑ l, c k l * g l := by
    intro k
    rw [← hcs k, Finsupp.sum_fintype]
    · rfl
    · intro l; exact zero_smul S (g l)
  have hcb : ∀ l k, w (j (c k l)) ≤ ρ ^ k := fun l k => hb k _ (hc k l)
  choose a ha using fun l => exists_tendsTo_sum_range_of_tendsTo_zero h.compl (fun k => j (c k l)) (h.tendsTo_zero_of_valuation_le_pow hρ (hcb l))
  have ha' : ∀ l, ∃ C : S, j C = a l := fun l => by
    refine h.exists_eq_of_tendsTo (x := fun n => ∑ k ∈ Finset.range n, c k l) ?_
    intro ε hε
    obtain ⟨N0, hN0⟩ := ha l ε hε
    refine ⟨N0, fun n hn => ?_⟩
    show w (j (∑ k ∈ Finset.range n, c k l) - a l) < ε
    rw [map_sum]; exact hN0 n hn
  choose C hC using ha'
  refine ⟨∑ l, C l * g l, ?_, ?_⟩
  · rw [← hg]
    exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hfK : ∀ K, j (f K) = j (f 0) + ∑ l, j (g l) * ∑ k ∈ Finset.range K, j (c k l) := by
      intro K
      have e1 : f K = f 0 + ∑ k ∈ Finset.range K, (f (k + 1) - f k) := by
        rw [Finset.sum_range_sub]; ring
      rw [e1, map_add]
      congr 1
      simp_rw [hsum, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    have : j (f 0 + ∑ l, C l * g l) = j (f 0) + ∑ l, j (g l) * a l := by
      simp only [map_add, map_sum, map_mul, hC]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [this]
    rw [show (fun K => j (f K)) = fun K => j (f 0) + ∑ l, j (g l) * ∑ k ∈ Finset.range K, j (c k l) from
      funext hfK]
    exact (TendsTo.const _).add (TendsTo.sum _ fun l _ => (ha l).const_mul _ (h.valuation_image_le_one _))

theorem CompletionSetting.map_span_range_pow_eq_parameterIdeal_pow (_h : CompletionSetting w i j ι z) (N : ℕ) :
    Ideal.map ι (Ideal.span (Set.range z) ^ N) = parameterIdeal ι z ^ N := by
  rw [Ideal.map_pow, Ideal.map_span, parameterIdeal, Set.range_comp]

theorem CompletionSetting.map_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) {N : ℕ} {r : R} (hr : r ∈ Ideal.span (Set.range z) ^ N) :
    ι r ∈ parameterIdeal ι z ^ N := by
  rw [← h.map_span_range_pow_eq_parameterIdeal_pow N]; exact Ideal.mem_map_of_mem _ hr

theorem CompletionSetting.exists_pos_mem_parameterIdeal_pow_of_valuation_lt (h : CompletionSetting w i j ι z) :
    ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N := by
  intro N
  choose ε hε hεc using h.chart
  let δ : ℕ → ℝ≥0 := fun n => Nat.rec (min (ε N) 1)
    (fun n d => min d (min (ε (N + (n + 1))) ((1 / 2) ^ (n + 1)))) n
  have hδ0 : δ 0 = min (ε N) 1 := rfl
  have hδs : ∀ n, δ (n + 1) = min (δ n) (min (ε (N + (n + 1))) ((1 / 2) ^ (n + 1))) := fun n => rfl
  have hδpos : ∀ n, 0 < δ n := by
    intro n; induction n with
    | zero => rw [hδ0]; exact lt_min (hε N) one_pos
    | succ n ih => rw [hδs]; exact lt_min ih (lt_min (hε _) (pow_pos (by norm_num) _))
  have hδε : ∀ n, δ n ≤ ε (N + n) := by
    intro n; cases n with
    | zero => rw [hδ0]; exact min_le_left _ _
    | succ n => rw [hδs]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδh : ∀ n, δ n ≤ (1 / 2) ^ n := by
    intro n; cases n with
    | zero => rw [hδ0]; simpa using min_le_right _ _
    | succ n => rw [hδs]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hδanti : ∀ n, δ (n + 1) ≤ δ n := fun n => by rw [hδs]; exact min_le_left _ _
  refine ⟨δ 0, hδpos 0, fun s hs => ?_⟩
  choose r hr using fun n => (h.mem_valuationClosure s) (δ n) (hδpos n)
  choose r' hr' using fun n => (hr n).1
  have hd : ∀ n, w (j s - i (r' n)) < δ n := fun n => by rw [hr' n]; exact (hr n).2
  have h0 : r' 0 ∈ Ideal.span (Set.range z) ^ N := by
    apply hεc N
    have e : i (r' 0) = j s - (j s - i (r' 0)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (lt_of_lt_of_le (hd 0) ?_))
    · exact lt_of_lt_of_le hs (by rw [hδ0]; exact min_le_left _ _)
    · rw [hδ0]; exact min_le_left _ _
  have hstep : ∀ k, ι (r' (k + 1)) - ι (r' k) ∈ parameterIdeal ι z ^ (N + k) := by
    intro k
    rw [← map_sub]
    apply h.map_mem_parameterIdeal_pow
    apply hεc
    rw [map_sub, show i (r' (k + 1)) - i (r' k) = (j s - i (r' k)) - (j s - i (r' (k + 1))) by ring]
    exact lt_of_lt_of_le (lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (hd k) (lt_of_lt_of_le (hd (k + 1)) (hδanti k)))) (hδε k)
  obtain ⟨s', hs', ht⟩ := h.exists_tendsTo_of_sub_mem_parameterIdeal_pow N (fun n => ι (r' n)) hstep
  have ht2 : TendsTo w (fun n => j (ι (r' n))) (j s) := by
    intro ε' hε'
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε' (show (1 / 2 : ℝ≥0) < 1 by norm_num)
    refine ⟨K, fun n hn => ?_⟩
    show w (j (ι (r' n)) - j s) < ε'
    rw [h.comp, Valuation.map_sub_swap]
    exact lt_of_lt_of_le (hd n) (le_trans (hδh n)
      (le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hn) hK.le))
  have := h.inj (ht.unique ht2)
  rw [← this]
  exact Ideal.add_mem _ (h.map_mem_parameterIdeal_pow h0) hs'

theorem CompletionSetting.exists_sub_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) (N : ℕ) (s : S) : ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N := by
  obtain ⟨ε, hε, hsm⟩ := h.exists_pos_mem_parameterIdeal_pow_of_valuation_lt N
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s ε hε
  exact ⟨r, hsm _ (by rw [map_sub, h.comp]; exact hr)⟩

theorem CompletionSetting.parameterIdeal_eq_maximalIdeal (h : CompletionSetting w i j ι z) [IsLocalRing S] : parameterIdeal ι z = maximalIdeal S := by
  apply le_antisymm
  · rw [parameterIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, h.mem_maximalIdeal_iff_valuation_lt_one, Function.comp_apply, h.comp]
    exact h.valuation_param_lt_one k
  · intro s hs
    rw [h.mem_maximalIdeal_iff_valuation_lt_one] at hs
    obtain ⟨ε, hε, hsm⟩ := h.exists_pos_mem_parameterIdeal_pow_of_valuation_lt 1
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s (min ε 1) (lt_min hε one_pos)
    have hr1 : w (i r) < 1 := by
      rw [show i r = j s - (j s - i r) by ring]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs (lt_of_lt_of_le hr (min_le_right _ _)))
    have hrm : r ∈ Ideal.span (Set.range z) ^ 1 := by
      rw [pow_one, h.span]; exact (h.max r).2 hr1
    have h1 : s - ι r ∈ parameterIdeal ι z ^ 1 :=
      hsm _ (by rw [map_sub, h.comp]; exact lt_of_lt_of_le hr (min_le_left _ _))
    have h2 := h.map_mem_parameterIdeal_pow hrm
    rw [pow_one] at h1 h2
    simpa using Ideal.add_mem _ h1 h2

theorem CompletionSetting.isAdicComplete_parameterIdeal (h : CompletionSetting w i j ι z) : IsAdicComplete (parameterIdeal ι z) S := by
  obtain ⟨ρ, hρ, hb⟩ := h.exists_lt_one_forall_valuation_le_pow_of_mem
  have hsm : ∀ (n : ℕ) (x : S), (parameterIdeal ι z ^ n • (⊤ : Submodule S S)) = parameterIdeal ι z ^ n := fun n x => by
    rw [smul_eq_mul, Ideal.mul_top]
  have H : IsHausdorff (parameterIdeal ι z) S := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n, x ∈ parameterIdeal ι z ^ n := fun n => by
      have := SModEq.sub_mem.mp (hx n)
      rw [sub_zero, hsm n x] at this; exact this
    apply h.inj
    rw [map_zero]
    have := eq_of_forall_valuation_sub_lt (w := w) (a := j x) (b := 0) (fun ε hε => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
      rw [sub_zero]; exact lt_of_le_of_lt (hb n x (hx' n)) hn)
    exact this
  have P : IsPrecomplete (parameterIdeal ι z) S := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ {a b : ℕ}, a ≤ b → f b - f a ∈ parameterIdeal ι z ^ a := by
      intro a b hab
      have := SModEq.sub_mem.mp (hf hab)
      rw [hsm a (f a)] at this
      rw [← neg_sub]; exact neg_mem this
    have hser : ∀ n, ∃ s ∈ parameterIdeal ι z ^ n, TendsTo w (fun K => j (f (n + K))) (j (f n + s)) := by
      intro n
      obtain ⟨s, hs, ht⟩ := h.exists_tendsTo_of_sub_mem_parameterIdeal_pow n (fun K => f (n + K)) (fun k => by
        rw [← add_assoc]; exact hf' (Nat.le_succ _))
      exact ⟨s, hs, by simpa using ht⟩
    choose s hs ht using hser
    refine ⟨f 0 + s 0, fun n => ?_⟩
    have hsh : TendsTo w (fun K => j (f (n + K))) (j (f 0 + s 0)) := by
      intro ε hε
      obtain ⟨K, hK⟩ := ht 0 ε hε
      refine ⟨K, fun k hk => ?_⟩
      have := hK (n + k) (by omega)
      simpa using this
    have he := h.inj ((ht n).unique hsh)
    rw [SModEq.sub_mem, hsm n (f n), ← he]
    simpa using neg_mem (hs n)
  exact { toIsHausdorff := H, toIsPrecomplete := P }

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
