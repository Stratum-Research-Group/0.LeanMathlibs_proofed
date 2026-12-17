import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RootCountInDisc
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isZeroOfOrderAtLeast_of_pow_dvd (hΩ : ThickLocalUniformization.IsCompleteValuation w) (g uu : ℕ → Ω) (Pi : Polynomial Ω) (hg : ∀ k, w (g k) ≤ 1)
    (huu : ∀ i, w (uu i) ≤ 1)
    (hid : ∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun k => g k * z ^ k) (sU * Pi.eval z))
    {x0 : Ω} (hx0 : x0 ≠ 0) (hx1 : w x0 < 1) (y : Ω) (hy1 : w y < 1) (m : ℕ) (hdvd : (X - C y) ^ m ∣ Pi) :
    IsZeroOfOrderAtLeast w g y m := by
  classical
  obtain ⟨sU0, _, hF0⟩ := hid y hy1.le
  obtain ⟨e, he, -⟩ := exists_valuationHasSum_taylor_shift hΩ g y y _ hg hy1 hy1 hF0
  have he1 : ∀ k, w (e k) ≤ 1 := fun k => by
    have := valuation_sub_sum_range_le_of_valuationHasSum (he k) 0 (fun i _ => by
      rw [map_mul, map_mul, map_pow]
      calc w (i.choose k : Ω) * w (g i) * w y ^ (i - k) ≤ 1 * 1 * 1 := by
            gcongr
            · exact valuation_natCast_le_one _
            · exact hg i
            · exact pow_le_one₀ zero_le hy1.le
        _ = 1 := by simp)
    simpa using this
  have hezero : ∀ i < m, e i = 0 := by
    by_contra hne
    push Not at hne
    let i₀ := Nat.find hne
    have hspec : i₀ < m ∧ e i₀ ≠ 0 := Nat.find_spec hne
    have hmin : ∀ k < i₀, e k = 0 := fun k hk => by
      have := Nat.find_min hne hk
      push Not at this
      exact this (lt_trans hk hspec.1)
    obtain ⟨R, hR⟩ := hdvd
    set BR := (Finset.range (R.natDegree + 1)).sup (fun i => w (R.coeff i))
    have he0 : 0 < w (e i₀) := (Valuation.pos_iff w).2 hspec.2
    set A := w (e i₀) with hA
    have hApos : 0 < A := he0
    set Kc := BR with hKc
    have hε : 0 < min 1 (min (w (e i₀)) (A / (Kc + 1))) :=
      lt_min one_pos (lt_min he0 (div_pos hApos (by positivity)))
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hx1
    set s := x0 ^ N with hs
    have hws : w s = w x0 ^ N := map_pow _ _ _
    have hs1 : w s < 1 := by rw [hws]; exact lt_of_lt_of_le hN (min_le_left _ _)
    have hse : w s < w (e i₀) := by
      rw [hws]; exact lt_of_lt_of_le hN ((min_le_right _ _).trans (min_le_left _ _))
    have hsA : w s < A / (Kc + 1) := by
      rw [hws]; exact lt_of_lt_of_le hN ((min_le_right _ _).trans (min_le_right _ _))
    have hs0 : 0 < w s := (Valuation.pos_iff w).2 (pow_ne_zero _ hx0)
    have hzs : w (y + s) ≤ 1 := (w.map_add _ _).trans (max_le hy1.le hs1.le)
    obtain ⟨sU, hsU, hFs⟩ := hid (y + s) hzs
    set val := sU * Pi.eval (y + s) with hval
    have hsU1 : w sU ≤ 1 := by
      have := valuation_sub_sum_range_le_of_valuationHasSum hsU 0 (fun i _ => by
        rw [map_mul, map_pow]
        calc w (uu i) * w (y + s) ^ i ≤ 1 * 1 := by
              gcongr
              · exact huu i
              · exact pow_le_one₀ zero_le hzs
          _ = 1 := one_mul _)
      simpa using this
    have hPi : Pi.eval (y + s) = s ^ m * R.eval (y + s) := by
      rw [hR, eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left]
    have hup : w val ≤ Kc * w s ^ m := by
      rw [hval, hPi, map_mul, map_mul, map_pow, hKc]
      calc w sU * (w s ^ m * w (R.eval (y + s))) ≤ 1 * (w s ^ m * BR) := by
            gcongr
            exact DominantIndex.valuation_eval_le_sup_coeff R hzs
        _ = BR * w s ^ m := by ring
    have hsum : ValuationHasSum w (fun k => e k * s ^ k) val := by
      have h2 := (valuationHasSum_taylor_shift_iff hg hy1 hs1 he 0 val).2 (by
        have e2 : s + y = y + s := by ring
        simpa [e2] using hFs)
      simpa using h2
    have hlow : w val = w (e i₀ * s ^ i₀) := by
      refine DominantIndex.valuation_eq_of_valuationHasSum_of_dominant hsum i₀ (fun k hk => ?_)
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hmin k hlt, zero_mul, map_zero, map_mul, map_pow]
        exact mul_pos he0 (pow_pos hs0 _)
      · rw [map_mul, map_mul, map_pow w s k, map_pow w s i₀]
        calc w (e k) * w s ^ k ≤ 1 * w s ^ (i₀ + 1) :=
              mul_le_mul' (he1 k) (pow_le_pow_of_le_one zero_le hs1.le hgt)
          _ = w s ^ i₀ * w s := by rw [one_mul, pow_succ]
          _ < w s ^ i₀ * w (e i₀) := by gcongr
          _ = w (e i₀) * w s ^ i₀ := mul_comm _ _
    have hlow' : w val = A * w s ^ i₀ := by
      rw [hlow, map_mul, map_pow, hA]
    have hm : i₀ + 1 ≤ m := hspec.1
    have hsm : w s ^ m ≤ w s ^ i₀ * w s := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one zero_le hs1.le hm
    have key : A * w s ^ i₀ ≤ (Kc * w s) * w s ^ i₀ := by
      rw [← hlow']
      calc w val ≤ Kc * w s ^ m := hup
        _ ≤ Kc * (w s ^ i₀ * w s) := by gcongr
        _ = Kc * w s * w s ^ i₀ := by ring
    have key2 : A ≤ Kc * w s := le_of_mul_le_mul_right key (pow_pos hs0 _)
    have key3 : w s * (Kc + 1) < A := (lt_div_iff₀ (by positivity)).1 hsA
    have : Kc * w s ≤ w s * (Kc + 1) := by rw [mul_comm]; gcongr; exact le_self_add
    exact absurd (key2.trans this) (not_le.2 key3)
  have hZ0 : IsZeroOfOrderAtLeast w e 0 m := by
    intro i hi
    have hterm : ∀ k, ((k.choose i : ℕ) : Ω) * e k * (0 : Ω) ^ (k - i) = 0 := by
      intro k
      rcases lt_trichotomy k i with hki | hki | hki
      · rw [Nat.choose_eq_zero_of_lt hki]; simp
      · rw [hki, hezero i hi]; simp
      · rw [zero_pow (by omega)]; simp
    intro ε hε
    exact ⟨0, fun M _ => by simp [hterm, hε]⟩
  have := taylorShiftZeroOrder Ω w hΩ g e y 0 hg hy1 (by simp) he m hZ0
  simpa using this

theorem isZeroOfOrderAtLeast_mul_of_rescale (g b : ℕ → Ω) (u L : Ω) (hL : L ≠ 0) (hu : u ≠ 0) (hgb : ∀ k, g k = b k * u ^ k * L)
    (s : Ω) (m : ℕ) (h : IsZeroOfOrderAtLeast w g s m) : IsZeroOfOrderAtLeast w b (u * s) m := by
  intro i hi
  have h1 := AdicExpansion.valuationHasSum_mul_left w (L * u ^ i)⁻¹ (h i hi)
  rw [mul_zero] at h1
  refine AdicExpansion.valuationHasSum_congr w (fun k => ?_) h1
  rcases lt_or_ge k i with hki | hki
  · rw [Nat.choose_eq_zero_of_lt hki]; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
    rw [Nat.add_sub_cancel_left, hgb, pow_add, mul_pow]
    field_simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_zeros_sum_order_ge_of_dominant_index [IsAlgClosed Ω] (hΩ : ThickLocalUniformization.IsCompleteValuation w) (b : ℕ → Ω) (hb : ∀ k, w (b k) ≤ 1) (u : Ω)
    (hu0 : 0 < w u) (hu1 : w u < 1) (n : ℕ) (hbn : b n ≠ 0)
    (hle : ∀ k, w (b k) * w u ^ k ≤ w (b n) * w u ^ n)
    (hlt : ∀ k, k < n → w (b k) * w u ^ k < w (b n) * w u ^ n) :
    ∃ (Z : Finset Ω) (m : Ω → ℕ), (∀ y ∈ Z, w y < w u ∧ IsZeroOfOrderAtLeast w b y (m y)) ∧ n ≤ ∑ y ∈ Z, m y := by
  classical
  have hu : u ≠ 0 := (Valuation.pos_iff w).1 hu0
  set lam := b n * u ^ n with hlam
  have hlam0 : lam ≠ 0 := mul_ne_zero hbn (pow_ne_zero _ hu)
  have hwlam : w lam = w (b n) * w u ^ n := by rw [hlam, map_mul, map_pow]
  have hwlam0 : 0 < w lam := (Valuation.pos_iff w).2 hlam0
  set g : ℕ → Ω := fun k => b k * u ^ k * lam⁻¹ with hg
  have hwg : ∀ k, w (g k) = w (b k) * w u ^ k / w lam := fun k => by
    rw [hg]; simp only [map_mul, map_pow, map_inv₀]; rw [div_eq_mul_inv]
  have hg1 : ∀ k, w (g k) ≤ 1 := fun k => by
    rw [hwg, div_le_one hwlam0, hwlam]; exact hle k
  have hgn : w (g n) = 1 := by rw [hwg, hwlam, div_self (ne_of_gt (by rwa [← hwlam]))]
  have hglt : ∀ k, k < n → w (g k) < 1 := fun k hk => by
    rw [hwg, div_lt_one hwlam0, hwlam]; exact hlt k hk
  set A : Subring Ω := w.integer with hA
  have hA1 : ∀ a ∈ A, w a ≤ 1 := fun a ha => ha
  have hAu : ∀ a ∈ A, w a = 1 → a⁻¹ ∈ A := fun a _ h => by
    show w a⁻¹ ≤ 1
    rw [map_inv₀, h, inv_one]
  have hAc : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A := fun f x hf hx =>
    AdicExpansion.valuation_le_of_tendsto w hx (fun M => hf M)
  have hgA : ∀ k, g k ∈ A := fun k => hg1 k
  have hgdef : ∀ k, g k = b k * u ^ k * lam⁻¹ := fun k => rfl
  have hgt : Filter.Tendsto (fun k => w (g k)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => w u ^ k * (w lam)⁻¹) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hu1).mul_const (w lam)⁻¹
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => zero_le) (fun k => ?_)
    show w (g k) ≤ w u ^ k * (w lam)⁻¹
    rw [hwg, div_eq_mul_inv]
    gcongr
    calc w (b k) * w u ^ k ≤ 1 * w u ^ k := by gcongr; exact hb k
      _ = w u ^ k := one_mul _
  clear_value g
  obtain ⟨uu, Pi, huuA, huu0, huu1, -, hmon, hid⟩ :=
    tate_weierstrass_preparation Ω w hΩ A hA1 hAu hAc g hgA hgt ⟨n, hgn⟩
  set Q : Polynomial Ω := Pi.map A.subtype with hQ
  have hQm : Q.Monic := hmon.map _
  have huu1' : ∀ i, w (uu i) ≤ 1 := fun i => huuA i
  set R1 := Q.roots.filter (fun s => w s < 1) with hR1
  set δ := R1.toFinset.sup w with hδ
  have hδ1 : δ < 1 := by
    rw [hδ, Finset.sup_lt_iff (by simp)]
    intro a ha
    exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 ha)).2
  set γ := (Finset.range n).sup (fun k => w (g k)) with hγ
  have hγ1 : γ < 1 := by
    rw [hγ, Finset.sup_lt_iff (by simp)]
    intro k hk; exact hglt k (Finset.mem_range.1 hk)
  set θ := max δ γ with hθ
  have hθ1 : θ < 1 := max_lt hδ1 hγ1
  have hη : 0 < w u ^ (n + 1) := pow_pos hu0 _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη hθ1
  have hN1 : θ ^ (N + 1) < w u ^ (n + 1) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hθ1.le (Nat.le_succ N)) hN
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.succ_pos N)
  have hwz : w z ^ (N + 1) = w u := by rw [← map_pow, hz]
  have hz0 : 0 < w z := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ w z) with h | h
    · rw [← h, zero_pow (Nat.succ_ne_zero N)] at hwz; exact absurd hwz.symm (ne_of_gt hu0)
    · exact h
  have hz1 : w z < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow₀ (n := N + 1) h
    rw [hwz] at this
    exact absurd hu1 (not_lt.2 this)
  have huη : w u ^ (n + 1) ≤ w u := pow_le_of_le_one zero_le hu1.le (Nat.succ_ne_zero n)
  have huη' : w u ^ (n + 1) ≤ w u ^ n := pow_le_pow_of_le_one zero_le hu1.le (Nat.le_succ n)
  have hzδ : δ < w z := by
    by_contra h
    push Not at h
    have h1 : w u ≤ θ ^ (N + 1) := by
      rw [← hwz]; exact pow_le_pow_left₀ zero_le (h.trans (le_max_left _ _)) _
    exact absurd (lt_of_lt_of_le (lt_of_le_of_lt h1 hN1) huη) (lt_irrefl _)
  have hzγ : γ < w z ^ n := by
    by_contra h
    push Not at h
    have h1 : w u ^ n ≤ θ ^ (N + 1) := by
      rw [← hwz, ← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ zero_le (h.trans (le_max_right _ _)) _
    exact absurd (lt_of_lt_of_le (lt_of_le_of_lt h1 hN1) huη') (lt_irrefl _)
  obtain ⟨sU, hsU, hG⟩ := hid z hz1.le
  have hGv : w (sU * (Pi.map A.subtype).eval z) = w z ^ n := by
    rw [DominantIndex.valuation_eq_of_valuationHasSum_of_dominant hG n (fun k hk => ?_), map_mul, map_pow, hgn, one_mul]
    rw [map_mul, map_mul, map_pow, map_pow, hgn, one_mul]
    rcases lt_or_gt_of_ne hk with hkn | hkn
    · calc w (g k) * w z ^ k ≤ w (g k) * 1 := by gcongr; exact pow_le_one₀ zero_le hz1.le
        _ = w (g k) := mul_one _
        _ ≤ γ := Finset.le_sup (f := fun k => w (g k)) (Finset.mem_range.2 hkn)
        _ < w z ^ n := hzγ
    · calc w (g k) * w z ^ k ≤ 1 * w z ^ k := by gcongr; exact hg1 k
        _ = w z ^ k := one_mul _
        _ < w z ^ n := pow_lt_pow_right_of_lt_one₀ hz0 hz1 hkn
  have hsUv : w sU = 1 := by
    rw [DominantIndex.valuation_eq_of_valuationHasSum_of_dominant hsU 0 (fun k hk => ?_), pow_zero, mul_one, huu0]
    rw [map_mul, map_mul, map_pow, map_pow, pow_zero, mul_one, huu0]
    calc w (uu k) * w z ^ k ≤ w (uu k) * 1 := by gcongr; exact pow_le_one₀ zero_le hz1.le
      _ = w (uu k) := mul_one _
      _ < 1 := huu1 k (Nat.one_le_iff_ne_zero.2 hk)
  have hQv : w (Q.eval z) = w z ^ n := by
    rw [map_mul, hsUv, one_mul] at hGv; exact hGv
  have hprod : (Q.roots.map fun a => X - C a).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm IsAlgClosed.card_roots_eq_natDegree
  have hQv2 : w (Q.eval z) = (R1.map fun a => w (z - a)).prod *
      ((Q.roots.filter fun s => ¬ w s < 1).map fun a => w (z - a)).prod := by
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [← Multiset.filter_add_not (fun s => w s < 1) Q.roots]
    rw [Multiset.map_add, Multiset.prod_add]
    simp [Function.comp_def, hR1]
  have hR1v : (R1.map fun a => w (z - a)).prod = w z ^ Multiset.card R1 := by
    rw [Multiset.map_congr rfl (g := fun _ => w z) (fun a ha => ?_), Multiset.map_const', Multiset.prod_replicate]
    refine Valuation.map_sub_eq_of_lt_left w (lt_of_le_of_lt ?_ hzδ)
    rw [hδ]; exact Finset.le_sup (f := w) (Multiset.mem_toFinset.2 ha)
  have hR2v : 1 ≤ ((Q.roots.filter fun s => ¬ w s < 1).map fun a => w (z - a)).prod := by
    refine Multiset.one_le_prod_of_one_le (fun x hx => ?_)
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have ha1 : 1 ≤ w a := not_lt.1 (Multiset.mem_filter.1 ha).2
    rw [Valuation.map_sub_eq_of_lt_right w (lt_of_lt_of_le hz1 ha1)]; exact ha1
  have hcard : n ≤ Multiset.card R1 := by
    by_contra h
    push Not at h
    have h1 : w z ^ n < w z ^ Multiset.card R1 := pow_lt_pow_right_of_lt_one₀ hz0 hz1 h
    have h2 : w z ^ Multiset.card R1 ≤ w z ^ n := by
      rw [← hQv, hQv2, hR1v]
      exact le_mul_of_one_le_right zero_le hR2v
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  have hzg : ∀ s ∈ R1, IsZeroOfOrderAtLeast w g s (Q.roots.count s) := by
    intro s hs
    have hs1 : w s < 1 := (Multiset.mem_filter.1 hs).2
    refine isZeroOfOrderAtLeast_of_pow_dvd hΩ g uu Q hg1 huu1' hid hu hu1 s hs1 _ ?_
    rw [count_roots]; exact pow_rootMultiplicity_dvd Q s
  refine ⟨R1.toFinset.image (fun s => u * s), fun y => Q.roots.count (y / u), fun y hy => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    have hs' := Multiset.mem_toFinset.1 hs
    have hs1 : w s < 1 := (Multiset.mem_filter.1 hs').2
    refine ⟨?_, ?_⟩
    · rw [map_mul]
      calc w u * w s < w u * 1 := mul_lt_mul_of_pos_left hs1 hu0
        _ = w u := mul_one _
    · show IsZeroOfOrderAtLeast w b (u * s) (Q.roots.count (u * s / u))
      rw [mul_div_cancel_left₀ s hu]
      exact isZeroOfOrderAtLeast_mul_of_rescale g b u lam⁻¹ (inv_ne_zero hlam0) hu hgdef s _ (hzg s hs')
  · rw [Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hu h)]
    have e1 : ∀ s ∈ R1.toFinset, Q.roots.count (u * s / u) = R1.count s := fun s hs => by
      rw [mul_div_cancel_left₀ s hu, hR1]
      exact (Multiset.count_filter_of_pos (p := fun s => w s < 1) (Multiset.mem_filter.1
        (Multiset.mem_toFinset.1 hs)).2).symm
    rw [Finset.sum_congr rfl e1, Multiset.toFinset_sum_count_eq]
    exact hcard

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem taylor_coeff_eq_sum_range (R : Polynomial Ω) (r : Ω) (N : ℕ) (hN : R.natDegree < N) (j : ℕ) :
    (taylor r R).coeff j = ∑ k ∈ Finset.range N, (k.choose j : Ω) * R.coeff k * r ^ (k - j) := by
  conv_lhs => rw [R.as_sum_range' N hN]
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [taylor_apply, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow]
  ring

theorem taylor_coeff_mul_pow_le (R : Polynomial Ω) (r : Ω) {ρ μ : ℝ≥0} (hρ : 0 < ρ) (hr : w r ≤ ρ)
    (hR : ∀ k, w (R.coeff k) * ρ ^ k ≤ μ) (j : ℕ) : w ((taylor r R).coeff j) * ρ ^ j ≤ μ := by
  rw [taylor_coeff_eq_sum_range R r (R.natDegree + 1) (Nat.lt_succ_self _) j]
  have hpj : 0 < ρ ^ j := pow_pos hρ j
  rw [← le_div_iff₀ hpj]
  refine Valuation.map_sum_le w (fun k _ => ?_)
  rw [le_div_iff₀ hpj]
  rcases lt_or_ge k j with hkj | hkj
  · rw [Nat.choose_eq_zero_of_lt hkj]; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [map_mul, map_mul, map_pow, Nat.add_sub_cancel_left]
    calc w ((j + d).choose j : Ω) * w (R.coeff (j + d)) * w r ^ d * ρ ^ j
        ≤ 1 * w (R.coeff (j + d)) * ρ ^ d * ρ ^ j := by
          gcongr
          exact valuation_natCast_le_one _
      _ = w (R.coeff (j + d)) * ρ ^ (j + d) := by ring
      _ ≤ μ := hR _

theorem card_roots_filter_taylor (P : Polynomial Ω) (u : Ω) :
    Multiset.card (P.roots.filter (fun z => w (z - u) < w u)) =
      Multiset.card ((taylor u P).roots.filter (fun τ => w τ < w u)) := by
  classical
  have hroots : P.roots = (taylor u P).roots.map (· + u) := by
    ext a
    have ea : a = (a - u) + u := by ring
    conv_rhs => rw [ea]
    rw [Multiset.count_map_eq_count' (· + u) _ (add_left_injective u), count_roots, count_roots,
      rootMultiplicity_eq_rootMultiplicity, rootMultiplicity_eq_rootMultiplicity (p := taylor u P)]
    congr 1
    rw [taylor_apply, comp_assoc]
    congr 1
    simp only [add_comp, X_comp, C_comp]
    rw [add_assoc, ← C_add, sub_add_cancel]
  rw [hroots, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr (fun x _ => ?_)
  simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability

theorem nonarchimedeanRouche : RootCount.NonarchimedeanRouche.{u} := by
  classical
  intro Ω _ _ w hΩ Ψ c u psc J hΨ hc hu0 hu1 hsum hne htail
  have hu : u ≠ 0 := (Valuation.pos_iff w).1 hu0
  have hpsc1 : ∀ j, w (psc j) ≤ 1 := fun j => by
    have := valuation_sub_sum_range_le_of_valuationHasSum (hsum j) 0 (fun i _ => by
      rw [map_mul, map_mul, map_pow]
      calc w (i.choose j : Ω) * w (Ψ i) * w c ^ (i - j) ≤ 1 * 1 * 1 := by
            gcongr
            · exact valuation_natCast_le_one _
            · exact hΨ i
            · exact pow_le_one₀ zero_le hc.le
        _ = 1 := by simp)
    simpa using this
  set P : Polynomial Ω := ∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j with hP
  have hPc : ∀ j, P.coeff j = if j < J + 1 then psc j else 0 := fun j => by
    rw [hP, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hPdeg : P.natDegree < J + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 (fun k hk => ?_))
    rw [hPc, if_neg]
    have : J < k := by exact_mod_cast hk
    omega
  set G := taylor u P with hG
  have hGc : ∀ k, G.coeff k = ∑ j ∈ Finset.range (J + 1), (j.choose k : Ω) * psc j * u ^ (j - k) := fun k => by
    rw [hG, taylor_coeff_eq_sum_range P u (J + 1) hPdeg k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hPc, if_pos (Finset.mem_range.1 hj)]
  obtain ⟨i1, hi1, hi1max⟩ := Finset.exists_max_image (Finset.range (J + 1)) (fun i => w (psc i))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos J)⟩
  set Mx := w (psc i1) with hMx
  have hMx0 : 0 < Mx := by
    obtain ⟨i, hiJ, hi0⟩ := hne
    exact lt_of_lt_of_le ((Valuation.pos_iff w).2 hi0) (hi1max i (Finset.mem_range.2 (Nat.lt_succ_of_le hiJ)))
  have hpscM : ∀ j, w (psc j) ≤ Mx := fun j => by
    by_cases hj : j ≤ J
    · exact hi1max j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    · obtain ⟨i, hiJ, hi⟩ := htail j (by omega)
      exact hi.trans (hi1max i (Finset.mem_range.2 (Nat.lt_succ_of_le hiJ)))
  set av : ℕ → ℝ≥0 := fun k => w (G.coeff k) * w u ^ k with hav
  have hGz : ∀ k, J < k → G.coeff k = 0 := fun k hk => by
    rw [hGc]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.1 hj; omega)]
    simp
  have hmax : ∃ k, ∀ i, av i ≤ av k := by
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.range (J + 1)) av
      ⟨0, Finset.mem_range.2 (Nat.succ_pos J)⟩
    refine ⟨k, fun i => ?_⟩
    by_cases hi : i < J + 1
    · exact hk i (Finset.mem_range.2 hi)
    · show w (G.coeff i) * w u ^ i ≤ _
      rw [hGz i (by omega), map_zero, zero_mul]; exact zero_le
  set n := Nat.find hmax with hn
  have hnle : ∀ i, av i ≤ av n := Nat.find_spec hmax
  have hnlt : ∀ i, i < n → av i < av n := fun i hi => by
    have h := Nat.find_min hmax hi
    push Not at h
    obtain ⟨i', hi'⟩ := h
    exact lt_of_lt_of_le hi' (hnle i')
  have hPG : P = taylor (-u) G := by
    rw [hG, taylor_taylor, neg_add_cancel, taylor_zero]
  have hbig : Mx * w u ^ i1 ≤ av n := by
    have := taylor_coeff_mul_pow_le (w := w) G (-u) hu0 (by rw [Valuation.map_neg]) hnle i1
    rw [← hPG, hPc, if_pos (Finset.mem_range.1 hi1)] at this
    exact this
  have hsmall : Mx * w u ^ (J + 1) < av n := by
    refine lt_of_lt_of_le ?_ hbig
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hu0 hu1 (Finset.mem_range.1 hi1)) hMx0
  have havn0 : 0 < av n := lt_of_le_of_lt zero_le hsmall
  have hGn : G.coeff n ≠ 0 := fun h => by
    have : av n = 0 := by show w (G.coeff n) * w u ^ n = 0; rw [h, map_zero, zero_mul]
    exact absurd this (ne_of_gt havn0)
  have hG0 : G ≠ 0 := fun h => hGn (by rw [h, coeff_zero])
  have hcnt : RootCount.rootCountInDisc w psc J u = n := by
    have h1 := ((Desingularization.LogResolution.Henselization.HenselizationField.newtonPolygonRootCount w) G (w u) n hG0 hu0 hnle).2 hnlt
    unfold RootCount.rootCountInDisc
    rw [← h1, ← card_roots_filter_taylor]
  have h0 : ValuationHasSum w (fun j => psc j * (0 : Ω) ^ j) (psc 0) := by
    intro ε hε
    refine ⟨1, fun M hM => ?_⟩
    rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [zero_pow hj, mul_zero])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
    simpa using hε
  obtain ⟨b, hb, -⟩ := exists_valuationHasSum_taylor_shift hΩ psc u 0 (psc 0) hpsc1 hu1 (by simp) h0
  have hb1 : ∀ k, w (b k) ≤ 1 := fun k => by
    have := valuation_sub_sum_range_le_of_valuationHasSum (hb k) 0 (fun i _ => by
      rw [map_mul, map_mul, map_pow]
      calc w (i.choose k : Ω) * w (psc i) * w u ^ (i - k) ≤ 1 * 1 * 1 := by
            gcongr
            · exact valuation_natCast_le_one _
            · exact hpsc1 i
            · exact pow_le_one₀ zero_le hu1.le
        _ = 1 := by simp)
    simpa using this
  have htl : ∀ k, w (b k - G.coeff k) * w u ^ k ≤ Mx * w u ^ (J + 1) := fun k => by
    have hpk : 0 < w u ^ k := pow_pos hu0 k
    rw [hGc k, ← le_div_iff₀ hpk]
    refine valuation_sub_sum_range_le_of_valuationHasSum (hb k) (J + 1) (fun j hj => ?_)
    rw [le_div_iff₀ hpk]
    rcases lt_or_ge j k with hjk | hjk
    · rw [Nat.choose_eq_zero_of_lt hjk]; simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      rw [map_mul, map_mul, map_pow, Nat.add_sub_cancel_left]
      calc w ((k + d).choose k : Ω) * w (psc (k + d)) * w u ^ d * w u ^ k
          ≤ 1 * Mx * w u ^ d * w u ^ k := by
            gcongr
            · exact valuation_natCast_le_one _
            · exact hpscM _
        _ = Mx * w u ^ (k + d) := by ring
        _ ≤ Mx * w u ^ (J + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hu1.le hj) zero_le
  have hbk : ∀ k, w (b k) * w u ^ k ≤ max (av k) (Mx * w u ^ (J + 1)) := fun k => by
    have e : b k = G.coeff k + (b k - G.coeff k) := by ring
    have h := w.map_add (G.coeff k) (b k - G.coeff k)
    rw [← e] at h
    rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (by show w (b k) * w u ^ k ≤ w (G.coeff k) * w u ^ k; gcongr)
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_right h zero_le).trans (htl k))
  have hbn : w (b n) = w (G.coeff n) := by
    have e : b n = (b n - G.coeff n) + G.coeff n := by ring
    rw [e]
    refine Valuation.map_add_eq_of_lt_right w ?_
    have h1 : w (b n - G.coeff n) * w u ^ n < w (G.coeff n) * w u ^ n := (htl n).trans_lt hsmall
    exact lt_of_mul_lt_mul_right h1 zero_le
  have hbnav : w (b n) * w u ^ n = av n := by rw [hbn]
  have hbn0 : b n ≠ 0 := fun h => by
    rw [h, map_zero, zero_mul] at hbnav; exact absurd hbnav.symm (ne_of_gt havn0)
  obtain ⟨Z', m, hZ', hsumZ⟩ := exists_zeros_sum_order_ge_of_dominant_index hΩ b hb1 u hu0 hu1 n hbn0
    (fun k => by rw [hbnav]; exact (hbk k).trans (max_le (hnle k) hsmall.le))
    (fun k hk => by rw [hbnav]; exact lt_of_le_of_lt (hbk k) (max_lt (hnlt k hk) hsmall))
  refine ⟨Z'.image (fun y => y + u + c), fun z => m (z - u - c), fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hyu, hyz⟩ := hZ' y hy
    have hy1 : w y < 1 := hyu.trans hu1
    have h1 := taylorShiftZeroOrder Ω w hΩ psc b u y hpsc1 hu1 hy1 hb (m y) hyz
    have hyu1 : w (y + u) < 1 := lt_of_le_of_lt (w.map_add _ _) (max_lt hy1 hu1)
    have h2 := taylorShiftZeroOrder Ω w hΩ Ψ psc c (y + u) hΨ hc hyu1 hsum (m y) h1
    have e1 : y + u + c - (c + u) = y := by ring
    have e2 : y + u + c - u - c = y := by ring
    refine ⟨by rw [e1]; exact hyu, ?_⟩
    show IsZeroOfOrderAtLeast w Ψ (y + u + c) (m (y + u + c - u - c))
    rw [e2]; exact h2
  · rw [Finset.sum_image (fun x _ y _ h => by simpa using h), hcnt]
    refine hsumZ.trans (le_of_eq (Finset.sum_congr rfl (fun y _ => ?_)))
    show m y = m (y + u + c - u - c)
    congr 1; ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem rootCountInDisc_eq {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (psc : ℕ → Ω) (J : ℕ) (u : Ω)
    (hu0 : 0 < w u) (n : ℕ)
    (hG0 : taylor u (∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j) ≠ 0)
    (hle : ∀ i, w ((taylor u (∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j)).coeff i) * w u ^ i ≤
      w ((taylor u (∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j)).coeff n) * w u ^ n)
    (hlt : ∀ i, i < n → w ((taylor u (∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j)).coeff i) * w u ^ i <
      w ((taylor u (∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j)).coeff n) * w u ^ n) :
    RootCount.rootCountInDisc w psc J u = n := by
  classical
  have h1 := ((Desingularization.LogResolution.Henselization.HenselizationField.newtonPolygonRootCount w) _ (w u) n hG0 hu0 hle).2 hlt
  unfold RootCount.rootCountInDisc
  rw [← h1, ← card_roots_filter_taylor]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NonarchimedeanRouche
