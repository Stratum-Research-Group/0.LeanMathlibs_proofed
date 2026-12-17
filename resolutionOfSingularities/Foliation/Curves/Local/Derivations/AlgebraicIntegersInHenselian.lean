import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Curves.Local.Derivations.UltrametricNormLemmas

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_henselian_of_isAlgebraic_of_approx [CharZero k] [IsAlgClosed Ω]
    (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (F' : IntermediateField k Ω)
    (happ : ∀ x : Ω, IsAlgebraic F' x → ∀ ε : ℝ, 0 < ε → ∃ b ∈ F', ‖x - b‖ < ε)
    {a : Ω} (ha : IsAlgebraic F' a) (ha1 : ‖a‖ ≤ 1)
    (H : Subalgebra k Ω) (hH : IsDominatedHenselianSubring H) (hFH : normLeOneIn F' ⊆ (H : Set Ω)) : a ∈ H := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective

  have hval : ∀ x : Ω, IsAlgebraic F' x → x ≠ 0 → ∃ f ∈ F', f ≠ 0 ∧ ‖f‖ = ‖x‖ := by
    intro x hx hx0
    obtain ⟨f, hf, hxf⟩ := happ x hx ‖x‖ (norm_pos_iff.mpr hx0)
    have e : ‖f‖ = ‖x‖ := by
      have : f = x - (x - f) := by ring
      rw [this]; exact ultrametric_norm_sub_eq_left hxf
    refine ⟨f, hf, ?_, e⟩
    intro h0; rw [h0, norm_zero] at e; exact hx0 (norm_eq_zero.mp e.symm)
  have halgsub : ∀ x y : Ω, IsAlgebraic F' x → IsAlgebraic F' y → IsAlgebraic F' (x - y) := by
    intro x y hx hy
    have hx' : x ∈ algebraicClosure F' Ω := mem_algebraicClosure_iff.mpr hx
    have hy' : y ∈ algebraicClosure F' Ω := mem_algebraicClosure_iff.mpr hy
    exact mem_algebraicClosure_iff.mp (sub_mem hx' hy')

  have hint : IsIntegral F' a := ha.isIntegral
  obtain ⟨mΩ, hmΩ⟩ : ∃ mΩ : Polynomial Ω, mΩ = (minpoly F' a).map (algebraMap F' Ω) := ⟨_, rfl⟩
  have hmon : mΩ.Monic := hmΩ ▸ (minpoly.monic hint).map _
  have hm0 : mΩ ≠ 0 := hmon.ne_zero
  have hsp : mΩ.Splits := IsAlgClosed.splits mΩ
  obtain ⟨R, hR⟩ : ∃ R, R = mΩ.roots := ⟨_, rfl⟩
  have hroot_alg : ∀ r ∈ R, IsAlgebraic F' r := by
    intro r hr
    refine ⟨minpoly F' a, minpoly.ne_zero hint, ?_⟩
    rw [← eval_map_algebraMap, ← hmΩ]; rw [hR] at hr; exact (mem_roots hm0).mp hr
  have haR : a ∈ R := by
    rw [hR, mem_roots hm0]; show eval a mΩ = 0
    rw [hmΩ, eval_map_algebraMap]; exact minpoly.aeval F' a
  have hnd : R.Nodup := by
    rw [hR, hmΩ]; exact nodup_roots ((minpoly.irreducible hint).separable.map)
  obtain ⟨R', hR'⟩ : ∃ R', R' = R.erase a := ⟨_, rfl⟩
  have hRcons : R = a ::ₘ R' := by rw [hR']; exact (Multiset.cons_erase haR).symm
  have haR' : a ∉ R' := by rw [hR']; exact hnd.notMem_erase
  have hR'R : ∀ r ∈ R', r ∈ R := fun r hr => by rw [hRcons]; exact Multiset.mem_cons_of_mem hr
  have hev : ∀ y, mΩ.eval y = (R.map (fun r => y - r)).prod := by
    intro y; rw [hR]; exact hsp.eval_eq_prod_roots_of_monic hmon y
  obtain ⟨n, hn⟩ : ∃ n, n = mΩ.natDegree := ⟨_, rfl⟩
  have hcard : R.card = n := by
    have := congrArg natDegree (hsp.eq_prod_roots_of_monic hmon)
    rw [natDegree_multiset_prod_X_sub_C_eq_card] at this
    rw [hn, hR, this]

  have hcex : ∀ s : Multiset Ω, (∀ r ∈ s, r ≠ a ∧ IsAlgebraic F' r) →
      ∃ c ∈ F', c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ ∀ r ∈ s, ‖c‖ ≤ ‖a - r‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨1, one_mem _, one_ne_zero, by simp, by simp⟩
    | cons r s ih =>
      intro hs
      obtain ⟨c', hc'F, hc'0, hc'1, hc's⟩ :=
        ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
      obtain ⟨hra, hralg⟩ := hs r (Multiset.mem_cons_self _ _)
      have hg : ∃ g ∈ F', g ≠ 0 ∧ ‖g‖ ≤ 1 ∧ ‖g‖ ≤ ‖a - r‖ := by
        by_cases h1 : 1 ≤ ‖a - r‖
        · exact ⟨1, one_mem _, one_ne_zero, by simp, by simpa using h1⟩
        · push Not at h1
          obtain ⟨g, hgF, hg0, hgn⟩ :=
            hval (a - r) (halgsub a r ha hralg) (sub_ne_zero.mpr hra.symm)
          exact ⟨g, hgF, hg0, hgn ▸ h1.le, hgn.le⟩
      obtain ⟨g, hgF, hg0, hg1, hgr⟩ := hg
      refine ⟨c' * g, mul_mem hc'F hgF, mul_ne_zero hc'0 hg0, ?_, ?_⟩
      · rw [norm_mul]; exact mul_le_one₀ hc'1 (norm_nonneg _) hg1
      · intro r' hr'
        rw [norm_mul]
        rcases Multiset.mem_cons.mp hr' with h | hr''
        · rw [h]; exact (mul_le_of_le_one_left (norm_nonneg _) hc'1).trans hgr
        · exact (mul_le_of_le_one_right (norm_nonneg _) hg1).trans (hc's r' hr'')
  obtain ⟨c, hcF, hc0, hc1, hcR'⟩ := hcex R' (fun r hr =>
    ⟨fun h => haR' (h ▸ hr), hroot_alg r (hR'R r hr)⟩)
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  obtain ⟨b, hbF, hab⟩ := happ a ha ‖c‖ hcpos
  have hb1 : ‖b‖ ≤ 1 := by
    have : b = a - (a - b) := by ring
    rw [this]; exact ultrametric_norm_sub_le_one ha1 (hab.le.trans hc1)

  obtain ⟨w, hw⟩ : ∃ w : Ω → Ω, ∀ r, w r = (r - b) / c := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ := exists_natCast_succ_far_from_finset hk ((R'.map w).toFinset)
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap k Ω ((j : k) + 1) := ⟨_, rfl⟩
  rw [← hu] at hj
  have hu1 : ‖u‖ = 1 := by rw [hu]; exact hk _ (by exact_mod_cast Nat.succ_ne_zero j)
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  have huF : u ∈ F' := by rw [hu]; exact IntermediateField.algebraMap_mem _ _
  have hwR' : ∀ r ∈ R', 1 ≤ ‖w r‖ ∧ ‖w r - u‖ = ‖w r‖ := by
    intro r hr
    have hrb : ‖r - b‖ = ‖r - a‖ := by
      have e : r - b = (r - a) + (a - b) := by ring
      rw [e]; apply ultrametric_norm_add_eq_left
      rw [norm_sub_rev r a]; exact lt_of_lt_of_le hab (hcR' r hr)
    have h1 : 1 ≤ ‖w r‖ := by
      rw [hw, norm_div, hrb, le_div_iff₀ hcpos, one_mul, norm_sub_rev]; exact hcR' r hr
    refine ⟨h1, le_antisymm ?_ ?_⟩
    · exact (ultrametric_norm_sub_le_max _ _).trans (max_eq_left (hu1 ▸ h1)).le
    · rcases h1.lt_or_eq with hlt | heq
      · rw [ultrametric_norm_sub_eq_left (hu1 ▸ hlt)]
      · rw [← heq]
        exact hj (w r) (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem w hr))
  have hwa : ‖w a‖ < 1 := by
    rw [hw, norm_div, div_lt_one hcpos]; exact hab
  have hwau : ‖w a - u‖ = 1 := by rw [ultrametric_norm_sub_eq_right (hu1 ▸ hwa), hu1]
  have hwu0 : ∀ r ∈ R, w r - u ≠ 0 := by
    intro r hr
    rw [hRcons] at hr
    rcases Multiset.mem_cons.mp hr with h | hr'
    · rw [h]; intro h0; rw [h0, norm_zero] at hwau; exact zero_ne_one hwau
    · intro h0
      have h2 := (hwR' r hr').2
      have h3 := (hwR' r hr').1
      rw [h0, norm_zero] at h2
      linarith
  obtain ⟨z, hz⟩ : ∃ z : Ω → Ω, ∀ r, z r = w r / (w r - u) := ⟨_, fun _ => rfl⟩
  have hzR' : ∀ r ∈ R', ‖z r‖ = 1 := by
    intro r hr
    rw [hz, norm_div, (hwR' r hr).2]
    exact div_self (lt_of_lt_of_le zero_lt_one (hwR' r hr).1).ne'
  have hza : ‖z a‖ < 1 := by rw [hz, norm_div, hwau, div_one]; exact hwa
  have hz1 : ∀ r ∈ R, ‖z r‖ ≤ 1 := by
    intro r hr; rw [hRcons] at hr
    rcases Multiset.mem_cons.mp hr with h | hr'
    · rw [h]; exact hza.le
    · exact (hzR' r hr').le

  obtain ⟨M', hM'⟩ : ∃ M' : Polynomial Ω, M' = (R'.map (fun r => X - C (z r))).prod := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Polynomial Ω, M = (R.map (fun r => X - C (z r))).prod := ⟨_, rfl⟩
  have hMM' : M = (X - C (z a)) * M' := by
    rw [hM, hM', hRcons, Multiset.map_cons, Multiset.prod_cons]
  have hMc : ∀ i, ‖M.coeff i‖ ≤ 1 := by
    intro i
    have : M = ((R.map z).map (fun r => X - C r)).prod := by rw [hM, Multiset.map_map]; rfl
    rw [this]; apply norm_coeff_prod_X_sub_C_le_one
    intro r hr; obtain ⟨r0, hr0, rfl⟩ := Multiset.mem_map.mp hr; exact hz1 r0 hr0
  have hM'c : ∀ i, ‖M'.coeff i‖ ≤ 1 := by
    intro i
    have : M' = ((R'.map z).map (fun r => X - C r)).prod := by rw [hM', Multiset.map_map]; rfl
    rw [this]; apply norm_coeff_prod_X_sub_C_le_one
    intro r hr; obtain ⟨r0, hr0, rfl⟩ := Multiset.mem_map.mp hr; exact (hzR' r0 hr0).le
  have hMmon : M.Monic := by
    rw [hM]; exact monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_sub_C _)
  have hM'0 : ‖M'.coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero, hM', eval_multiset_prod, Multiset.map_map]
    apply norm_multiset_prod_eq_one_of_forall
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    simp only [Function.comp, eval_sub, eval_X, eval_C, zero_sub, norm_neg]
    exact hzR' r hr
  have hM0 : ‖M.coeff 0‖ < 1 := by
    rw [hMM', mul_coeff_zero, norm_mul, hM'0, mul_one]
    simpa using hza
  have hM1 : ‖M.coeff 1‖ = 1 := by
    have e : M = M' * (X - C (z a)) := by rw [hMM', mul_comm]
    have := @coeff_mul_X_sub_C _ _ M' (z a) 0
    rw [zero_add] at this
    rw [e, this, ultrametric_norm_sub_eq_left, hM'0]
    rw [hM'0, norm_mul]
    calc ‖M'.coeff 1‖ * ‖z a‖ ≤ 1 * ‖z a‖ := mul_le_mul_of_nonneg_right (hM'c 1) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hza

  obtain ⟨A, hA⟩ : ∃ A : Polynomial Ω, A = C b * (X - 1) + C (c * u) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Polynomial Ω,
      P = ∑ i ∈ Finset.range (n + 1), C (mΩ.coeff i) * A ^ i * (X - 1) ^ (n - i) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Ω, κ = mΩ.eval (b + c * u) := ⟨_, rfl⟩
  have hpt : ∀ x : Ω, x ≠ 1 → P.eval x = κ * M.eval x := by
    intro x hx
    have hβ : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    have hPe : P.eval x = (x - 1) ^ n * mΩ.eval ((b * (x - 1) + c * u * x) / (x - 1)) := by
      rw [hP, eval_finsetSum, eval_eq_sum_range (p := mΩ), ← hn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [eval_mul, eval_C, eval_pow, hA, eval_add, eval_X, eval_sub, eval_one]
      have e : (x - 1) ^ n = (x - 1) ^ i * (x - 1) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hin]
      rw [e, div_pow]
      have hβi : (x - 1) ^ i ≠ 0 := pow_ne_zero _ hβ
      field_simp
    rw [hPe, hev, hκ, hev, hM, eval_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul]
    have hpow : (x - 1) ^ n = (R.map (fun _ => x - 1)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    rw [hpow, ← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    simp only [Function.comp, eval_sub, eval_X, eval_C]
    exact mobius_substitution_factor hc0 (hw r) (hwu0 r hr) (hz r) hβ
  have hPM : P = C κ * M := by
    apply eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := {(1 : Ω)}ᶜ)
    · intro x hx
      simp only [Set.mem_ofPred_eq, eval_mul, eval_C]
      exact hpt x hx
    · exact (Set.finite_singleton _).infinite_compl
  have hκ0 : κ ≠ 0 := by
    rw [hκ, hev]
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0
    exact mobius_substitution_ne_zero hc0 (hw r) (hwu0 r hr) hr0
  have hmΩF : ∀ i, mΩ.coeff i ∈ F' := by
    intro i; rw [hmΩ, coeff_map, IntermediateField.algebraMap_apply]; exact SetLike.coe_mem _
  have hκF : κ ∈ F' := by
    rw [hκ]
    exact eval_mem_subalgebra_of_coeff_mem F'.toSubalgebra mΩ hmΩF
      (add_mem hbF (mul_mem hcF huF) : b + c * u ∈ F')
  have hX1 : (X - 1 : Polynomial Ω) ∈ lifts (algebraMap F' Ω) :=
    (mem_lifts _).mpr ⟨X - 1, by simp⟩
  have hPl : P ∈ lifts (algebraMap F' Ω) := by
    rw [hP]
    refine Subsemiring.sum_mem _ fun i _ => ?_
    refine Subsemiring.mul_mem _ (Subsemiring.mul_mem _ ?_ (Subsemiring.pow_mem _ ?_ _))
      (Subsemiring.pow_mem _ hX1 _)
    · rw [hmΩ, coeff_map]; exact C_mem_lifts _ _
    · rw [hA]
      refine Subsemiring.add_mem _ (Subsemiring.mul_mem _ ?_ hX1)
        (Subsemiring.mul_mem _ ?_ (X_mem_lifts _))
      · exact C_mem_lifts (algebraMap F' Ω) ⟨b, hbF⟩
      · exact C_mem_lifts (algebraMap F' Ω) ⟨c * u, mul_mem hcF huF⟩
  have hMF : ∀ i, M.coeff i ∈ F' := by
    intro i
    have h1 : P.coeff i = κ * M.coeff i := by rw [hPM, coeff_C_mul]
    have h2 : M.coeff i = κ⁻¹ * P.coeff i := by rw [h1, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).mp hPl i
    rw [h2, ← hy]
    exact mul_mem (inv_mem hκF) y.2

  obtain ⟨η, hηH, hηr, hηs⟩ := hH.2 M hMmon (fun i => hFH ⟨hMF i, hMc i⟩) hM0 hM1
  have hηz : η = z a := by
    have h0 : eval η M = 0 := hηr
    rw [hM, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h0
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hp0
    rw [hRcons] at hr
    rcases Multiset.mem_cons.mp hr with h | hr'
    · rw [hp0, h]
    · exfalso; rw [hp0, hzR' r hr'] at hηs; exact lt_irrefl _ hηs
  have hzaH : z a ∈ H := hηz ▸ hηH
  have hinv : (z a - 1)⁻¹ ∈ H := by
    apply hH.1.2 _ (sub_mem hzaH (one_mem _))
    rw [ultrametric_norm_sub_eq_right (by rw [norm_one]; exact hza), norm_one]
  have hbH : b ∈ H := hFH ⟨hbF, hb1⟩
  have hcH : c ∈ H := hFH ⟨hcF, hc1⟩
  have huH : u ∈ H := by rw [hu]; exact H.algebraMap_mem _
  rw [mobius_substitution_inverse hc0 hu0 (hw a) (hwu0 a haR) (hz a), div_eq_mul_inv]
  exact add_mem hbH (mul_mem hcH (mul_mem (mul_mem huH hzaH) hinv))

end Foliation.Curves.Local.Derivations
