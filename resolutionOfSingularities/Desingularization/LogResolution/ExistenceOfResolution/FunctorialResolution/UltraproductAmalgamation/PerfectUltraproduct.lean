import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.BoundedSequences
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.PerfectUltraproduct
open Filter Topology NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O₁ : Type u} [CommRing O₁] [IsDomain O₁] [CharP O₁ p] [PerfectRing O₁ p]
  {V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁} {ι : Type u} {U : Ultrafilter ι}

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.charP_ultraproductRing : CharP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
  have h : ((p : ℕ) : ι → O₁) = 0 := funext fun t => by simp [CharP.cast_eq_zero]
  rw [← map_natCast (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U) p, h, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_const_pow (a : O₁) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (fun _ => a) ^ n = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (fun _ => a ^ n) := by
  rw [← map_pow]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.frobenius_surjective_ultraproductRing : Function.Surjective (frobenius (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) p) := by
  intro x
  obtain ⟨ϖ0, hϖ0⟩ := V₁.exists_val (1 / 2) (by norm_num) (by norm_num)
  set ϖ1 := (frobeniusEquiv O₁ p).symm ϖ0
  have h1 : ϖ1 ^ p = ϖ0 := by
    have := frobenius_apply_frobeniusEquiv_symm O₁ p ϖ0
    rwa [frobenius_def] at this
  set r := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (fun _ => ϖ1)
  have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (r ^ p) = 1 / 2 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct_const_pow, h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct_const, hϖ0]
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (x * r ^ p) < 1 := by
    rw [map_mul, hr]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x * (1 / 2) ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one x) zero_le
      _ < 1 := by norm_num
  obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_sequenceToUltraproduct_eq_of_lt_one _ hlt
  set q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (fun t => (frobeniusEquiv O₁ p).symm (a t))
  have hq : q ^ p = x * r ^ p := by
    rw [← ha, ← map_pow]; congr 1; funext t
    have := frobenius_apply_frobeniusEquiv_symm O₁ p (a t)
    rwa [frobenius_def] at this
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U q ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U r := by
    refine le_of_pow_le_pow_left₀ (Fact.out : p.Prime).ne_zero zero_le ?_
    rw [← map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U) q, ← map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U) r, hq, map_mul]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (r ^ p) ≤ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (r ^ p) :=
          mul_le_mul_of_nonneg_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one x) zero_le
      _ = _ := one_mul _
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.dvd_of_ultraproductValuation_le q r hle
  refine ⟨z, ?_⟩
  have hr0 : r ^ p ≠ 0 := fun h0 => by rw [h0, map_zero] at hr; norm_num at hr
  rw [frobenius_def]
  apply mul_left_cancel₀ hr0
  rw [← mul_pow, ← hz, hq, mul_comm]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.perfectRing_ultraproductRing : PerfectRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) p := PerfectRing.ofSurjective _ _ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.frobenius_surjective_ultraproductRing

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_valuation_sub_eq_one_of_finset {R : Type*} [CommRing R] (w : Valuation R ℝ≥0) (hle : ∀ x, w x ≤ 1)
    (f : O₁ →+* R) (hf : ∀ a, w (f a) = V₁.v a) (s : Finset R) : ∃ y, ∀ x ∈ s, w (y - x) = 1 := by
  classical
  have hT : ∀ n : ℕ, ∃ T : Finset O₁, T.card = n ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → V₁.v (a - b) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨T, hTc, hT⟩ := ih
      obtain ⟨w0, hw0⟩ := V₁.res_infinite T
      have hnot : w0 ∉ T := fun h => by have := hw0 w0 h; simp at this
      refine ⟨insert w0 T, by rw [Finset.card_insert_of_notMem hnot, hTc], ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hw0 b hb'
      · rw [Valuation.map_sub_swap]; exact hw0 a ha'
      · exact hT a ha' b hb' hab
  obtain ⟨T, hTc, hT⟩ := hT (s.card + 1)
  by_contra hno
  push Not at hno
  have hbad : ∀ a ∈ T, ∃ x ∈ s, w (f a - x) < 1 := fun a _ => by
    obtain ⟨x, hx, hne⟩ := hno (f a)
    exact ⟨x, hx, lt_of_le_of_ne (hle _) hne⟩
  let g : O₁ → R := fun a => if h : ∃ x ∈ s, w (f a - x) < 1 then h.choose else 0
  have hg : ∀ a ∈ T, g a ∈ s ∧ w (f a - g a) < 1 := fun a ha => by
    simp only [g, dif_pos (hbad a ha)]; exact (hbad a ha).choose_spec
  obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [hTc]; exact Nat.lt_succ_self _) (fun a ha => (hg a ha).1)
  have h1 := (hg a ha).2
  have h2 := (hg b hb).2
  rw [← he, Valuation.map_sub_swap] at h2
  have : w (f a - f b) < 1 := by
    have e : f a - f b = (f a - g a) + (g a - f b) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)
  rw [← map_sub, hf, hT a ha b hb hab] at this
  exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.pow_dvd_iff_ultraproductValuation_le (ϖ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (n : ℕ) : ϖ ^ n ∣ x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U ϖ ^ n := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow]; exact mul_le_of_le_one_right zero_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one c)
  · intro h; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.dvd_of_ultraproductValuation_le _ _ (by rwa [map_pow])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.smodEq_pow_iff_ultraproductValuation_le (ϖ x y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {ϖ}) ^ n • ⊤ : Submodule (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U))] ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (x - y) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U ϖ ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.pow_dvd_iff_ultraproductValuation_le]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isAdicComplete_ultraproductRing (c : ι → ℕ) (hc : ∀ n, ∀ᶠ t in (U : Filter ι), n ≤ c t) (ϖ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) (hϖ : ϖ ≠ 0)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U ϖ < 1) : IsAdicComplete (Ideal.span {ϖ}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) := by
  classical
  set q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U ϖ with hqdef
  have hq0 : 0 < q := pos_iff_ne_zero.2 (fun h => hϖ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero _ h))
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have hle : ∀ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U x ≤ q ^ n := fun n => by
      have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.smodEq_pow_iff_ultraproductValuation_le ϖ x 0 n).1 (hx n); rwa [sub_zero] at this
    by_contra hne
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (fun h => hne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero _ h))) h1
    exact absurd (hle n) (not_le.2 hn)
  · have hd : ∀ m n, m ≤ n → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (f n - f m) ≤ q ^ m := fun m n hmn => by
      rw [Valuation.map_sub_swap]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.smodEq_pow_iff_ultraproductValuation_le ϖ _ _ m).1 (hf hmn)
    obtain ⟨m0, hm0⟩ := NNReal.exists_pow_lt_of_lt_one (show (0 : ℝ≥0) < 1 / 2 by norm_num) h1
    have h2q : 2 * q ^ m0 ≤ 1 := by
      calc 2 * q ^ m0 ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
    set F : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U := fun n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.representative (f n) with hFdef
    have hF : ∀ n, Ideal.Quotient.mk _ (F n) = f n := fun n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.mk_representative _
    set G : ℕ → ι → FractionRing O₁ := fun n => (F n : ι → FractionRing O₁) with hGdef
    have hev : ∀ m k, m ≤ k → ∀ᶠ t in (U : Filter ι), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (G k t - G m t) < 2 * q ^ m := by
      intro m k hmk
      have hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation (F k - F m) ≤ q ^ m := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk, map_sub, hF, hF]; exact hd m k hmk
      have hlt : q ^ m < 2 * q ^ m := by
        calc q ^ m = 1 * q ^ m := (one_mul _).symm
          _ < 2 * q ^ m := mul_lt_mul_of_pos_right one_lt_two (pow_pos hq0 m)
      exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation (F k - F m)).eventually_lt_const (lt_of_le_of_lt hw hlt)).mono fun t ht => ht
    let A : ℕ → Set ι := fun n => {t | n ≤ c t ∧ ∀ m ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1),
      m ≤ k → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (G k t - G m t) < 2 * q ^ m}
    have hA : ∀ n, ∀ᶠ t in (U : Filter ι), t ∈ A n := fun n => by
      refine (hc n).and ?_
      rw [eventually_all_finset]; intro m _
      rw [eventually_all_finset]; intro k _
      by_cases hmk : m ≤ k
      · exact (hev m k hmk).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hmk
    let N : ι → ℕ := fun t => Nat.findGreatest (fun n => t ∈ A n) (c t)
    let L : ι → FractionRing O₁ := fun t => G (N t) t
    have hL : ∀ m, ∀ᶠ t in (U : Filter ι), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (L t - G m t) < 2 * q ^ m := fun m => by
      filter_upwards [hA m] with t ht
      have hmN : m ≤ N t := Nat.le_findGreatest ht.1 ht
      have hN : t ∈ A (N t) := Nat.findGreatest_spec (P := fun n => t ∈ A n) ht.1 ht
      exact hN.2 m (Finset.mem_range.2 (by omega)) (N t) (Finset.mem_range.2 (by omega)) hmN
    have hsplit : ∀ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (L t) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (G m0 t)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (L t - G m0 t)) := fun t => by
      have e : L t = G m0 t + (L t - G m0 t) := by ring
      conv_lhs => rw [e]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁).map_add _ _
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_tendsto_of_eventually_le U (fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (L t)) 2 (by
      filter_upwards [hL m0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation (F m0)).eventually_lt_const
        (lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_one _) one_lt_two)] with t h1 h2
      exact (hsplit t).trans (max_le h2.le (h1.le.trans (h2q.trans one_le_two))))
    have hy1 : y ≤ 1 := by
      have := le_of_tendsto_of_tendsto hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation (F m0)).max (tendsto_const_nhds (x := (1 : ℝ≥0))))
        (by
          filter_upwards [hL m0] with t h1
          exact (hsplit t).trans (max_le_max le_rfl (h1.le.trans h2q)))
      exact this.trans (max_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.limitValuation_le_one _) le_rfl)
    let Ls : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.boundedSequences V₁ U := ⟨L, y, hy1, hy⟩
    refine ⟨Ideal.Quotient.mk _ Ls, fun n => ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.smodEq_pow_iff_ultraproductValuation_le]
    have hwn : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (f m - Ideal.Quotient.mk _ Ls) ≤ 2 * q ^ m := fun m => by
      rw [← hF m, ← map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_mk]
      refine le_of_tendsto (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.tendsto_limitValuation _) ?_
      filter_upwards [hL m] with t ht
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.fractionValuation V₁ (G m t - L t) ≤ 2 * q ^ m
      rw [Valuation.map_sub_swap]; exact ht.le
    have e : f n - Ideal.Quotient.mk _ Ls = (f n - f (n + m0)) + (f (n + m0) - Ideal.Quotient.mk _ Ls) := by ring
    rw [e]
    refine ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U).map_add _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_sub_swap]; exact hd n (n + m0) (by omega)
    · refine (hwn _).trans ?_
      calc 2 * q ^ (n + m0) = q ^ n * (2 * q ^ m0) := by ring
        _ ≤ q ^ n * 1 := by gcongr
        _ = q ^ n := mul_one _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.PerfectUltraproduct
