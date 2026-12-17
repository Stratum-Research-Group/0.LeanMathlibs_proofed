import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ConstantEmbedding

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

section
variable (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]
include he

theorem coeff_neg_of_coeff_eq_zero_of_lt (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) (x : TeichmullerSeries p e R) (g : ℝ) (H : ∀ k < g, x.coeff k = 0) :
    (∀ k < g, (-x).coeff k = 0) ∧ (-x).coeff g = -x.coeff g := by
  have h1 := hd p e he R 0 x g (fun k hk => by rw [coeffZero_of_zeroAndOneEqSingle h p e he R k, H k hk])
  rwa [zero_sub, coeffZero_of_zeroAndOneEqSingle h p e he R g, zero_sub] at h1

theorem coeff_sub_teichmuller_eq_zero_of_lt (hd : CoeffSubOfCoeffEqBelow.{u}) (z : TeichmullerSeries p e R) (c : R) (h0 : z.coeff 0 = c) (hs : ∀ g ∈ z.support, ∃ n : ℕ, g = n * e) :
    ∀ k < e, (z - teichmuller c).coeff k = 0 :=
  (hd p e he R z (teichmuller c) e fun k hk => by
    by_cases hk0 : k = 0
    · rw [hk0, h0, coeff_teichmuller_zero]
    · rw [coeff_teichmuller_of_ne hk0]
      by_contra hne
      obtain ⟨n, hn⟩ := hs k hne
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hk0 (by simpa using hn)
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        nlinarith).1

omit he in
theorem eq_zero_of_mem_support_C {a : R} {g : ℝ} (hg : g ∈ (teichmuller a : TeichmullerSeries p e R).support) : g = 0 := by
  by_contra h0
  exact hg (coeff_teichmuller_of_ne h0 a)

theorem coeff_natCast_of_coeffAddOfCoeffZeroBelow (h : ZeroAndOneEqSingle.{u}) (ha : CoeffAddOfCoeffZeroBelow.{u}) (n : ℕ) :
    (∀ k < 0, (n : TeichmullerSeries p e R).coeff k = 0) ∧ (n : TeichmullerSeries p e R).coeff 0 = (n : R) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact ⟨fun k _ => coeffZero_of_zeroAndOneEqSingle h p e he R k, coeffZero_of_zeroAndOneEqSingle h p e he R 0⟩
  | succ n ih =>
    have h1 : (∀ k < 0, (1 : TeichmullerSeries p e R).coeff k = 0) ∧ (1 : TeichmullerSeries p e R).coeff 0 = 1 := by
      rw [(h p e he R).2]
      exact ⟨fun k hk => coeff_single_of_ne hk.ne 1, coeff_single_same 0 1⟩
    have h2 := ha p e he R (n : TeichmullerSeries p e R) 1 0 ih.1 h1.1
    rw [Nat.cast_succ, Nat.cast_succ]
    exact ⟨h2.1, by rw [h2.2, ih.2, h1.2]⟩

end

theorem C_add_of_supportAddNegMulSubset (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) (ha : CoeffAddOfCoeffZeroBelow.{u}) (hs : SupportAddNegMulSubset.{u}) : TeichmullerNormProperties.TeichmullerAddModHigher.{u} :=
  fun p _ e he R _ _ _ _ a b => by
    have hC : ∀ c : R, ∀ k < 0, (teichmuller c : TeichmullerSeries p e R).coeff k = 0 := fun c k hk => coeff_teichmuller_of_ne hk.ne c
    have hneg : ∀ c : R, ∀ g ∈ (-teichmuller c : TeichmullerSeries p e R).support, ∃ n : ℕ, g = n * e := fun c g hg => by
      obtain ⟨k, hk, n, hn⟩ := (hs p e he R (teichmuller c) 0).2.1 g hg
      rw [eq_zero_of_mem_support_C p e R hk, zero_add] at hn
      exact ⟨n, hn⟩
    refine ⟨coeff_sub_teichmuller_eq_zero_of_lt p e he R hd _ _ ?_ ?_, coeff_sub_teichmuller_eq_zero_of_lt p e he R hd _ _ ?_ ?_,
      coeff_sub_teichmuller_eq_zero_of_lt p e he R hd _ _ ?_ (hneg a)⟩
    · rw [(ha p e he R (teichmuller a) (teichmuller b) 0 (hC a) (hC b)).2, coeff_teichmuller_zero, coeff_teichmuller_zero]
    · intro g hg
      obtain ⟨k, hk, n, hn⟩ := (hs p e he R (teichmuller a) (teichmuller b)).1 g hg
      have hk0 : k = 0 := hk.elim (eq_zero_of_mem_support_C p e R) (eq_zero_of_mem_support_C p e R)
      rw [hk0, zero_add] at hn
      exact ⟨n, hn⟩
    · rw [(hd p e he R (teichmuller a) (teichmuller b) 0 (fun k hk => by rw [hC a k hk, hC b k hk])).2, coeff_teichmuller_zero,
        coeff_teichmuller_zero]
    · intro g hg
      rw [sub_eq_add_neg] at hg
      obtain ⟨k, hk, n, hn⟩ := (hs p e he R (teichmuller a) (-teichmuller b)).1 g hg
      rcases hk with hk | hk
      · rw [eq_zero_of_mem_support_C p e R hk, zero_add] at hn
        exact ⟨n, hn⟩
      · obtain ⟨m, hm⟩ := hneg b k hk
        exact ⟨m + n, by rw [hn, hm]; push_cast; ring⟩
    · rw [(coeff_neg_of_coeff_eq_zero_of_lt p e he R h hd (teichmuller a) 0 (hC a)).2, coeff_teichmuller_zero]

theorem C_add_norm_of_C_add (h : ZeroAndOneEqSingle.{u}) (hc : TeichmullerNormProperties.TeichmullerAddModHigher.{u}) : TeichmullerNormProperties.NormTeichmullerAddSubLe.{u} :=
  fun p _ e he κ _ _ _ _ a b =>
    ⟨(normLeExpIff_of_zeroAndOneEqSingle h p e he κ _ e).2 (hc p e he κ a b).1,
      (normLeExpIff_of_zeroAndOneEqSingle h p e he κ _ e).2 (hc p e he κ a b).2.1⟩

theorem natCast_p_ne_zero_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (hs : SingleMulSingle.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (κ : Type u) [Field κ]
    [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] : (p : TeichmullerSeries p e κ) ≠ 0 := fun h0 => by
  have h1 := norm_natCast_p_of_singleMulSingle h hs p e he κ
  rw [h0, norm_zero] at h1
  exact (Real.exp_pos _).ne h1

theorem not_C_add_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (hs : SingleMulSingle.{u}) : TeichmullerNormProperties.ExistsTeichmullerAddNe.{u} :=
  fun p _ e he κ _ _ _ _ => by
    by_contra H
    push_neg at H
    have h0 : (teichmuller 0 : TeichmullerSeries p e κ) = 0 := C_zero h p e he κ
    have h1 : (teichmuller 1 : TeichmullerSeries p e κ) = 1 := (h p e he κ).2.symm
    have hn : ∀ n : ℕ, (teichmuller (n : κ) : TeichmullerSeries p e κ) = n := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, Nat.cast_zero, h0]
      | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, H, ih, h1]
    have h2 := hn p
    rw [CharP.cast_eq_zero κ p, h0] at h2
    exact natCast_p_ne_zero_of_singleMulSingle h hs p e he κ h2.symm

theorem not_coeff_add_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (hs : SingleMulSingle.{u}) : TeichmullerNormProperties.ExistsCoeffAddNe.{u} :=
  fun p _ e he κ _ _ _ _ => by
    by_contra H
    push_neg at H
    have h0 : (0 : TeichmullerSeries p e κ).coeff e = 0 := coeffZero_of_zeroAndOneEqSingle h p e he κ e
    have h1 : (1 : TeichmullerSeries p e κ).coeff e = 0 := by
      have h2 : (1 : TeichmullerSeries p e κ) = single 0 1 := (h p e he κ).2
      rw [h2]
      exact coeff_single_of_ne he.ne' 1
    have hn : ∀ n : ℕ, (n : TeichmullerSeries p e κ).coeff e = 0 := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, h0]
      | succ n ih => rw [Nat.cast_succ, H, ih, h1, add_zero]
    have hp : (single e 1 : TeichmullerSeries p e κ) = (p : TeichmullerSeries p e κ) := (hs p e he κ).2
    have h3 := hn p
    rw [← hp, coeff_single_same] at h3
    exact one_ne_zero h3

theorem charZero_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (ha : CoeffAddOfCoeffZeroBelow.{u}) (hs : SingleMulSingle.{u}) : TeichmullerNormProperties.IsCharZero.{u} :=
  fun p _ e he κ _ _ _ _ => by
    obtain ⟨q, hq⟩ := CharP.exists (TeichmullerSeries p e κ)
    rcases CharP.char_is_prime_or_zero (TeichmullerSeries p e κ) q with hqp | rfl
    · exfalso
      have hq0 : (q : TeichmullerSeries p e κ) = 0 := CharP.cast_eq_zero _ q
      have h2 : (q : TeichmullerSeries p e κ).coeff 0 = (q : κ) := (coeff_natCast_of_coeffAddOfCoeffZeroBelow p e he κ h ha q).2
      have h1 : (q : κ) = 0 := by
        rw [← h2, hq0]
        exact coeffZero_of_zeroAndOneEqSingle h p e he κ 0
      have hpq : p ∣ q := (CharP.cast_eq_zero_iff κ p q).1 h1
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq Fact.out hqp).1 hpq
      subst hpq'
      exact natCast_p_ne_zero_of_singleMulSingle h hs p e he κ hq0
    · exact CharP.charP_to_charZero _

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
