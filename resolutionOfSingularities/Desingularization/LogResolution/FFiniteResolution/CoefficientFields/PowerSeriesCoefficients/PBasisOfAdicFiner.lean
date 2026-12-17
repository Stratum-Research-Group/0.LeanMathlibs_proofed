import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CompletionPBasis
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)

include hw in
theorem pow_le_closedBallIdeal_pow {J : Ideal R} {c : ℝ≥0}
    (hJ : J ≤ closedBallIdeal w R hw c) : ∀ n, J ^ n ≤ closedBallIdeal w R hw (c ^ n) := by
  intro n
  induction n with
  | zero => intro x _; rw [mem_closedBallIdeal, pow_zero]; exact hw x
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    rw [mem_closedBallIdeal]
    show w ((a : Ω) * b) ≤ c ^ (n + 1)
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih ha) (hJ hb)

include hw in
theorem exists_lt_one_le_closedBallIdeal [IsNoetherianRing R] (M : Ideal R) (hM : ∀ x ∈ M, w (x : Ω) < 1) :
    ∃ c : ℝ≥0, c < 1 ∧ M ≤ closedBallIdeal w R hw c := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian M : M.FG)
  refine ⟨s.sup (fun x : R => w (x : Ω)), ?_, ?_⟩
  · rw [Finset.sup_lt_iff zero_lt_one]
    intro x hx
    exact hM x (hs ▸ Submodule.subset_span hx)
  · rw [← hs]
    show Ideal.span (s : Set R) ≤ _
    rw [Ideal.span_le]
    intro x hx
    exact Finset.le_sup (f := fun x : R => w (x : Ω)) hx

include hw in
theorem valuation_sub_le_pow_of_sub_mem_pow {c : ℝ≥0} (hI : spanValuationLtOne w R ≤ closedBallIdeal w R hw c) {h : Ω} {s : ℕ → R}
    (hs : ∀ N, s (N + 1) - s N ∈ spanValuationLtOne w R ^ N)
    (hl : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (h - s N) < ε) (N : ℕ) :
    w (h - s N) ≤ c ^ N := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N₀, hN₀⟩ := hl (w (h - s N)) (lt_of_le_of_lt zero_le hlt)
  have h1 := hN₀ (max N₀ N) (le_max_left _ _)
  have h2 : w (((s (max N₀ N) - s N : R)) : Ω) ≤ c ^ N :=
    pow_le_closedBallIdeal_pow w R hw hI N (sub_mem_pow_of_succ_sub_mem_pow hs N _ (le_max_right _ _))
  push_cast at h2
  have e : h - s N = (h - s (max N₀ N)) + ((s (max N₀ N) : Ω) - s N) := by ring
  have h3 := w.map_add (h - s (max N₀ N)) ((s (max N₀ N) : Ω) - s N)
  rw [← e] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt h1 (h2.trans_lt hlt)))

theorem eq_zero_of_forall_valuation_lt {x : Ω} (h : ∀ ε : ℝ≥0, 0 < ε → w x < ε) : x = 0 := by
  by_contra hx
  have hpos : 0 < w x := (Valuation.pos_iff w).2 hx
  exact lt_irrefl _ (h _ hpos)

end

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {n : ℕ} (R : Subring Ω) (t : Fin n → Ω)

theorem pMonomial_mem (htR : ∀ i, t i ∈ R) (I : Fin n → Fin p) : PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ R :=
  Subring.prod_mem _ fun i _ => Subring.pow_mem _ (htR i) _

theorem valuation_sum_pMonomial_mul_pow_le (w : Valuation Ω ℝ≥0) (ht : ∀ i, w (t i) ≤ 1) (d : (Fin n → Fin p) → Ω) (b : ℝ≥0)
    (hb1 : b ≤ 1) (hd : ∀ I, w (d I) ≤ b) : w (∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * d I ^ p) ≤ b := by
  refine w.map_sum_le fun I _ => ?_
  have h1 : w (PBasisAndFrobeniusFiniteness.pMonomial p t I) ≤ 1 := by
    unfold PBasisAndFrobeniusFiniteness.pMonomial
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun i _ => zero_le) (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (ht i))
  have h2 : w (d I) ^ p ≤ w (d I) :=
    pow_le_of_le_one zero_le ((hd I).trans hb1) (Fact.out : p.Prime).ne_zero
  rw [map_mul, map_pow]
  calc w (PBasisAndFrobeniusFiniteness.pMonomial p t I) * w (d I) ^ p ≤ 1 * b := mul_le_mul' h1 (h2.trans (hd I))
    _ = b := one_mul b

variable (hsp : PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t)
  (hind : ∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0)

include hsp in
theorem exists_eq_sum_pMonomial_of_mem_span_pow (M : Ideal R) (k : ℕ) (x : R)
    (hx : x ∈ Ideal.span ((fun y : R => y ^ p) '' ((M ^ k : Ideal R) : Set R))) :
    ∃ b : (Fin n → Fin p) → R, (∀ I, b I ∈ M ^ k) ∧ (x : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (b I : Ω) ^ p := by
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hx
  subst hfg
  have key : ∀ s : Finset (Fin m), ∃ b : (Fin n → Fin p) → R, (∀ I, b I ∈ M ^ k) ∧
      (((∑ i ∈ s, f i • (g i : R) : R)) : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (b I : Ω) ^ p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun I => zero_mem _, ?_⟩
      simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | insert j s hj ih =>
      obtain ⟨b, hb, he⟩ := ih
      obtain ⟨y, hy, hyeq⟩ := (g j).2
      obtain ⟨e, heR, hfe⟩ := hsp (f j : Ω) (f j).2
      refine ⟨fun I => b I + ⟨e I, heR I⟩ * y, fun I => Ideal.add_mem _ (hb I) (Ideal.mul_mem_left _ _ hy), ?_⟩
      rw [Finset.sum_insert hj]
      have hg : ((g j : R) : Ω) = (y : Ω) ^ p := by rw [← hyeq]; push_cast; rfl
      simp only [smul_eq_mul] at he ⊢
      push_cast at he ⊢
      rw [he, hg, hfe]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [add_pow_char, mul_pow]
      ring
  simpa using key Finset.univ

include hsp hind in
theorem exists_pow_coeff_mem_pow_of_eq_sum_pMonomial (M : Ideal R) (hMfg : M.FG) (k : ℕ) : ∃ K : ℕ, ∀ x : R, x ∈ M ^ K →
    ∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → (x : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p →
      ∀ I, ∃ h : a I ∈ R, (⟨a I, h⟩ : R) ∈ M ^ k := by
  have hrad : M ≤ (Ideal.span ((fun y : R => y ^ p) '' ((M ^ k : Ideal R) : Set R))).radical := by
    intro x hx
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.subset_span ⟨x ^ k, Ideal.pow_mem_pow hx k, rfl⟩
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hMfg
  refine ⟨K, fun x hx a ha hxa I => ?_⟩
  obtain ⟨b, hb, hxb⟩ := exists_eq_sum_pMonomial_of_mem_span_pow p R t hsp M k x (hK hx)
  have h0 := hind (fun I => a I - b I) (fun I => R.sub_mem (ha I) (b I).2) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hxa, ← hxb, sub_self])
  refine ⟨ha I, ?_⟩
  have : (⟨a I, ha I⟩ : R) = b I := Subtype.ext (sub_eq_zero.1 (h0 I))
  rw [this]
  exact hb I

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

theorem completionPBasisOfPBasisOfAdicFiner (p : ℕ) [Fact p.Prime] : CompletionPBasisOfPBasisOfAdicFiner.{u} p := by
  intro Ω _ _ w hcomp R _ _ hR hinj n t htR hsp hind
  have hw : ∀ x : R, w (x : Ω) ≤ 1 := fun x => (hR x).1
  have hII : spanValuationLtOne w R = IsLocalRing.maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]; intro x hx; exact (hR x).2.2 hx
    · intro x hx; exact Ideal.subset_span ((hR x).2.1 hx)
  have hMw : ∀ x ∈ IsLocalRing.maximalIdeal R, w (x : Ω) < 1 := fun x hx => (hR x).2.1 hx
  obtain ⟨c, hc1, hMc⟩ := exists_lt_one_le_closedBallIdeal w R hw _ hMw
  have hMfg : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  have ht1 : ∀ i, w (t i) ≤ 1 := fun i => hw ⟨t i, htR i⟩
  choose K hK using exists_pow_coeff_mem_pow_of_eq_sum_pMonomial p R t hsp hind _ hMfg
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨r, hr, hlim⟩ := hf
    choose a ha hra using fun N => hsp (r N : Ω) (r N).2
    have key : ∀ k N' N, K k ≤ N' → N' ≤ N → ∀ I, ∃ h : a N I - a N' I ∈ R,
        (⟨_, h⟩ : R) ∈ IsLocalRing.maximalIdeal R ^ k := by
      intro k N' N hk hle
      refine hK k (r N - r N') ?_ (fun I => a N I - a N' I) (fun I => R.sub_mem (ha N I) (ha N' I)) ?_
      · have : r N - r N' ∈ spanValuationLtOne w R ^ N' := sub_mem_pow_of_succ_sub_mem_pow hr N' N hle
        rw [hII] at this
        exact Ideal.pow_le_pow_right hk this
      · push_cast
        rw [hra N, hra N']
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    let Km : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup K + k
    have hKm : ∀ k, K k ≤ Km k := fun k =>
      (Finset.le_sup (f := K) (Finset.mem_range.2 (Nat.lt_succ_self k))).trans (Nat.le_add_right _ _)
    have hKmono : ∀ k, Km k ≤ Km (k + 1) := fun k =>
      Nat.add_le_add (Finset.sup_mono (Finset.range_subset_range.2 (Nat.le_succ _))) (Nat.le_succ _)
    have hKk : ∀ k, k ≤ Km k := fun k => Nat.le_add_left _ _
    let s : (Fin n → Fin p) → ℕ → R := fun I k => ⟨a (Km k) I, ha _ I⟩
    have hs : ∀ I k, s I (k + 1) - s I k ∈ IsLocalRing.maximalIdeal R ^ k := by
      intro I k
      obtain ⟨h, hm⟩ := key k (Km k) (Km (k + 1)) (hKm k) (hKmono k) I
      have e : s I (k + 1) - s I k = ⟨_, h⟩ := Subtype.ext rfl
      rw [e]
      exact hm
    have hsm : ∀ I k m, k ≤ m → w ((s I m : Ω) - s I k) ≤ c ^ k := by
      intro I k m hkm
      have h1 := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion.pow_le_closedBallIdeal_pow w R hw hMc k (sub_mem_pow_of_succ_sub_mem_pow (hs I) k m hkm)
      rw [mem_closedBallIdeal] at h1
      push_cast at h1
      exact h1
    have hcau : ∀ I, ∃ α : Ω, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ k ≥ N, w ((s I k : Ω) - α) < ε := by
      intro I
      refine hcomp (fun k => (s I k : Ω)) fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
      refine ⟨N, fun m hm k hk => ?_⟩
      rcases le_total k m with hkm | hmk
      · exact (hsm I k m hkm).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hk).trans_lt hN)
      · rw [Valuation.map_sub_swap]
        exact (hsm I m k hmk).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hm).trans_lt hN)
    choose α hα using hcau
    refine ⟨α, fun I => ⟨s I, fun k => by show _ ∈ spanValuationLtOne w R ^ k; rw [hII]; exact hs I k, fun ε hε => ?_⟩, ?_⟩
    · obtain ⟨N, hN⟩ := hα I ε hε
      exact ⟨N, fun k hk => by rw [Valuation.map_sub_swap]; exact hN k hk⟩
    · have hsr : ∀ k, ((r (Km k) : R) : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (s I k : Ω) ^ p := fun k => hra (Km k)
      apply eq_of_sub_eq_zero
      apply eq_zero_of_forall_valuation_lt w
      intro ε hε
      have hε2 : ε / 2 < ε := half_lt_self hε
      have hε' : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
      choose NI hNI using fun I => hα I _ hε'
      obtain ⟨N0, hN0⟩ := hlim ε hε
      have e : ∀ k, f - ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * α I ^ p =
          (f - r (Km k)) + ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * ((s I k : Ω) - α I) ^ p := by
        intro k
        rw [hsr k]
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [e (max N0 (Finset.univ.sup NI))]
      refine w.map_add_lt (hN0 _ ((le_max_left _ _).trans (hKk _))) ?_
      refine lt_of_le_of_lt (valuation_sum_pMonomial_mul_pow_le p t w ht1 _ _ (min_le_right _ _) fun I => (hNI I _ ?_).le)
        ((min_le_left _ _).trans_lt hε2)
      exact (Finset.le_sup (f := NI) (Finset.mem_univ I)).trans (le_max_right _ _)
  · intro β hβ hsum I0
    have hIc : spanValuationLtOne w R ≤ closedBallIdeal w R hw c := hII ▸ hMc
    choose s hs hsl using hβ
    have hu : ∀ I N, w (β I - s I N) ≤ c ^ N := fun I N => valuation_sub_le_pow_of_sub_mem_pow w R hw hIc (hs I) (hsl I) N
    apply eq_zero_of_forall_valuation_lt w
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hc1
    obtain ⟨εK, hεK, hK'⟩ := hinj (K k)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hεK hε) hc1
    have hcN1 : c ^ N ≤ 1 := pow_le_one₀ zero_le hc1.le
    let S : R := ∑ I, ⟨PBasisAndFrobeniusFiniteness.pMonomial p t I, pMonomial_mem p R t htR I⟩ * s I N ^ p
    have hS : (S : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (s I N : Ω) ^ p := by
      simp only [S]
      push_cast
      rfl
    have hSw : w (S : Ω) ≤ c ^ N := by
      have e : (S : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * ((s I N : Ω) - β I) ^ p := by
        rw [hS]
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, hsum, sub_zero]
      rw [e]
      exact valuation_sum_pMonomial_mul_pow_le p t w ht1 _ _ hcN1 fun I => by rw [Valuation.map_sub_swap]; exact hu I N
    have hSM : S ∈ IsLocalRing.maximalIdeal R ^ (K k) := hK' S (hSw.trans_lt (hN.trans_le (min_le_left _ _)))
    obtain ⟨h0, hm⟩ := hK k S hSM (fun I => (s I N : Ω)) (fun I => (s I N).2) hS I0
    have hw0 : w (s I0 N : Ω) ≤ c ^ k := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion.pow_le_closedBallIdeal_pow w R hw hMc k hm
    have e : β I0 = (β I0 - s I0 N) + s I0 N := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _)
      (max_lt ((hu I0 N).trans_lt (hN.trans_le (min_le_right _ _))) (hw0.trans_lt hk))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
