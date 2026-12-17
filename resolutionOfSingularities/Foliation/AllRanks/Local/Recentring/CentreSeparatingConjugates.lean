import Foliation.AllRanks.Local.Statement.ValuativeDerivations
import Foliation.Curves.Local.Derivations.NegLogNormBasic
namespace Foliation.AllRanks.Local.Recentring end Foliation.AllRanks.Local.Recentring

universe u

namespace Foliation.AllRanks.Local.GoodLocus

section

open Polynomial

section Dom

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]

def _root_.Foliation.AllRanks.Local.Recentring.IsDominantIndex (f : Polynomial Ω) (r : ℝ) (s : ℕ) : Prop :=
  f.coeff s ≠ 0 ∧ (∀ i, ‖f.coeff i‖ * r ^ i ≤ ‖f.coeff s‖ * r ^ s) ∧
    ∀ i < s, ‖f.coeff i‖ * r ^ i < ‖f.coeff s‖ * r ^ s

lemma _root_.Foliation.AllRanks.Local.Recentring.isDominantIndex_unique {f : Polynomial Ω} {r : ℝ} {s s' : ℕ} (h : Recentring.IsDominantIndex f r s) (h' : Recentring.IsDominantIndex f r s') : s = s' := by
  rcases lt_trichotomy s s' with hl | he | hg
  · exact absurd (h.2.1 s') (not_le.mpr (h'.2.2 s hl))
  · exact he
  · exact absurd (h'.2.1 s) (not_le.mpr (h.2.2 s' hg))

lemma _root_.Foliation.AllRanks.Local.Recentring.isDominantIndex_one (r : ℝ) : Recentring.IsDominantIndex (1 : Polynomial Ω) r 0 := by
  refine ⟨by simp, fun i => ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rcases i with _ | i
  · simp
  · simp [coeff_one]

lemma _root_.Foliation.AllRanks.Local.Recentring.norm_sub_le_max_norm (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma _root_.Foliation.AllRanks.Local.Recentring.norm_le_norm_sub_of_norm_lt {a b : Ω} (hab : ‖b‖ < ‖a‖) : ‖a‖ ≤ ‖a - b‖ := by
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at this
  rcases le_max_iff.mp this with h | h
  · exact h
  · exact absurd h (not_le.mpr hab)

lemma _root_.Foliation.AllRanks.Local.Recentring.isDominantIndex_mul_X_sub_C {f : Polynomial Ω} {r : ℝ} (hr : 0 < r) {s : ℕ} (h : Recentring.IsDominantIndex f r s) (z : Ω) :
    Recentring.IsDominantIndex (f * (X - C z)) r (if ‖z‖ < r then s + 1 else s) := by
  obtain ⟨h0, hle, hlt⟩ := h
  have hMpos : 0 < ‖f.coeff s‖ * r ^ s := mul_pos (norm_pos_iff.mpr h0) (pow_pos hr s)
  have hcoef : ∀ i, (f * (X - C z)).coeff i = (f * X).coeff i - f.coeff i * z := by
    intro i; rw [mul_sub, coeff_sub, coeff_mul_C]
  have hA : ∀ i, ‖(f * X).coeff i‖ * r ^ i ≤ (‖f.coeff s‖ * r ^ s) * r := by
    intro i; rcases i with _ | i
    · simp only [coeff_mul_X_zero, norm_zero, zero_mul]; positivity
    · rw [coeff_mul_X, pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle i) hr.le
  have hAlt : ∀ i ≤ s, ‖(f * X).coeff i‖ * r ^ i < (‖f.coeff s‖ * r ^ s) * r := by
    intro i hi; rcases i with _ | i
    · simp only [coeff_mul_X_zero, norm_zero, zero_mul]; positivity
    · rw [coeff_mul_X, pow_succ, ← mul_assoc]; exact mul_lt_mul_of_pos_right (hlt i (by omega)) hr
  have hAeq : ‖(f * X).coeff (s + 1)‖ * r ^ (s + 1) = (‖f.coeff s‖ * r ^ s) * r := by
    rw [coeff_mul_X, pow_succ, ← mul_assoc]
  have hB : ∀ i, ‖f.coeff i * z‖ * r ^ i = ‖z‖ * (‖f.coeff i‖ * r ^ i) := by
    intro i; rw [norm_mul]; ring
  have hg : ∀ i, ‖(f * (X - C z)).coeff i‖ * r ^ i ≤
      max (‖(f * X).coeff i‖ * r ^ i) (‖z‖ * (‖f.coeff i‖ * r ^ i)) := by
    intro i
    rw [hcoef, ← hB, ← max_mul_of_nonneg _ _ (pow_nonneg hr.le i)]
    exact mul_le_mul_of_nonneg_right (Recentring.norm_sub_le_max_norm _ _) (pow_nonneg hr.le i)
  split_ifs with hz
  · have hBlt : ∀ i, ‖z‖ * (‖f.coeff i‖ * r ^ i) < (‖f.coeff s‖ * r ^ s) * r := by
      intro i
      calc ‖z‖ * (‖f.coeff i‖ * r ^ i) ≤ ‖z‖ * (‖f.coeff s‖ * r ^ s) :=
            mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
        _ < r * (‖f.coeff s‖ * r ^ s) := mul_lt_mul_of_pos_right hz hMpos
        _ = (‖f.coeff s‖ * r ^ s) * r := mul_comm _ _
    have htop : (‖f.coeff s‖ * r ^ s) * r ≤ ‖(f * (X - C z)).coeff (s + 1)‖ * r ^ (s + 1) := by
      rw [hcoef]
      have hlt1 : ‖f.coeff (s + 1) * z‖ < ‖(f * X).coeff (s + 1)‖ := by
        have h1 := hBlt (s + 1)
        rw [← hB, ← hAeq] at h1
        exact lt_of_mul_lt_mul_right h1 (pow_nonneg hr.le _)
      rw [← hAeq]
      exact mul_le_mul_of_nonneg_right (Recentring.norm_le_norm_sub_of_norm_lt hlt1) (pow_nonneg hr.le _)
    refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
    · intro h0'
      rw [h0', norm_zero, zero_mul] at htop
      linarith [mul_pos hMpos hr]
    · exact ((hg i).trans (max_le (hA i) (hBlt i).le)).trans htop
    · exact lt_of_lt_of_le (lt_of_le_of_lt (hg i) (max_lt (hAlt i (by omega)) (hBlt i))) htop
  · have hz' : r ≤ ‖z‖ := not_lt.mp hz
    have hzpos : 0 < ‖z‖ := hr.trans_le hz'
    have hMr : (‖f.coeff s‖ * r ^ s) * r ≤ ‖z‖ * (‖f.coeff s‖ * r ^ s) := by
      rw [mul_comm ‖z‖]; exact mul_le_mul_of_nonneg_left hz' hMpos.le
    have hBle : ∀ i, ‖z‖ * (‖f.coeff i‖ * r ^ i) ≤ ‖z‖ * (‖f.coeff s‖ * r ^ s) :=
      fun i => mul_le_mul_of_nonneg_left (hle i) (norm_nonneg _)
    have hBlt' : ∀ i < s, ‖z‖ * (‖f.coeff i‖ * r ^ i) < ‖z‖ * (‖f.coeff s‖ * r ^ s) :=
      fun i hi => mul_lt_mul_of_pos_left (hlt i hi) hzpos
    have htop : ‖z‖ * (‖f.coeff s‖ * r ^ s) ≤ ‖(f * (X - C z)).coeff s‖ * r ^ s := by
      rw [hcoef]
      have hlt1 : ‖(f * X).coeff s‖ < ‖f.coeff s * z‖ := by
        have h1 := (hAlt s le_rfl).trans_le hMr
        rw [← hB] at h1
        exact lt_of_mul_lt_mul_right h1 (pow_nonneg hr.le _)
      rw [← hB, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (Recentring.norm_le_norm_sub_of_norm_lt hlt1) (pow_nonneg hr.le _)
    refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
    · intro h0'
      rw [h0', norm_zero, zero_mul] at htop
      linarith [mul_pos hzpos hMpos]
    · exact ((hg i).trans (max_le ((hA i).trans hMr) (hBle i))).trans htop
    · exact lt_of_lt_of_le (lt_of_le_of_lt (hg i)
        (max_lt ((hAlt i hi.le).trans_le hMr) (hBlt' i hi))) htop

lemma _root_.Foliation.AllRanks.Local.Recentring.isDominantIndex_prod_X_sub_C {r : ℝ} (hr : 0 < r) (S : Multiset Ω) :
    Recentring.IsDominantIndex (S.map (fun a => X - C a)).prod r (S.filter (fun a => ‖a‖ < r)).card := by
  induction S using Multiset.induction_on with
  | empty => simpa using Recentring.isDominantIndex_one (Ω := Ω) r
  | cons z S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, Multiset.filter_cons]
    have := Recentring.isDominantIndex_mul_X_sub_C hr ih z
    convert this using 1
    split_ifs <;> simp

lemma _root_.Foliation.AllRanks.Local.Recentring.isDominantIndex_of_C_mul {f : Polynomial Ω} {r : ℝ} {s : ℕ} {c : Ω} (hc : c ≠ 0) (h : Recentring.IsDominantIndex (C c * f) r s) :
    Recentring.IsDominantIndex f r s := by
  obtain ⟨h0, hle, hlt⟩ := h
  rw [coeff_C_mul] at h0
  simp only [coeff_C_mul, norm_mul, mul_assoc] at hle hlt
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  exact ⟨fun h' => h0 (by rw [h', mul_zero]), fun i => le_of_mul_le_mul_left (hle i) hcpos,
    fun i hi => lt_of_mul_lt_mul_left (hlt i hi) hcpos.le⟩

lemma _root_.Foliation.AllRanks.Local.Recentring.isDominantIndex_iterate_derivative {f : Polynomial Ω} {r : ℝ} (hr : 0 < r) {s k : ℕ} (hk : k ≤ s)
    (hN : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) (h : Recentring.IsDominantIndex f r s) :
    Recentring.IsDominantIndex (derivative^[k] f) r (s - k) := by
  obtain ⟨h0, hle, hlt⟩ := h
  have hc : ∀ m, ‖(derivative^[k] f).coeff m‖ * r ^ m * r ^ k = ‖f.coeff (m + k)‖ * r ^ (m + k) := by
    intro m
    rw [coeff_iterate_derivative, nsmul_eq_mul, norm_mul,
      hN _ (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega))), one_mul, mul_assoc, ← pow_add]
  have hrk : 0 < r ^ k := pow_pos hr k
  have hs : s - k + k = s := Nat.sub_add_cancel hk
  refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_iterate_derivative, hs, nsmul_eq_mul]
    refine mul_ne_zero ?_ h0
    intro h'
    have := hN (s.descFactorial k) (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hk))
    rw [h', norm_zero] at this
    exact zero_ne_one this
  · apply le_of_mul_le_mul_right _ hrk
    rw [hc, hc, hs]; exact hle _
  · apply lt_of_mul_lt_mul_right _ hrk.le
    rw [hc, hc, hs]; exact hlt _ (by omega)

end Dom

end

open Curves.Local.Derivations Polynomial Recentring

theorem _root_.Foliation.AllRanks.Local.Recentring.exists_centre_separating_conjugates {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.ExistsCentreSeparatingConjugates K F := by
  intro hStd E y ρ ⟨a₀, ha₀, hya₀⟩
  obtain ⟨⟨hchar, -, hset⟩, -⟩ := hStd
  have : CharZero k := hchar
  have : IsAlgClosed Ω := hset.isAlgClosed
  have hr : 0 < Real.exp (-ρ) := Real.exp_pos _
  have hN : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1 := by
    intro n hn
    have := hset.norm_algebraMap_eq_one (n : k) (Nat.cast_ne_zero.mpr hn)
    rwa [_root_.map_natCast] at this
  have halg : IsAlgebraic E a₀ := by
    have h1 : a₀ ∈ algebraicClosure E Ω := ha₀
    exact mem_algebraicClosure_iff.mp h1
  obtain ⟨P, hP⟩ : ∃ P, P = minpoly E a₀ := ⟨_, rfl⟩
  have hPm : (P.map (algebraMap E Ω)).Monic := by rw [hP]; exact (minpoly.monic halg.isIntegral).map _
  have hQ : ((P.map (algebraMap E Ω)).comp (X + C y)).Monic := hPm.comp_X_add_C y
  have hcomp : ∀ j : ℕ, derivative^[j] ((P.map (algebraMap E Ω)).comp (X + C y)) =
      (derivative^[j] (P.map (algebraMap E Ω))).comp (X + C y) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, derivative_comp, Function.iterate_succ_apply']
      simp
  have hQeval : ∀ b : Ω, ((P.map (algebraMap E Ω)).comp (X + C y)).eval (b - y) = aeval b P := by
    intro b; rw [eval_comp, eval_map_algebraMap]; simp
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (P.map (algebraMap E Ω)).comp (X + C y) := ⟨_, rfl⟩
  rw [← hQdef] at hQ hcomp hQeval
  have hQne : Q ≠ 0 := hQ.ne_zero
  have hQprod : (Q.roots.map fun a => X - C a).prod = Q := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q))
    rwa [hQ.leadingCoeff, C_1, one_mul] at this
  have hdQ : IsDominantIndex Q (Real.exp (-ρ)) (Q.roots.filter (fun a => ‖a‖ < Real.exp (-ρ))).card := by
    have := isDominantIndex_prod_X_sub_C hr Q.roots; rwa [hQprod] at this
  obtain ⟨s, hs⟩ : ∃ s, s = (Q.roots.filter (fun a => ‖a‖ < Real.exp (-ρ))).card := ⟨_, rfl⟩
  rw [← hs] at hdQ
  have hs1 : 0 < s := by
    rw [hs]
    refine Multiset.card_pos_iff_exists_mem.mpr ⟨a₀ - y, Multiset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [mem_roots hQne, IsRoot, hQeval, hP, minpoly.aeval]
    · rw [norm_sub_rev]; exact (coe_lt_nu_iff' _ _).mp hya₀
  have hd := isDominantIndex_iterate_derivative hr (k := s - 1) (by omega) hN hdQ
  rw [show s - (s - 1) = 1 by omega] at hd
  obtain ⟨G, hGdef⟩ : ∃ G, G = derivative^[s - 1] P := ⟨_, rfl⟩
  have hGm : derivative^[s - 1] (P.map (algebraMap E Ω)) = G.map (algebraMap E Ω) := by
    rw [hGdef]; exact iterate_derivative_map _ _ _
  obtain ⟨R, hRdef⟩ : ∃ R, R = derivative^[s - 1] Q := ⟨_, rfl⟩
  rw [← hRdef] at hd
  have hRcomp : R = (G.map (algebraMap E Ω)).comp (X + C y) := by rw [hRdef, hcomp, hGm]
  have hRne : R ≠ 0 := fun h => hd.1 (by rw [h, coeff_zero])
  have hRprod : C R.leadingCoeff * (R.roots.map fun a => X - C a).prod = R :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hd2 : IsDominantIndex (R.roots.map fun a => X - C a).prod (Real.exp (-ρ)) 1 := by
    rw [← hRprod] at hd; exact isDominantIndex_of_C_mul (leadingCoeff_ne_zero.mpr hRne) hd
  have hone : (R.roots.filter (fun a => ‖a‖ < Real.exp (-ρ))).card = 1 :=
    isDominantIndex_unique (isDominantIndex_prod_X_sub_C hr R.roots) hd2
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hone
  have hwmem : w ∈ R.roots.filter (fun a => ‖a‖ < Real.exp (-ρ)) := by
    rw [hw]; exact Multiset.mem_singleton_self w
  obtain ⟨hwR, hwr⟩ := Multiset.mem_filter.mp hwmem
  have huniq : ∀ w', R.IsRoot w' → ‖w'‖ < Real.exp (-ρ) → w' = w := by
    intro w' h1 h2
    have : w' ∈ R.roots.filter (fun a => ‖a‖ < Real.exp (-ρ)) :=
      Multiset.mem_filter.mpr ⟨(mem_roots hRne).mpr h1, h2⟩
    rw [hw] at this; exact Multiset.mem_singleton.mp this
  have hGeval : ∀ b : Ω, aeval b G = R.eval (b - y) := by
    intro b; rw [hRcomp, eval_comp, eval_map_algebraMap]; simp
  have hG0 : G ≠ 0 := by
    intro h; apply hRne; rw [hRcomp, h, Polynomial.map_zero, zero_comp]
  have hbroot : aeval (w + y) G = 0 := by
    rw [hGeval, add_sub_cancel_right]; exact (mem_roots hRne).mp hwR
  refine ⟨w + y, ?_, ?_, ?_⟩
  · exact (mem_algebraicClosure_iff.mpr ⟨G, hG0, hbroot⟩ : w + y ∈ algebraicClosure E Ω)
  · rw [coe_lt_nu_iff', norm_sub_rev, add_sub_cancel_right]; exact hwr
  · intro a' ha' hne
    by_contra hlt
    rw [not_le, coe_lt_nu_iff'] at hlt
    have hGa' : aeval a' G = 0 := by
      obtain ⟨q, hq⟩ := minpoly.dvd E (w + y) hbroot
      rw [hq, _root_.map_mul, ha', zero_mul]
    have h1 : R.IsRoot (a' - y) := by rw [IsRoot, ← hGeval]; exact hGa'
    have h2 : ‖a' - y‖ < Real.exp (-ρ) := by
      have := IsUltrametricDist.norm_add_le_max (a' - (w + y)) (w + y - y)
      rw [show a' - (w + y) + (w + y - y) = a' - y by ring] at this
      refine lt_of_le_of_lt this (max_lt ?_ ?_)
      · rw [norm_sub_rev]; exact hlt
      · rw [add_sub_cancel_right]; exact hwr
    have := huniq _ h1 h2
    apply hne; rw [← this]; ring

end Foliation.AllRanks.Local.GoodLocus
