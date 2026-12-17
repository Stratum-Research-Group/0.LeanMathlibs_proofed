import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.UnitBallPoints
noncomputable section
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {n : ℕ}

variable (w) in
def MvCoeffsSmall (p : MvPolynomial (Fin n) Ω) : Prop := ∀ β, w (p.coeff β) < 1
variable (w) in
def CoeffsSmall (F : (MvPolynomial (Fin n) Ω)[X]) : Prop := ∀ i, MvCoeffsSmall w (F.coeff i)

theorem MvCoeffsSmall.sum {α : Type*} (s : Finset α) {f : α → MvPolynomial (Fin n) Ω} (h : ∀ a ∈ s, MvCoeffsSmall w (f a)) :
    MvCoeffsSmall w (∑ a ∈ s, f a) := fun β => by
  rw [MvPolynomial.coeff_sum]; exact w.map_sum_lt one_ne_zero fun a ha => h a ha β
theorem MvCoeffsSmall.monomial (β : Fin n →₀ ℕ) {c : Ω} (hc : w c < 1) : MvCoeffsSmall w (MvPolynomial.monomial β c) := fun β' => by
  classical
  rw [MvPolynomial.coeff_monomial]; split_ifs
  · exact hc
  · simp
theorem CoeffsSmall.sum {α : Type*} (s : Finset α) {f : α → (MvPolynomial (Fin n) Ω)[X]} (h : ∀ a ∈ s, CoeffsSmall w (f a)) :
    CoeffsSmall w (∑ a ∈ s, f a) := fun i => by
  rw [Polynomial.finsetSum_coeff]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition.MvCoeffsSmall.sum s fun a ha => h a ha i
theorem CoeffsSmall.monomial (i : ℕ) {p : MvPolynomial (Fin n) Ω} (hp : MvCoeffsSmall w p) : CoeffsSmall w (Polynomial.monomial i p) := fun i' => by
  rw [Polynomial.coeff_monomial_apply]; split_ifs
  · exact hp
  · exact fun β => by simp
theorem CoeffsSmall.maxCoeffNorm_lt_one {F : (MvPolynomial (Fin n) Ω)[X]} (h : CoeffsSmall w F) : maxCoeffNorm w F < 1 := by
  by_cases hF : F = 0
  · rw [hF]; simp [maxCoeffNorm]
  · obtain ⟨i, β, -, e⟩ := exists_coeff_ne_zero_valuation_eq_maxCoeffNorm (w := w) hF
    rw [← e]; exact h i β

def mapSubring (O' : Subring Ω) : (MvPolynomial (Fin n) O')[X] →+* (MvPolynomial (Fin n) Ω)[X] :=
  Polynomial.mapRingHom (MvPolynomial.map O'.subtype)

theorem coeff_coeff_mapSubring (O' : Subring Ω) (F : (MvPolynomial (Fin n) O')[X]) (i : ℕ) (β : Fin n →₀ ℕ) :
    ((mapSubring O' F).coeff i).coeff β = (((F.coeff i).coeff β : O') : Ω) := coeff_coeff_map_subtype O' F i β

theorem coeffsBounded_mapSubring {O' : Subring Ω} (h1 : ∀ a ∈ O', w a ≤ 1) (F : (MvPolynomial (Fin n) O')[X]) : CoeffsBounded w (mapSubring O' F) 1 := fun i β => by
  rw [coeff_coeff_mapSubring]; exact h1 _ (Subtype.mem _)

theorem evalSubring_eq_evalField_mapSubring (O' : Subring Ω) (y : Fin n → Ω) (θ : Ω) (F : (MvPolynomial (Fin n) O')[X]) :
    evalSubring O' y θ F = evalField y θ (mapSubring O' F) := by
  have e : (MvPolynomial.eval y).comp (MvPolynomial.map O'.subtype) = MvPolynomial.eval₂Hom O'.subtype y :=
    RingHom.ext fun p => by simp [MvPolynomial.eval_map]
  simp only [evalSubring, evalField, mapSubring, Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom, Polynomial.eval₂_map, e]

theorem exists_coeffsSmall_sub_mapSubring (O' : Subring Ω) (H : (MvPolynomial (Fin n) Ω)[X])
    (hH : ∀ i β, ∃ a' ∈ O', w ((H.coeff i).coeff β - a') < 1) :
    ∃ H' : (MvPolynomial (Fin n) O')[X], CoeffsSmall w (H - mapSubring O' H') := by
  choose a' ha' hlt using hH
  refine ⟨∑ i ∈ H.support, Polynomial.monomial i
    (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β (⟨a' i β, ha' i β⟩ : O')), ?_⟩
  have e : H = ∑ i ∈ H.support, Polynomial.monomial i
      (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β ((H.coeff i).coeff β)) := by
    conv_lhs => rw [H.as_sum_support]
    exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.support_sum_monomial_coeff]
  have hmap : mapSubring O' (∑ i ∈ H.support, Polynomial.monomial i
      (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β (⟨a' i β, ha' i β⟩ : O'))) =
      ∑ i ∈ H.support, Polynomial.monomial i (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β (a' i β)) := by
    simp only [mapSubring, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial, MvPolynomial.map_monomial,
      Subring.subtype_apply]
  have key : H - mapSubring O' (∑ i ∈ H.support, Polynomial.monomial i
      (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β (⟨a' i β, ha' i β⟩ : O'))) =
      ∑ i ∈ H.support, Polynomial.monomial i
        (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β ((H.coeff i).coeff β - a' i β)) := by
    rw [hmap]
    calc H - _ = (∑ i ∈ H.support, Polynomial.monomial i
          (∑ β ∈ (H.coeff i).support, MvPolynomial.monomial β ((H.coeff i).coeff β))) - _ := by rw [← e]
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_sub, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
        rw [← map_sub]
  rw [key]
  exact CoeffsSmall.sum _ fun i _ => CoeffsSmall.monomial i (MvCoeffsSmall.sum _ fun β _ => MvCoeffsSmall.monomial β (hlt i β))

variable (w) in
def SameResidue (a b : Ω) : Prop := w a ≤ 1 ∧ w b ≤ 1 ∧ w (a - b) < 1

theorem SameResidue.add {a b a' b' : Ω} (h : SameResidue w a b) (h' : SameResidue w a' b') : SameResidue w (a + a') (b + b') :=
  ⟨(w.map_add _ _).trans (max_le h.1 h'.1), (w.map_add _ _).trans (max_le h.2.1 h'.2.1), by
    rw [show a + a' - (b + b') = (a - b) + (a' - b') by ring]
    exact (w.map_add _ _).trans_lt (max_lt h.2.2 h'.2.2)⟩
theorem SameResidue.mul {a b a' b' : Ω} (h : SameResidue w a b) (h' : SameResidue w a' b') : SameResidue w (a * a') (b * b') :=
  ⟨by rw [map_mul]; exact mul_le_one' h.1 h'.1, by rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1, by
    rw [show a * a' - b * b' = a * (a' - b') + (a - b) * b' by ring]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left' h.1).trans_lt h'.2.2
    · rw [map_mul]; exact (mul_le_of_le_one_right' h'.2.1).trans_lt h.2.2⟩
theorem SameResidue.pow {a b : Ω} (h : SameResidue w a b) : ∀ l : ℕ, SameResidue w (a ^ l) (b ^ l)
  | 0 => ⟨by simp, by simp, by simp⟩
  | l + 1 => by rw [pow_succ, pow_succ]; exact (SameResidue.pow h l).mul h

theorem sameResidue_evalSubring {O' : Subring Ω} (h1 : ∀ a ∈ O', w a ≤ 1) {y y' : Fin n → Ω} {θ θ' : Ω} (hy : ∀ j, SameResidue w (y j) (y' j))
    (hθ : SameResidue w θ θ') (F : (MvPolynomial (Fin n) O')[X]) : SameResidue w (evalSubring O' y θ F) (evalSubring O' y' θ' F) := by
  have h0 : ∀ p : MvPolynomial (Fin n) O',
      SameResidue w (MvPolynomial.eval₂Hom O'.subtype y p) (MvPolynomial.eval₂Hom O'.subtype y' p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, Subring.subtype_apply]
      exact ⟨h1 a a.2, h1 a a.2, by simp⟩
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul, map_mul]
      refine hp.mul ?_
      simpa only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] using hy j
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial i a =>
    simp only [evalSubring, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    exact (h0 a).mul (hθ.pow i)

theorem exists_root_valuation_sub_lt_one [IsAlgClosed Ω] (g : Polynomial Ω) (hg : g.Monic) (θ : Ω) (h : w (g.eval θ) < 1) :
    ∃ r, g.eval r = 0 ∧ w (r - θ) < 1 := by
  have key : ∀ s : Multiset Ω, w ((s.map fun a => θ - a).prod) < 1 → ∃ a ∈ s, w (θ - a) < 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro h; simp at h
    | cons a s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
      rcases lt_or_ge (w (θ - a)) 1 with h1 | h1
      · exact ⟨a, Multiset.mem_cons_self a s, h1⟩
      · have h2 : w ((s.map fun a => θ - a).prod) < 1 := by
          by_contra h2
          exact absurd h (not_lt.2 (one_le_mul_of_one_le_of_one_le h1 (not_lt.1 h2)))
        obtain ⟨b, hb, hb1⟩ := ih h2
        exact ⟨b, Multiset.mem_cons_of_mem hb, hb1⟩
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots_of_monic hg] at h
  obtain ⟨a, ha, ha1⟩ := key _ h
  exact ⟨a, (Polynomial.mem_roots hg.ne_zero).1 ha, by rw [← Valuation.map_neg, neg_sub]; exact ha1⟩

theorem exists_valuation_lt_one_and_lt_valuation_pow [IsAlgClosed Ω] {z : Ω} (hz0 : 0 < w z) (hz1 : w z < 1) {M₀ : ℝ≥0} (hM : M₀ < 1) {d : ℕ}
    (hd : 0 < d) : ∃ τ : Ω, w τ < 1 ∧ M₀ < w τ ^ d := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz0 hM
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq z (n := (n + 1) * d) (by positivity)
  have e : (w τ ^ d) ^ (n + 1) = w z := by rw [← pow_mul, mul_comm, ← map_pow, hτ]
  refine ⟨τ, ?_, ?_⟩
  · by_contra hge
    push Not at hge
    have : 1 ≤ (w τ ^ d) ^ (n + 1) := one_le_pow₀ (one_le_pow₀ hge)
    rw [e] at this; exact absurd hz1 (not_lt.2 this)
  · refine lt_of_pow_lt_pow_left₀ (n + 1) zero_le ?_
    rw [e]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hM.le (Nat.le_succ n)) hn

theorem exists_valuation_coeff_le_valuation_eval [IsAlgClosed Ω] (q : MvPolynomial (Fin n) Ω) (β₀ : Fin n →₀ ℕ) :
    ∃ v : Fin n → Ω, (∀ j, w (v j) ≤ 1) ∧ w (q.coeff β₀) ≤ w (MvPolynomial.eval v q) := by
  by_cases hq : q.coeff β₀ = 0
  · exact ⟨0, fun j => by simp, by rw [hq]; simp⟩
  have hβ₀ : β₀ ∈ q.support := MvPolynomial.mem_support_iff.2 hq
  obtain ⟨β₁, hβ₁, hmax⟩ := q.support.exists_max_image (fun β => w (q.coeff β)) ⟨β₀, hβ₀⟩
  set c := q.coeff β₁
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hβ₁
  have hwc : w c ≠ 0 := (w.ne_zero_iff).2 hc0
  have hall : ∀ β, w (q.coeff β) ≤ w c := fun β => by
    by_cases h : β ∈ q.support
    · exact hmax β h
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp
  obtain ⟨v, hv, hv1⟩ := Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.UnitBallPoints.exists_integral_point_valuation_eval_eq_one (w := w) (MvPolynomial.C c⁻¹ * q)
    (fun β => by
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀ w c]
      exact (mul_le_mul' le_rfl (hall β)).trans (inv_mul_cancel₀ hwc).le) β₁
    (by rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀ w c]; exact inv_mul_cancel₀ hwc)
  refine ⟨v, hv, ?_⟩
  rw [map_mul, MvPolynomial.eval_C, map_mul, map_inv₀ w c] at hv1
  have : w (MvPolynomial.eval v q) = w c := by
    have := congrArg (fun t => w c * t) hv1
    simpa [mul_inv_cancel_left₀ hwc] using this
  rw [this]; exact hall β₀

theorem exists_valuation_lt_one_lt_valuation_eval [IsAlgClosed Ω] {z : Ω} (hz0 : 0 < w z) (hz1 : w z < 1) (p : MvPolynomial (Fin n) Ω) (β₀ : Fin n →₀ ℕ)
    (hβ : w (p.coeff β₀) = 1) {ε : ℝ≥0} (hε : ε < 1) : ∃ y' : Fin n → Ω, (∀ j, w (y' j) < 1) ∧ ε < w (MvPolynomial.eval y' p) := by
  classical
  obtain ⟨τ, hτ1, hτ⟩ := exists_valuation_lt_one_and_lt_valuation_pow hz0 hz1 hε (d := (∑ j, β₀ j) + 1) (Nat.succ_pos _)
  set q : MvPolynomial (Fin n) Ω := ∑ β ∈ p.support, MvPolynomial.monomial β (p.coeff β * τ ^ (∑ j, β j))
  have hqc : q.coeff β₀ = p.coeff β₀ * τ ^ (∑ j, β₀ j) := by
    have hβ₀ : β₀ ∈ p.support := MvPolynomial.mem_support_iff.2 (by rintro h0; rw [h0] at hβ; simp at hβ)
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' p.support β₀, if_pos hβ₀]
  have hqe : ∀ v : Fin n → Ω, MvPolynomial.eval v q = MvPolynomial.eval (fun j => τ * v j) p := by
    intro v
    rw [MvPolynomial.eval_eq' (fun j => τ * v j) p]
    simp only [q, map_sum, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  obtain ⟨v, hv, hge⟩ := exists_valuation_coeff_le_valuation_eval (w := w) q β₀
  refine ⟨fun j => τ * v j, fun j => by rw [map_mul]; exact (mul_le_of_le_one_right' (hv j)).trans_lt hτ1, ?_⟩
  rw [← hqe v]
  refine lt_of_lt_of_le (hτ.trans_le ?_) hge
  rw [hqc, map_mul, hβ, one_mul, map_pow]
  exact pow_le_pow_of_le_one zero_le hτ1.le (Nat.le_succ _)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
