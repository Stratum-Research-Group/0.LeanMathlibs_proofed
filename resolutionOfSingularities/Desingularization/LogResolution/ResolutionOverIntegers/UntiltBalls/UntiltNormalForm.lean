import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm

open WittVector

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_iff_isUnit_coeff_zero (x : WittVector p O) : IsUnit x ↔ IsUnit (x.coeff 0) := by
  constructor
  · intro h
    simpa [constantCoeff_apply] using (constantCoeff : WittVector p O →+* O).isUnit_map h
  · rintro ⟨u, hu⟩
    exact (mkUnit hu.symm).isUnit

theorem exists_eq_teichmuller_add_p_mul (x : WittVector p O) :
    ∃ y : WittVector p O, x = teichmuller p (x.coeff 0) + (p : WittVector p O) * y := by
  have hm : x - teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_apply, constantCoeff_apply,
      teichmuller_coeff_zero, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hm
  exact ⟨y, by linear_combination -hy⟩

theorem isUnit_one_sub_mul_of_v_lt_one (V : PerfectCompleteValuation p O) (c t : O) (hc : V.v c < 1) : IsUnit (1 - c * t) := by
  have h1 : V.v (c * t) < V.v 1 := by
    rw [map_mul, map_one]
    calc V.v c * V.v t ≤ V.v c * 1 := mul_le_mul_of_nonneg_left (V.le_one t) (by positivity)
      _ = V.v c := mul_one _
      _ < 1 := hc
  have h2 : V.v (1 - c * t) = V.v 1 := Valuation.map_sub_eq_of_lt_left _ h1
  exact isUnit_of_dvd_one (V.dvd_of_le 1 (1 - c * t) (le_of_eq h2.symm))

def HasNormalForm (ξ x : WittVector p O) : Prop :=
  ∃ (c : O) (u : WittVector p O), IsUnit u ∧
    x - teichmuller p c * u ∈ Ideal.span {ξ}

theorem hasNormalForm_or_exists_sub_teichmuller_mul_mem (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (a : O) (w : WittVector p O)
    (hw : IsUnit w) (hξ : ξ = teichmuller p a + (p : WittVector p O) * w) (x : WittVector p O) :
    HasNormalForm ξ x ∨ ∃ x', x - teichmuller p a * x' ∈ Ideal.span {ξ} := by
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  obtain ⟨y, hy⟩ := exists_eq_teichmuller_add_p_mul x
  have key : x - (teichmuller p (x.coeff 0) - teichmuller p a * (w' * y)) = (w' * y) * ξ := by
    rw [hξ]; linear_combination hy - (p : WittVector p O) * y * hw'
  have hmem : x - (teichmuller p (x.coeff 0) - teichmuller p a * (w' * y)) ∈ Ideal.span {ξ} :=
    Ideal.mem_span_singleton'.2 ⟨w' * y, key.symm⟩
  by_cases h : V.v a < V.v (x.coeff 0)
  · left
    obtain ⟨c, hc⟩ := V.dvd_of_le a (x.coeff 0) h.le
    have hcv : V.v c < 1 := by
      by_contra hh
      replace hh := not_lt.1 hh
      have : V.v (x.coeff 0) ≤ V.v a := by
        rw [hc, map_mul]
        calc V.v (x.coeff 0) = V.v (x.coeff 0) * 1 := (mul_one _).symm
          _ ≤ V.v (x.coeff 0) * V.v c := mul_le_mul_of_nonneg_left hh (by positivity)
      exact absurd h (not_lt.2 this)
    refine ⟨x.coeff 0, 1 - teichmuller p c * (w' * y), ?_, ?_⟩
    · rw [isUnit_iff_isUnit_coeff_zero]
      have : (1 - teichmuller p c * (w' * y)).coeff 0 = 1 - c * (w' * y).coeff 0 := by
        rw [← constantCoeff_apply, map_sub, map_one, map_mul, constantCoeff_apply,
          constantCoeff_apply, teichmuller_coeff_zero]
      rw [this]
      exact isUnit_one_sub_mul_of_v_lt_one V c _ hcv
    · have e : teichmuller p (x.coeff 0) * (1 - teichmuller p c * (w' * y)) =
          teichmuller p (x.coeff 0) - teichmuller p a * (w' * y) := by
        rw [hc, map_mul]; ring
      rw [e]; exact hmem
  · right
    replace h := not_lt.1 h
    obtain ⟨e, he⟩ := V.dvd_of_le (x.coeff 0) a h
    refine ⟨teichmuller p e - w' * y, ?_⟩
    have e2 : teichmuller p a * (teichmuller p e - w' * y) =
        teichmuller p (x.coeff 0) - teichmuller p a * (w' * y) := by
      rw [he, map_mul]; ring
    rw [e2]; exact hmem

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm

open WittVector

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem hasNormalForm_of_mem_span {ξ x : WittVector p O} (hx : x ∈ Ideal.span {ξ}) : HasNormalForm ξ x :=
  ⟨0, 1, isUnit_one, by rw [teichmuller_zero, zero_mul, sub_zero]; exact hx⟩

theorem exists_not_hasNormalForm_eq_teichmuller_mul_add (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (a : O) (w : WittVector p O)
    (hw : IsUnit w) (hξ : ξ = teichmuller p a + (p : WittVector p O) * w) (y : WittVector p O)
    (hy : ¬ HasNormalForm ξ y) : ∃ y' t : WittVector p O, ¬ HasNormalForm ξ y' ∧ y = teichmuller p a * y' + ξ * t := by
  rcases hasNormalForm_or_exists_sub_teichmuller_mul_mem V ξ a w hw hξ y with h | ⟨y', hy'⟩
  · exact absurd h hy
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hy'
  refine ⟨y', t, ?_, by linear_combination -ht⟩
  rintro ⟨c, u, hu, hcu⟩
  apply hy
  refine ⟨a * c, u, hu, ?_⟩
  have e : y - teichmuller p (a * c) * u =
      (y - teichmuller p a * y') + teichmuller p a * (y' - teichmuller p c * u) := by
    rw [map_mul]; ring
  rw [e]
  exact Ideal.add_mem _ hy' (Ideal.mul_mem_left _ _ hcu)

theorem mem_span_pow_smul_top_iff_pow_dvd (t y : WittVector p O) (n : ℕ) :
    y ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule (WittVector p O) (WittVector p O)) ↔ t ^ n ∣ y := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open WittVector Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNormalForm_of_wittIsAdicComplete (V : PerfectCompleteValuation p O) (hW : WittIsAdicComplete V) : UntiltNormalForm V := by
  rintro ξ ⟨a, w, ha, hw, hξ⟩ x
  by_contra hx
  have hx' : ¬ HasNormalForm ξ x := hx
  by_cases ha0 : a = 0
  · obtain ⟨y', t, -, hyt⟩ := exists_not_hasNormalForm_eq_teichmuller_mul_add V ξ a w hw hξ x hx'
    rw [ha0, teichmuller_zero, zero_mul, zero_add] at hyt
    exact hx' (hasNormalForm_of_mem_span (Ideal.mem_span_singleton'.2 ⟨t, by rw [hyt, mul_comm]⟩))
  choose! F T hF hT using exists_not_hasNormalForm_eq_teichmuller_mul_add V ξ a w hw hξ
  set s : ℕ → WittVector p O := fun n => F^[n] x with hs_def
  have hs : ∀ n, ¬ HasNormalForm ξ (s n) := by
    intro n
    induction n with
    | zero => exact hx'
    | succ n ih =>
      simp only [hs_def, Function.iterate_succ_apply'] at ih ⊢
      exact hF _ ih
  have hs_succ : ∀ n, s (n + 1) = F (s n) := fun n => by
    simp only [hs_def, Function.iterate_succ_apply']
  set z : ℕ → WittVector p O :=
    fun n => ∑ k ∈ Finset.range n, teichmuller p a ^ k * T (s k) with hz_def
  have hxz : ∀ n, x = teichmuller p a ^ n * s n + ξ * z n := by
    intro n
    induction n with
    | zero => simp [hz_def, hs_def]
    | succ n ih =>
      have h1 := hT (s n) (hs n)
      have h2 : z (n + 1) = z n + teichmuller p a ^ n * T (s n) := by
        simp only [hz_def, Finset.sum_range_succ]
      rw [h2, hs_succ]
      rw [ih]
      linear_combination (teichmuller p a ^ n) * h1
  have hzd : ∀ m n, m ≤ n → teichmuller p a ^ m ∣ z n - z m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have h2 : z (n + 1) = z n + teichmuller p a ^ n * T (s n) := by
        simp only [hz_def, Finset.sum_range_succ]
      rw [h2, show z n + teichmuller p a ^ n * T (s n) - z m =
        (z n - z m) + teichmuller p a ^ n * T (s n) by ring]
      exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _)
  have hc := hW a ha0 ha
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec (f := z) (fun {m n} hmn => by
    rw [SModEq.sub_mem, mem_span_pow_smul_top_iff_pow_dvd]
    exact (dvd_sub_comm).1 (hzd m n hmn))
  have h0 : x - ξ * L = 0 := by
    apply hc.toIsHausdorff.haus
    intro n
    rw [SModEq.sub_mem, sub_zero, mem_span_pow_smul_top_iff_pow_dvd]
    have hn := hL n
    rw [SModEq.sub_mem, mem_span_pow_smul_top_iff_pow_dvd] at hn
    rw [show x - ξ * L = teichmuller p a ^ n * s n + ξ * (z n - L) by
      rw [mul_sub, ← add_sub_assoc, ← hxz n]]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hn _)
  exact hx' (hasNormalForm_of_mem_span (Ideal.mem_span_singleton'.2 ⟨L, by rw [mul_comm]; exact (sub_eq_zero.1 h0).symm⟩))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
