import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValue

variable {K : Type*} [Field K] {l : ℕ} (w : AddValuation K (WithTop ℤ)) (u : Fin l → ℤ)

def monomialWeight (m : Fin l →₀ ℕ) : ℤ := ∑ j, u j * (m j : ℤ)

theorem monomialWeight_add (a b : Fin l →₀ ℕ) : monomialWeight u (a + b) = monomialWeight u a + monomialWeight u b := by
  simp only [monomialWeight, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

noncomputable def gaussValue (p : MvPolynomial (Fin l) K) : WithTop ℤ :=
  p.support.inf (fun m => w (p.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ))

theorem gaussValue_le_coeff (p : MvPolynomial (Fin l) K) (m : Fin l →₀ ℕ) :
    gaussValue w u p ≤ w (p.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ) := by
  by_cases hm : m ∈ p.support
  · exact Finset.inf_le (f := fun m => w (p.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ)) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, AddValuation.map_zero, top_add]; exact le_top

theorem le_gaussValue_iff (p : MvPolynomial (Fin l) K) (t : WithTop ℤ) :
    t ≤ gaussValue w u p ↔ ∀ m, t ≤ w (p.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ) :=
  ⟨fun h m => h.trans (gaussValue_le_coeff w u p m), fun h => Finset.le_inf (fun m _ => h m)⟩

theorem gaussValue_zero : gaussValue w u (0 : MvPolynomial (Fin l) K) = ⊤ := by simp [gaussValue]

theorem gaussValue_eq_top_iff (p : MvPolynomial (Fin l) K) : gaussValue w u p = ⊤ ↔ p = 0 := by
  constructor
  · intro h
    ext m
    have := gaussValue_le_coeff w u p m
    rw [h, top_le_iff, WithTop.add_eq_top] at this
    simpa [AddValuation.top_iff] using this
  · rintro rfl; exact gaussValue_zero w u

theorem gaussValue_one : gaussValue w u (1 : MvPolynomial (Fin l) K) = 0 := by
  apply le_antisymm
  · have := gaussValue_le_coeff w u 1 0
    simpa [monomialWeight] using this
  · rw [le_gaussValue_iff]
    intro m
    rw [MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simp [monomialWeight]
    · simp

theorem min_gaussValue_le_add (p q : MvPolynomial (Fin l) K) : min (gaussValue w u p) (gaussValue w u q) ≤ gaussValue w u (p + q) := by
  rw [le_gaussValue_iff]
  intro m
  rw [MvPolynomial.coeff_add_apply]
  calc min (gaussValue w u p) (gaussValue w u q)
      ≤ min (w (p.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ)) (w (q.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ)) :=
        min_le_min (gaussValue_le_coeff w u p m) (gaussValue_le_coeff w u q m)
    _ = min (w (p.coeff m)) (w (q.coeff m)) + ((monomialWeight u m : ℤ) : WithTop ℤ) := min_add_add_right _ _ _
    _ ≤ w (p.coeff m + q.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ) := by
        gcongr; exact AddValuation.map_add _ _ _

theorem coe_sub_le_iff (y : WithTop ℤ) (c d : ℤ) : ((c - d : ℤ) : WithTop ℤ) ≤ y ↔ (c : WithTop ℤ) ≤ y + (d : WithTop ℤ) := by
  induction y with
  | top => simp
  | coe y => norm_cast; omega

theorem exists_gaussValue_eq_coe {p : MvPolynomial (Fin l) K} (hp : p ≠ 0) : ∃ a : ℤ, gaussValue w u p = (a : WithTop ℤ) := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((gaussValue_eq_top_iff w u p).not.mpr hp)
  exact ⟨a, ha.symm⟩

theorem monomialWeight_eq_add_of_mem_antidiagonal {m : Fin l →₀ ℕ} {x : (Fin l →₀ ℕ) × (Fin l →₀ ℕ)} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal m) :
    monomialWeight u m = monomialWeight u x.1 + monomialWeight u x.2 := by rw [← monomialWeight_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

theorem gaussValue_add_le_mul (p q : MvPolynomial (Fin l) K) : gaussValue w u p + gaussValue w u q ≤ gaussValue w u (p * q) := by
  by_cases hp : p = 0
  · simp [hp, gaussValue_zero]
  by_cases hq : q = 0
  · simp [hq, gaussValue_zero]
  obtain ⟨a, ha⟩ := exists_gaussValue_eq_coe w u hp
  obtain ⟨b, hb⟩ := exists_gaussValue_eq_coe w u hq
  rw [le_gaussValue_iff]
  intro m
  rw [MvPolynomial.coeff_mul, ha, hb, ← WithTop.coe_add, ← coe_sub_le_iff]
  apply AddValuation.map_le_sum
  intro x hx
  have h1 := gaussValue_le_coeff w u p x.1
  have h2 := gaussValue_le_coeff w u q x.2
  rw [ha] at h1
  rw [hb] at h2
  rw [coe_sub_le_iff, AddValuation.map_mul, monomialWeight_eq_add_of_mem_antidiagonal u hx, WithTop.coe_add, WithTop.coe_add]
  calc (a : WithTop ℤ) + b ≤ (w (p.coeff x.1) + (monomialWeight u x.1 : WithTop ℤ)) + (w (q.coeff x.2) + (monomialWeight u x.2 : WithTop ℤ)) :=
        add_le_add h1 h2
    _ = _ := by abel

theorem coe_add_lt_add_of_le_of_le (a b : ℤ) (y z : WithTop ℤ) (h1 : (a : WithTop ℤ) ≤ y) (h2 : (b : WithTop ℤ) ≤ z)
    (h : (a : WithTop ℤ) < y ∨ (b : WithTop ℤ) < z) : (a : WithTop ℤ) + b < y + z := by
  induction y with
  | top => induction z with
    | top => simp
    | coe z => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
  | coe y => induction z with
    | top => rw [WithTop.add_top]; exact WithTop.coe_lt_top _
    | coe z =>
      norm_cast at h1 h2 h ⊢
      omega

theorem lt_of_add_coe_lt_add_coe (x y : WithTop ℤ) (d : ℤ) (h : x + (d : WithTop ℤ) < y + d) : x < y := by
  induction x with
  | top => simp at h
  | coe x => induction y with
    | top => exact WithTop.coe_lt_top _
    | coe y => norm_cast at h ⊢; omega

theorem gaussValue_mul_le_add (p q : MvPolynomial (Fin l) K) : gaussValue w u (p * q) ≤ gaussValue w u p + gaussValue w u q := by
  classical
  by_cases hp : p = 0
  · simp [hp, gaussValue_zero]
  by_cases hq : q = 0
  · simp [hq, gaussValue_zero]
  obtain ⟨a, ha⟩ := exists_gaussValue_eq_coe w u hp
  obtain ⟨b, hb⟩ := exists_gaussValue_eq_coe w u hq
  let O : MonomialOrder (Fin l) := MonomialOrder.lex
  let φ : MvPolynomial (Fin l) K → (Fin l →₀ ℕ) → WithTop ℤ := fun r m => w (r.coeff m) + ((monomialWeight u m : ℤ) : WithTop ℤ)
  have hne : ∀ r : MvPolynomial (Fin l) K, r ≠ 0 → ∀ c : ℤ, gaussValue w u r = c →
      ∃ m0 ∈ r.support, φ r m0 = c ∧ ∀ m ∈ r.support, φ r m = c → O.toSyn m ≤ O.toSyn m0 := by
    intro r hr c hc
    have hS : (r.support.filter (fun m => φ r m = c)).Nonempty := by
      have hsn : r.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hr)
      obtain ⟨m, hm, hme⟩ := Finset.exists_mem_eq_inf r.support hsn (fun m => φ r m)
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, by rw [← hc]; exact hme.symm⟩⟩
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image _ (fun m => O.toSyn m) hS
    rw [Finset.mem_filter] at hm0
    exact ⟨m0, hm0.1, hm0.2, fun m hm hme => hmax m (Finset.mem_filter.mpr ⟨hm, hme⟩)⟩
  obtain ⟨m0, hm0s, hm0, hm0max⟩ := hne p hp a ha
  obtain ⟨n0, hn0s, hn0, hn0max⟩ := hne q hq b hb
  have hsupp : ∀ (r : MvPolynomial (Fin l) K) (m : Fin l →₀ ℕ) (c : ℤ), φ r m = c → m ∈ r.support := by
    intro r m c h
    rw [MvPolynomial.mem_support_iff]
    intro h0
    simp only [φ, h0, AddValuation.map_zero, WithTop.top_add] at h
    exact WithTop.top_ne_coe h
  set M := m0 + n0 with hM
  have key : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal M).erase (m0, n0), (a : WithTop ℤ) + b < φ p x.1 + φ q x.2 := by
    intro x hx
    obtain ⟨hxne, hx⟩ := Finset.mem_erase.mp hx
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 : (a : WithTop ℤ) ≤ φ p x.1 := ha ▸ gaussValue_le_coeff w u p x.1
    have h2 : (b : WithTop ℤ) ≤ φ q x.2 := hb ▸ gaussValue_le_coeff w u q x.2
    apply coe_add_lt_add_of_le_of_le a b _ _ h1 h2
    by_contra hcon
    push Not at hcon
    have e1 : φ p x.1 = a := le_antisymm hcon.1 h1
    have e2 : φ q x.2 = b := le_antisymm hcon.2 h2
    have l1 := hm0max x.1 (hsupp p x.1 a e1) e1
    have l2 := hn0max x.2 (hsupp q x.2 b e2) e2
    have hsum : O.toSyn x.1 + O.toSyn x.2 = O.toSyn m0 + O.toSyn n0 := by
      rw [← map_add, ← map_add, hx']
    have q1 : O.toSyn x.1 = O.toSyn m0 := by
      by_contra hc
      have := add_lt_add_of_lt_of_le (lt_of_le_of_ne l1 hc) l2
      rw [hsum] at this
      exact lt_irrefl _ this
    have q2 : O.toSyn x.2 = O.toSyn n0 := by
      rw [q1] at hsum
      exact add_left_cancel hsum
    exact hxne (Prod.ext (O.toSyn.injective q1) (O.toSyn.injective q2))
  have hLeadWeightEq : w (p.coeff m0 * q.coeff n0) + ((monomialWeight u M : ℤ) : WithTop ℤ) = a + b := by
    rw [AddValuation.map_mul, hM, monomialWeight_add, WithTop.coe_add, ← hm0, ← hn0]
    simp only [φ]
    abel
  have hterm : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal M).erase (m0, n0),
      w (p.coeff m0 * q.coeff n0) < w (p.coeff x.1 * q.coeff x.2) := by
    intro x hx
    have h := key x hx
    have hx' := Finset.mem_of_mem_erase hx
    rw [← hLeadWeightEq] at h
    apply lt_of_add_coe_lt_add_coe _ _ (monomialWeight u M)
    calc _ < φ p x.1 + φ q x.2 := h
      _ = w (p.coeff x.1 * q.coeff x.2) + ((monomialWeight u M : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_mul, monomialWeight_eq_add_of_mem_antidiagonal u hx', WithTop.coe_add]; simp only [φ]; abel
  have hmne : w (p.coeff m0 * q.coeff n0) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm0s) (MvPolynomial.mem_support_iff.mp hn0s)
  have hmem : (m0, n0) ∈ Finset.HasAntidiagonal.antidiagonal M :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr hM.symm
  have hcoeff : w ((p * q).coeff M) = w (p.coeff m0 * q.coeff n0) := by
    rw [MvPolynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    exact w.map_add_eq_of_lt_left (w.map_lt_sum hmne hterm)
  calc gaussValue w u (p * q) ≤ w ((p * q).coeff M) + ((monomialWeight u M : ℤ) : WithTop ℤ) := gaussValue_le_coeff w u _ M
    _ = a + b := by rw [hcoeff, hLeadWeightEq]
    _ = gaussValue w u p + gaussValue w u q := by rw [ha, hb]

noncomputable def gaussValuation : AddValuation (MvPolynomial (Fin l) K) (WithTop ℤ) :=
  AddValuation.of (gaussValue w u) (gaussValue_zero w u) (gaussValue_one w u) (min_gaussValue_le_add w u)
    (fun p q => le_antisymm (gaussValue_mul_le_add w u p q) (gaussValue_add_le_mul w u p q))

theorem gaussValuation_apply (p : MvPolynomial (Fin l) K) : gaussValuation w u p = gaussValue w u p := rfl

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValue
