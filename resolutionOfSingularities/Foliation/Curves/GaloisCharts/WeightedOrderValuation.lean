import Foliation.Curves.GaloisCharts.WeightedLeadingForm

namespace Foliation.Curves.GaloisCharts

open IsLocalRing MvPolynomial

universe u

noncomputable def enatToWithTopInt (t : ℕ∞) : WithTop ℤ := if t = ⊤ then ⊤ else (((t.toNat : ℕ) : ℤ) : WithTop ℤ)

@[simp] theorem enatToWithTopInt_top : enatToWithTopInt ⊤ = ⊤ := by simp [enatToWithTopInt]
@[simp] theorem enatToWithTopInt_coe (c : ℕ) : enatToWithTopInt (c : ℕ∞) = (((c : ℕ) : ℤ) : WithTop ℤ) := by simp [enatToWithTopInt]

theorem enatToWithTopInt_add (s t : ℕ∞) : enatToWithTopInt (s + t) = enatToWithTopInt s + enatToWithTopInt t := by
  induction s using ENat.recTopCoe with
  | top => simp
  | coe s =>
    induction t using ENat.recTopCoe with
    | top => simp
    | coe t => rw [← Nat.cast_add, enatToWithTopInt_coe, enatToWithTopInt_coe, enatToWithTopInt_coe]; push_cast; rfl

theorem enatToWithTopInt_mono : Monotone enatToWithTopInt := by
  intro s t h
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t =>
    induction s using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe s => rw [enatToWithTopInt_coe, enatToWithTopInt_coe]; exact_mod_cast (by exact_mod_cast h : s ≤ t)

theorem natCast_le_enatToWithTopInt_iff (a : ℕ) (t : ℕ∞) : (((a : ℕ) : ℤ) : WithTop ℤ) ≤ enatToWithTopInt t ↔ (a : ℕ∞) ≤ t := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t => rw [enatToWithTopInt_coe]; norm_cast

section
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {n : ℕ} (x : Fin n → O) (w : Fin n → ℕ)

open Classical in

noncomputable def weightedOrder (f : O) : ℕ∞ :=
  if h : ∃ a, f ∉ weightedIdeal x w a then ((Nat.find h - 1 : ℕ) : ℕ∞) else ⊤

theorem mem_weightedIdeal_iff_le_weightedOrder (f : O) (a : ℕ) : f ∈ weightedIdeal x w a ↔ (a : ℕ∞) ≤ weightedOrder x w f := by
  classical
  unfold weightedOrder
  split_ifs with h
  · have hN0 : 0 < Nat.find h := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      have := Nat.find_spec h; rw [h0, weightedIdeal_zero] at this; exact this Submodule.mem_top
    rw [Nat.cast_le]
    constructor
    · intro hf; by_contra hlt; push Not at hlt
      exact Nat.find_spec h (weightedIdeal_antitone x w (by omega) hf)
    · intro ha
      have : a < Nat.find h := by omega
      exact not_not.1 (Nat.find_min h this)
  · push Not at h; simp [h a]

theorem weightedOrder_zero : weightedOrder x w (0 : O) = ⊤ := by
  classical
  unfold weightedOrder
  rw [dif_neg]; push Not; intro a; exact Submodule.zero_mem _

theorem weightedOrder_ne_top (hspan : Ideal.span (Set.range x) = maximalIdeal O) {f : O} (hf : f ≠ 0) :
    weightedOrder x w f ≠ ⊤ := by
  classical
  unfold weightedOrder
  rw [dif_pos (exists_not_mem_weightedIdeal x w hspan hf)]
  exact ENat.natCast_ne_top _

theorem weightedOrder_one (hspan : Ideal.span (Set.range x) = maximalIdeal O) : weightedOrder x w (1 : O) = 0 := by
  have h1 : ¬ ((1 : ℕ) : ℕ∞) ≤ weightedOrder x w (1 : O) := by
    rw [← mem_weightedIdeal_iff_le_weightedOrder]
    intro h
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 (weightedIdeal_one_le_maximalIdeal x w hspan h))
  push Not at h1
  simpa using h1

theorem min_weightedOrder_le_weightedOrder_add (f g : O) : min (weightedOrder x w f) (weightedOrder x w g) ≤ weightedOrder x w (f + g) := by
  rw [← ENat.forall_natCast_le_iff_le]
  intro a ha
  rw [le_min_iff] at ha
  rw [← mem_weightedIdeal_iff_le_weightedOrder]
  exact Ideal.add_mem _ ((mem_weightedIdeal_iff_le_weightedOrder x w _ _).2 ha.1) ((mem_weightedIdeal_iff_le_weightedOrder x w _ _).2 ha.2)

theorem weightedOrder_mul (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i) (hWQ : WeightedGradedIsPolynomial x w)
    (f g : O) : weightedOrder x w (f * g) = weightedOrder x w f + weightedOrder x w g := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_mul, weightedOrder_zero, top_add]
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero, weightedOrder_zero, add_top]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (weightedOrder_ne_top x w hspan hf0)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (weightedOrder_ne_top x w hspan hg0)
  have hf : f ∈ weightedIdeal x w a := (mem_weightedIdeal_iff_le_weightedOrder x w f a).2 (by rw [← ha])
  have hf' : f ∉ weightedIdeal x w (a + 1) := by rw [mem_weightedIdeal_iff_le_weightedOrder, ← ha]; norm_cast; omega
  have hg : g ∈ weightedIdeal x w b := (mem_weightedIdeal_iff_le_weightedOrder x w g b).2 (by rw [← hb])
  have hg' : g ∉ weightedIdeal x w (b + 1) := by rw [mem_weightedIdeal_iff_le_weightedOrder, ← hb]; norm_cast; omega
  have h1 : f * g ∈ weightedIdeal x w (a + b) := mul_mem_weightedIdeal_add x w hf hg
  have h2 := mul_not_mem_weightedIdeal_of_exact_order x w hspan hw hWQ hf hf' hg hg'
  rw [mem_weightedIdeal_iff_le_weightedOrder] at h1 h2
  rw [← ha, ← hb]
  push Not at h2
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h2)
  rw [← hc] at h1 h2 ⊢
  norm_cast at h1 h2 ⊢
  omega

noncomputable def weightedOrderAddValuation (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i) (hWQ : WeightedGradedIsPolynomial x w) :
    AddValuation O (WithTop ℤ) :=
  AddValuation.of (fun f => enatToWithTopInt (weightedOrder x w f))
    (by simp [weightedOrder_zero])
    (by rw [weightedOrder_one x w hspan]; simp [enatToWithTopInt])
    (fun f g => by
      rw [← enatToWithTopInt_mono.map_min]
      exact enatToWithTopInt_mono (min_weightedOrder_le_weightedOrder_add x w f g))
    (fun f g => by rw [weightedOrder_mul x w hspan hw hWQ, enatToWithTopInt_add])

theorem weightedOrderAddValuation_apply (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hw : ∀ i, 0 < w i) (hWQ : WeightedGradedIsPolynomial x w)
    (f : O) : weightedOrderAddValuation x w hspan hw hWQ f = enatToWithTopInt (weightedOrder x w f) := rfl

end

abbrev WithTopIntValueMonoid := Multiplicative (WithTop ℤ)ᵒᵈ

theorem weightedOrderIsValuation : WeightedOrderIsValuation.{u} := by
  intro O _ _ _ _ L _ _ _ n x w hspan hw hWQ
  let v : Valuation O WithTopIntValueMonoid := weightedOrderAddValuation x w hspan hw hWQ
  have hS : nonZeroDivisors O ≤ v.supp.primeCompl := by
    intro s hs hsupp
    have h0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have : weightedOrderAddValuation x w hspan hw hWQ s = ⊤ := (AddValuation.mem_supp_iff _ s).1 hsupp
    rw [weightedOrderAddValuation_apply] at this
    have hne := weightedOrder_ne_top x w hspan h0
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hc, enatToWithTopInt_coe] at this
    exact WithTop.coe_ne_top this
  let μ' : Valuation L WithTopIntValueMonoid := v.extendToLocalization hS L
  refine ⟨μ', fun f a => ?_⟩
  have hμ : (show AddValuation L (WithTop ℤ) from μ') (algebraMap O L f) = weightedOrderAddValuation x w hspan hw hWQ f :=
    Valuation.extendToLocalization_apply_map_apply v hS L f
  show f ∈ weightedIdeal x w a ↔ (((a : ℕ) : ℤ) : WithTop ℤ) ≤ (show AddValuation L (WithTop ℤ) from μ') (algebraMap O L f)
  rw [hμ, weightedOrderAddValuation_apply, natCast_le_enatToWithTopInt_iff, mem_weightedIdeal_iff_le_weightedOrder]

end Foliation.Curves.GaloisCharts
