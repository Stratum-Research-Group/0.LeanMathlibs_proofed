import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.ValuationTransfer
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.ExistenceOverAlgClosedCountableValued
open scoped NNReal
open KaehlerDifferential
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ} (d : Fin n → Derivation k K K)
  (τ₂ : Fin n → K) (E δ : ℝ≥0)

def semistableReductionDatum : AddSubgroup (Fin n → K) where
  carrier := {x | ∃ b : Fin n → K, (∀ j, v (b j) ≤ 1) ∧ ∀ i, v (x i - ∑ j, b j * d i (τ₂ j)) ≤ δ * E}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb, hx⟩ ⟨b', hb', hy⟩
    refine ⟨b + b', fun j => (v.map_add _ _).trans (max_le (hb j) (hb' j)), fun i => ?_⟩
    have : (x + y) i - ∑ j, (b + b') j * d i (τ₂ j)
        = (x i - ∑ j, b j * d i (τ₂ j)) + (y i - ∑ j, b' j * d i (τ₂ j)) := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [this]
    exact (v.map_add _ _).trans (max_le (hx i) (hy i))
  neg_mem' := by
    rintro x ⟨b, hb, hx⟩
    refine ⟨-b, fun j => by rw [Pi.neg_apply, Valuation.map_neg]; exact hb j, fun i => ?_⟩
    have : (-x) i - ∑ j, (-b) j * d i (τ₂ j) = - (x i - ∑ j, b j * d i (τ₂ j)) := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring
    rw [this, Valuation.map_neg]
    exact hx i

variable {v d τ₂ E δ}

theorem valuation_smul_lt {c : K} (hc : v c ≤ 1) {x : Fin n → K} (hx : x ∈ semistableReductionDatum v d τ₂ E δ) : c • x ∈ semistableReductionDatum v d τ₂ E δ := by
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨c • b, fun j => by rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hc (hb j), fun i => ?_⟩
  have : (c • x) i - ∑ j, (c • b) j * d i (τ₂ j) = c * (x i - ∑ j, b j * d i (τ₂ j)) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
  rw [this, map_mul]
  exact (mul_le_of_le_one_left zero_le hc).trans (hx i)

theorem of_valuation_lt {x : Fin n → K} (hx : ∀ i, v (x i) ≤ δ * E) : x ∈ semistableReductionDatum v d τ₂ E δ :=
  ⟨0, by simp, by simpa using hx⟩

theorem valuation_lt_of_mul (j : Fin n) : (fun i => d i (τ₂ j)) ∈ semistableReductionDatum v d τ₂ E δ := by
  classical
  refine ⟨Pi.single j 1, fun l => ?_, fun i => ?_⟩
  · by_cases h : l = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply]

end

theorem of_eq_zero {k K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (d : Fin n → Derivation k K K) (τ₂ : Fin n → K) (E δ : ℝ≥0) (hd : ∀ i g, v (d i g) ≤ E * v g)
    {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (τ₁ : Fin n → S) (ψ : S → K) (hψ1 : ∀ s, v (ψ s) ≤ 1)
    (hadd : ∀ x y, v (ψ (x + y) - (ψ x + ψ y)) ≤ δ) (hmul : ∀ x y, v (ψ (x * y) - ψ x * ψ y) ≤ δ)
    (hsurj : ∀ h, v h ≤ 1 → ∃ s, v (ψ s - h) ≤ δ)
    (hconst : ∀ γ : A, ∃ c : k, v (ψ (algebraMap A S γ) - algebraMap k K c) ≤ δ)
    (hτ : ∀ j, v (ψ (τ₁ j) - τ₂ j) ≤ δ)
    (c₀ : S) (hkill : ∀ s : S, c₀ • D (Algebra.adjoin A (Set.range τ₁)) S s = 0) (a : K) (ha1 : v a ≤ 1)
    (ha : v (ψ c₀ - a) ≤ δ) (h : K) (hh : v h ≤ 1) :
    ∃ b : Fin n → K, (∀ j, v (b j) ≤ 1) ∧ ∀ i, v (a * d i h - ∑ j, b j * d i (τ₂ j)) ≤ δ * E := by
  let g : K → (Fin n → K) := fun x i => d i x
  let N := semistableReductionDatum v d τ₂ E δ
  have g_add : ∀ x y, g (x + y) = g x + g y := fun x y => by ext i; simp [g]
  have g_sub : ∀ x y, g (x - y) = g x - g y := fun x y => by ext i; simp [g]
  have g_mul : ∀ x y, g (x * y) = x • g y + y • g x := fun x y => by ext i; simp [g]
  have F1 : ∀ e, v e ≤ δ → g e ∈ N := fun e he => of_valuation_lt (fun i => by
    calc v (d i e) ≤ E * v e := hd i e
      _ ≤ E * δ := by gcongr
      _ = δ * E := mul_comm _ _)
  have F2 : ∀ e x, v e ≤ δ → v x ≤ 1 → e • g x ∈ N := fun e x he hx => of_valuation_lt (fun i => by
    change v (e * d i x) ≤ _
    rw [map_mul]
    have : v (d i x) ≤ E := (hd i x).trans (mul_le_of_le_one_right zero_le hx)
    gcongr)
  have h_add : ∀ x y, g (ψ x) + g (ψ y) - g (ψ (x + y)) ∈ N := fun x y => by
    have := N.neg_mem (F1 _ (hadd x y))
    rwa [g_sub, g_add, neg_sub] at this
  have h_mul : ∀ x y, ψ x • g (ψ y) + ψ y • g (ψ x) - g (ψ (x * y)) ∈ N := fun x y => by
    have := N.neg_mem (F1 _ (hmul x y))
    rwa [g_sub, g_mul, neg_sub] at this
  have h_alg : ∀ r : Algebra.adjoin A (Set.range τ₁), g (ψ (algebraMap _ S r)) ∈ N := by
    rintro ⟨r, hr⟩
    change g (ψ r) ∈ N
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have := N.add_mem (F1 _ (hτ j)) (valuation_lt_of_mul j)
      rw [g_sub] at this
      simpa [g] using this
    | algebraMap γ =>
      obtain ⟨c, hc⟩ := hconst γ
      have := F1 _ hc
      rw [g_sub] at this
      have h0 : g (algebraMap k K c) = 0 := by ext i; simp [g]
      rwa [h0, sub_zero] at this
    | add x y _ _ hx hy =>
      have := N.sub_mem (N.add_mem hx hy) (h_add x y)
      rwa [sub_sub_cancel] at this
    | mul x y _ _ hx hy =>
      have := N.sub_mem (N.add_mem (valuation_smul_lt (hψ1 x) hy) (valuation_smul_lt (hψ1 y) hx)) (h_mul x y)
      rwa [sub_sub_cancel] at this
  obtain ⟨s, hs⟩ := hsurj h hh
  have main : ψ c₀ • g (ψ s) ∈ N :=
    transfer_of_valuation_eq (R := Algebra.adjoin A (Set.range τ₁)) ψ g N {c | v c ≤ 1} hψ1 (fun c hc x hx => valuation_smul_lt hc hx) h_add h_mul h_alg
      (fun c c' x => by
        have := F2 _ _ (hmul c c') (hψ1 x)
        rwa [sub_smul, mul_smul] at this)
      (fun c c' x => by
        have := F2 _ _ (hadd c c') (hψ1 x)
        rwa [sub_smul, add_smul] at this) s c₀ (hkill s)
  have e : a • g h = ψ c₀ • g (ψ s) - (ψ c₀ - a) • g (ψ s) - a • g (ψ s - h) := by
    rw [g_sub, sub_smul, smul_sub]; abel
  have : a • g h ∈ N := by
    rw [e]
    exact N.sub_mem (N.sub_mem main (F2 _ _ ha (hψ1 s))) (valuation_smul_lt ha1 (F1 _ hs))
  exact this

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer
