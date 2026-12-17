import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.JacobianSeriesAlgebra
import LargeCharacteristic.Excellent.JacobianSeriesField
import LargeCharacteristic.Excellent.JacobianSeriesNormal
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.Foundations.RegularQuotient

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section Derivations

variable {κ : Type u} [Field κ]

theorem jacobianSeries_closure_ker {F : Type u} [Field F] (D : F →+ F)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (s : Set F) (hs : ∀ x ∈ s, D x = 0) :
    ∀ x ∈ Subfield.closure s, D x = 0 := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, one_mul] at this
    simpa using this
  let K0 : Subfield F :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [hD, ha, hb, mul_zero, mul_zero, add_zero]
      one_mem' := h1
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero D
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_neg, ha, neg_zero]
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        by_cases ha0 : a = 0
        · rw [ha0, inv_zero, map_zero]
        · have h2 := hD a a⁻¹
          rw [mul_inv_cancel₀ ha0, h1, ha, mul_zero, add_zero] at h2
          exact (mul_eq_zero.1 h2.symm).resolve_left ha0 }
  intro x hx
  exact (Subfield.closure_le (t := K0)).2 hs hx

theorem jacobianSeries_closure_ker_ring {R : Type u} [CommRing R] (D : R →+ R)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (s : Set R) (hs : ∀ x ∈ s, D x = 0) :
    ∀ x ∈ Subring.closure s, D x = 0 := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, one_mul] at this
    simpa using this
  let K0 : Subring R :=
    { carrier := {x | D x = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [hD, ha, hb, mul_zero, mul_zero, add_zero]
      one_mem' := h1
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero D
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_neg, ha, neg_zero] }
  intro x hx
  exact (Subring.closure_le (t := K0)).2 hs hx

theorem jacobianSeries_map_pow {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
    (D : R →+ R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (x : R) : D (x ^ p) = 0 := by
  have key : ∀ k : ℕ, D (x ^ (k + 1)) = ((k + 1 : ℕ) : R) * x ^ k * D x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hD, ih]
      push_cast
      ring
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, key, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

theorem jacobianSeries_derivT_kills {p : ℕ} [CharP κ p] {n m : ℕ} (F : Subfield κ) (i : Fin n)
    (D : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hD : ∀ f β α, MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
      ((α i : κ) + 1) * MvPowerSeries.coeff (α + Finsupp.single i 1) (MvPolynomial.coeff β f))
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (hf : f ∈ jacobianSeries_sub p F n m) :
    D f = 0 := by
  ext β α
  rw [hD, MvPolynomial.coeff_zero_apply, map_zero]
  by_cases h : MvPowerSeries.coeff (α + Finsupp.single i 1) (MvPolynomial.coeff β f) = 0
  · rw [h, mul_zero]
  · have hp := ((jacobianSeriesNormal_mem_sub_iff.1 hf β).2 _).2 h i
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hp
    have : ((α i : κ) + 1) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff κ p _).2 hp
    rw [this, zero_mul]

theorem jacobianSeries_derivX_kills {p : ℕ} [CharP κ p] {n m : ℕ} (F : Subfield κ) (j : Fin m)
    (D : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hD : ∀ f β α, MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
      ((β j : κ) + 1) * MvPowerSeries.coeff α (MvPolynomial.coeff (β + Finsupp.single j 1) f))
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (hf : f ∈ jacobianSeries_sub p F n m) :
    D f = 0 := by
  ext β α
  rw [hD, MvPolynomial.coeff_zero_apply, map_zero]
  by_cases h : MvPowerSeries.coeff α (MvPolynomial.coeff (β + Finsupp.single j 1) f) = 0
  · rw [h, mul_zero]
  · have h' : MvPolynomial.coeff (β + Finsupp.single j 1) f ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    have hp := (jacobianSeriesNormal_mem_sub_iff.1 hf _).1 h' j
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hp
    have : ((β j : κ) + 1) = 0 := by exact_mod_cast (CharP.cast_eq_zero_iff κ p _).2 hp
    rw [this, zero_mul]

theorem jacobianSeries_derivC_kills {p : ℕ} {n m : ℕ} (F : Subfield κ) (δ : κ →+ κ)
    (hδ : ∀ c ∈ F, δ c = 0)
    (D : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hD : ∀ f β α, MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
      δ (MvPowerSeries.coeff α (MvPolynomial.coeff β f)))
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) (hf : f ∈ jacobianSeries_sub p F n m) :
    D f = 0 := by
  ext β α
  rw [hD, MvPolynomial.coeff_zero_apply, map_zero]
  exact hδ _ ((jacobianSeriesNormal_mem_sub_iff.1 hf β).2 α).1

open scoped Classical in

theorem jacobianSeries_pow_of_kills {p : ℕ} [Fact p.Prime] [CharP κ p] {B : Set κ}
    (hB : IsPBasis p (Subtype.val : B → κ)) (δ : B → κ →+ κ)
    (hδl : ∀ b x y, δ b (x * y) = x * δ b y + y * δ b x)
    (hδ : ∀ b b' : B, δ b b' = if b' = b then 1 else 0) {n m : ℕ}
    (f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hb : ∀ b β α, δ b (MvPowerSeries.coeff α (MvPolynomial.coeff β f)) = 0)
    (ht : ∀ (i : Fin n) β α,
      ((α i : κ) + 1) * MvPowerSeries.coeff (α + Finsupp.single i 1) (MvPolynomial.coeff β f) = 0)
    (hx : ∀ (j : Fin m) β α,
      ((β j : κ) + 1) * MvPowerSeries.coeff α (MvPolynomial.coeff (β + Finsupp.single j 1) f) = 0) :
    ∃ w, w ^ p = f := by
  classical
  apply jacobianSeries_exists_pow_eq
  intro β
  refine ⟨fun hβ j => ?_, fun α => ⟨jacobianSeries_pow_of_dual hB δ hδl hδ _ (fun b => hb b β α),
    fun hα i => ?_⟩⟩
  · by_cases hj : β j = 0
    · rw [hj]
      exact dvd_zero p
    obtain ⟨α, hα⟩ : ∃ α, MvPowerSeries.coeff α (MvPolynomial.coeff β f) ≠ 0 := by
      by_contra h
      push Not at h
      exact hβ (MvPowerSeries.ext fun α => by rw [h α, map_zero])
    have h1 := hx j (β - Finsupp.single j 1) α
    rw [Finsupp.sub_add_single_one_cancel hj] at h1
    have h2 : (((β - Finsupp.single j 1 : Fin m →₀ ℕ) j : ℕ) : κ) + 1 = 0 :=
      (mul_eq_zero.1 h1).resolve_right hα
    have h3 : (β - Finsupp.single j 1 : Fin m →₀ ℕ) j + 1 = β j := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [← h3]
    exact (CharP.cast_eq_zero_iff κ p _).1 (by exact_mod_cast h2)
  · by_cases hi : α i = 0
    · rw [hi]
      exact dvd_zero p
    have h1 := ht i β (α - Finsupp.single i 1)
    rw [Finsupp.sub_add_single_one_cancel hi] at h1
    have h2 : (((α - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) : κ) + 1 = 0 :=
      (mul_eq_zero.1 h1).resolve_right hα
    have h3 : (α - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = α i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [← h3]
    exact (CharP.cast_eq_zero_iff κ p _).1 (by exact_mod_cast h2)

theorem jacobianSeries_add_single_eq {σ : Type*} (α : σ →₀ ℕ) (i i' : σ) :
    α + Finsupp.single i 1 = Finsupp.single i' 1 ↔ α = 0 ∧ i' = i := by
  classical
  constructor
  · intro h
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply] at hi
    have hii : i' = i := by
      by_contra hne
      rw [if_neg hne] at hi
      omega
    subst hii
    refine ⟨?_, rfl⟩
    have h2 : α + Finsupp.single i' 1 = 0 + Finsupp.single i' 1 := by rw [h, zero_add]
    exact add_right_cancel h2
  · rintro ⟨rfl, rfl⟩
    rw [zero_add]

theorem jacobianSeries_add_single_ne_zero {σ : Type*} (α : σ →₀ ℕ) (i : σ) :
    α + Finsupp.single i 1 ≠ 0 := by
  intro h
  have := DFunLike.congr_fun h i
  simp at this

theorem jacobianSeries_derivC_gen {n m : ℕ} (δ : κ →+ κ) (hδ1 : δ 1 = 0)
    (D : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hD : ∀ f β α, MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
      δ (MvPowerSeries.coeff α (MvPolynomial.coeff β f))) :
    (∀ c, D (MvPolynomial.C (MvPowerSeries.C c)) = MvPolynomial.C (MvPowerSeries.C (δ c))) ∧
    (∀ i, D (MvPolynomial.C (MvPowerSeries.X i)) = 0) ∧ (∀ j, D (MvPolynomial.X j) = 0) := by
  classical
  refine ⟨fun c => ?_, fun i => ?_, fun j => ?_⟩
  · ext β α
    rw [hD, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs
    · rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
      split_ifs <;> simp
    · simp
  · ext β α
    rw [hD, MvPolynomial.coeff_C, MvPolynomial.coeff_zero_apply, map_zero]
    split_ifs
    · rw [MvPowerSeries.coeff_X]
      split_ifs <;> simp [hδ1]
    · simp
  · ext β α
    rw [hD, MvPolynomial.coeff_X, MvPolynomial.coeff_zero_apply, map_zero]
    split_ifs
    · rw [MvPowerSeries.coeff_one]
      split_ifs <;> simp [hδ1]
    · simp

theorem jacobianSeries_derivT_gen {n m : ℕ} (i : Fin n)
    (D : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hD : ∀ f β α, MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
      ((α i : κ) + 1) * MvPowerSeries.coeff (α + Finsupp.single i 1) (MvPolynomial.coeff β f)) :
    (∀ c, D (MvPolynomial.C (MvPowerSeries.C c)) = 0) ∧
    (∀ i', D (MvPolynomial.C (MvPowerSeries.X i')) = if i' = i then 1 else 0) ∧
    (∀ j, D (MvPolynomial.X j) = 0) := by
  classical
  refine ⟨fun c => ?_, fun i' => ?_, fun j => ?_⟩
  · ext β α
    rw [hD, MvPolynomial.coeff_C, MvPolynomial.coeff_zero_apply, map_zero]
    split_ifs
    · rw [MvPowerSeries.coeff_C, if_neg (jacobianSeries_add_single_ne_zero α i), mul_zero]
    · simp
  · ext β α
    rw [hD, MvPolynomial.coeff_C]
    split_ifs with h1 h2
    · subst h2
      rw [MvPowerSeries.coeff_X, MvPolynomial.coeff_one, if_pos h1, MvPowerSeries.coeff_one]
      by_cases hα : α = 0
      · subst hα
        simp
      · rw [if_neg (fun h => hα ((jacobianSeries_add_single_eq α i' i').1 h).1), if_neg hα, mul_zero]
    · rw [MvPowerSeries.coeff_X, if_neg (fun h => h2 ((jacobianSeries_add_single_eq α i i').1 h).2),
        mul_zero, MvPolynomial.coeff_zero_apply, map_zero]
    · simp only [MvPolynomial.coeff_one, if_neg h1, map_zero, mul_zero]
    · simp
  · ext β α
    rw [hD, MvPolynomial.coeff_X, MvPolynomial.coeff_zero_apply, map_zero]
    split_ifs
    · rw [MvPowerSeries.coeff_one, if_neg (jacobianSeries_add_single_ne_zero α i), mul_zero]
    · simp

theorem jacobianSeries_derivX_gen {n m : ℕ} (j : Fin m)
    (D : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
    (hD : ∀ f β α, MvPowerSeries.coeff α (MvPolynomial.coeff β (D f)) =
      ((β j : κ) + 1) * MvPowerSeries.coeff α (MvPolynomial.coeff (β + Finsupp.single j 1) f)) :
    (∀ a, D (MvPolynomial.C a) = 0) ∧
    (∀ j', D (MvPolynomial.X j') = if j' = j then 1 else 0) := by
  classical
  refine ⟨fun a => ?_, fun j' => ?_⟩
  · ext β α
    rw [hD, MvPolynomial.coeff_C, if_neg (fun h => jacobianSeries_add_single_ne_zero β j h.symm),
      map_zero, mul_zero, MvPolynomial.coeff_zero_apply, map_zero]
  · ext β α
    rw [hD, MvPolynomial.coeff_X]
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl, MvPolynomial.coeff_one]
      by_cases hβ : β = 0
      · subst hβ
        simp
      · rw [if_neg (fun h => hβ ((jacobianSeries_add_single_eq β j' j').1 h.symm).1),
          if_neg (Ne.symm hβ)]
        simp
    · rw [if_neg (fun h => hjj ((jacobianSeries_add_single_eq β j j').1 h.symm).2), if_neg hjj,
        MvPolynomial.coeff_zero_apply]
      simp

theorem jacobianSeries_adjoin_clear {R K : Type u} [CommRing R] [Field K] (π : R →+* K)
    (R₀ : Subring R) (Bt : Set R) (x : K)
    (hx : x ∈ Algebra.adjoin (Subfield.closure (π '' (R₀ : Set R))) (π '' Bt)) :
    ∃ s ∈ R₀, π s ≠ 0 ∧ ∃ Q ∈ Subring.closure ((R₀ : Set R) ∪ Bt), π s * x = π Q := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨1, R₀.one_mem, by simp, b, Subring.subset_closure (Or.inr hb), by simp⟩
  | algebraMap e =>
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 e.2
    have hcl : Subring.closure (π '' (R₀ : Set R)) = R₀.map π := by
      rw [← Subring.coe_map, Subring.closure_eq]
    rw [hcl] at hy hz
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 hy
    obtain ⟨c, hc, rfl⟩ := Subring.mem_map.1 hz
    have he : algebraMap (Subfield.closure (π '' (R₀ : Set R))) K e = π a / π c := by
      rw [hyz]
      rfl
    by_cases hc0 : π c = 0
    · refine ⟨1, R₀.one_mem, by simp, 0, Subring.zero_mem _, ?_⟩
      rw [he, hc0, div_zero, mul_zero, map_zero]
    · refine ⟨c, hc, hc0, a, Subring.subset_closure (Or.inl ha), ?_⟩
      rw [he]
      field_simp
  | add x y _ _ hx hy =>
    obtain ⟨s₁, hs₁, hs₁0, Q₁, hQ₁, h₁⟩ := hx
    obtain ⟨s₂, hs₂, hs₂0, Q₂, hQ₂, h₂⟩ := hy
    refine ⟨s₁ * s₂, R₀.mul_mem hs₁ hs₂, by simp [hs₁0, hs₂0], s₂ * Q₁ + s₁ * Q₂,
      Subring.add_mem _ (Subring.mul_mem _ (Subring.subset_closure (Or.inl hs₂)) hQ₁)
        (Subring.mul_mem _ (Subring.subset_closure (Or.inl hs₁)) hQ₂), ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨s₁, hs₁, hs₁0, Q₁, hQ₁, h₁⟩ := hx
    obtain ⟨s₂, hs₂, hs₂0, Q₂, hQ₂, h₂⟩ := hy
    refine ⟨s₁ * s₂, R₀.mul_mem hs₁ hs₂, by simp [hs₁0, hs₂0], Q₁ * Q₂,
      Subring.mul_mem _ hQ₁ hQ₂, ?_⟩
    rw [map_mul, map_mul, ← h₁, ← h₂]
    ring

theorem jacobianSeries_regular_count {R : Type u} [CommRing R] [IsRegularLocalRing R] {ι : Type*}
    [Fintype ι] (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hind : ∀ a : ι → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R)
    (hle : ringKrullDim R ≤ Fintype.card ι) :
    Ideal.span (Set.range x) = maximalIdeal R ∧ ringKrullDim R = Fintype.card ι := by
  classical
  obtain ⟨hreg, hdim⟩ := regularQuotient_of_independent x hx hind
  have hIm : Ideal.span (Set.range x) ≤ maximalIdeal R :=
    Ideal.span_le.2 (Set.range_subset_iff.2 hx)
  have : Nontrivial (R ⧸ Ideal.span (Set.range x)) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm)
  have h0 : ringKrullDim (R ⧸ Ideal.span (Set.range x)) = 0 := by
    have hnn : 0 ≤ ringKrullDim (R ⧸ Ideal.span (Set.range x)) := ringKrullDim_nonneg_of_nontrivial
    obtain ⟨a, ha⟩ : ∃ a : ℕ∞, ringKrullDim (R ⧸ Ideal.span (Set.range x)) = a := by
      cases h : ringKrullDim (R ⧸ Ideal.span (Set.range x)) with
      | bot => rw [h] at hnn; exact absurd hnn (by simp)
      | coe a => exact ⟨a, rfl⟩
    rw [ha] at hdim ⊢
    have h2 : ((a + Fintype.card ι : ℕ∞) : WithBot ℕ∞) ≤ ((Fintype.card ι : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]
      calc (a : WithBot ℕ∞) + ((Fintype.card ι : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := by
            rw [← hdim]; rfl
        _ ≤ _ := hle
    rw [WithBot.coe_le_coe] at h2
    induction a using ENat.recTopCoe with
    | top => simp at h2
    | coe k =>
      have : k + Fintype.card ι ≤ Fintype.card ι := by exact_mod_cast h2
      have hk : k = 0 := by omega
      subst hk
      rfl
  have hbot : maximalIdeal (R ⧸ Ideal.span (Set.range x)) = ⊥ := by
    have h1 := hreg.spanFinrank_maximalIdeal
    rw [h0] at h1
    have h3 : (maximalIdeal (R ⧸ Ideal.span (Set.range x))).spanFinrank = 0 := by exact_mod_cast h1
    exact (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal _).fg_of_isNoetherianRing).1 h3
  refine ⟨le_antisymm hIm fun z hz => ?_, ?_⟩
  · have hz' : Ideal.Quotient.mk _ z ∈ maximalIdeal (R ⧸ Ideal.span (Set.range x)) := by
      rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hz
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hz'
    exact hz'
  · rw [← hdim, h0, zero_add]

def jacobianSeries_F (p : ℕ) (B : Set κ) (Γ : Finset B) : Subfield κ :=
  jacobianSeries_subfield p B (Γ.map (Function.Embedding.subtype (· ∈ B)))

theorem jacobianSeries_F_pow (p : ℕ) (B : Set κ) (Γ : Finset B) (c : κ) :
    c ^ p ∈ jacobianSeries_F p B Γ :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem jacobianSeries_F_anti (p : ℕ) (B : Set κ) {Γ Γ' : Finset B} (h : Γ ⊆ Γ') :
    jacobianSeries_F p B Γ' ≤ jacobianSeries_F p B Γ := by
  apply Subfield.closure_mono
  rintro x (hx | ⟨hxB, hxΓ⟩)
  · exact Or.inl hx
  · refine Or.inr ⟨hxB, fun hx => hxΓ ?_⟩
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, h hy, rfl⟩

theorem jacobianSeries_sub_mono {p : ℕ} {F F' : Subfield κ} (h : F ≤ F') {n m : ℕ}
    {f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)} (hf : f ∈ jacobianSeries_sub p F n m) :
    f ∈ jacobianSeries_sub p F' n m := by
  rw [jacobianSeriesNormal_mem_sub_iff] at hf ⊢
  exact fun β => ⟨(hf β).1, fun α => ⟨h ((hf β).2 α).1, ((hf β).2 α).2⟩⟩

open scoped Classical in

theorem jacobianSeries_dual_kills {p : ℕ} [Fact p.Prime] [CharP κ p] {B : Set κ} (δ : B → κ →+ κ)
    (hδl : ∀ b x y, δ b (x * y) = x * δ b y + y * δ b x)
    (hδ : ∀ b b' : B, δ b b' = if b' = b then 1 else 0) (Γ : Finset B) (b : B) (hb : b ∈ Γ) :
    ∀ c ∈ jacobianSeries_F p B Γ, δ b c = 0 := by
  classical
  apply jacobianSeries_closure_ker (δ b) (hδl b)
  rintro x (⟨c, rfl⟩ | ⟨hxB, hxΓ⟩)
  · exact jacobianSeries_map_pow (δ b) (hδl b) c
  · have h1 := hδ b ⟨x, hxB⟩
    rw [if_neg] at h1
    · exact h1
    · intro hEq
      apply hxΓ
      simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe]
      exact ⟨b, hb, by rw [← hEq]⟩

open scoped Classical in

theorem jacobianSeries_inter_pow {p : ℕ} [Fact p.Prime] [CharP κ p] {B : Set κ}
    (hB : IsPBasis p (Subtype.val : B → κ)) (δ : B → κ →+ κ)
    (hδl : ∀ b x y, δ b (x * y) = x * δ b y + y * δ b x)
    (hδ : ∀ b b' : B, δ b b' = if b' = b then 1 else 0) (n m : ℕ)
    (z : FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)))
    (hz : ∀ Γ : Finset B, z ∈ Subfield.closure
      (algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
        (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) ''
          (jacobianSeries_sub p (jacobianSeries_F p B Γ) n m : Set _))) :
    ∃ w, w ^ p = z := by
  classical
  have : CharP (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) p :=
    charP_of_injective_ringHom (algebraMap κ _).injective p
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) z
  have hc0 : algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  set y₀ := a * c ^ (p - 1) with hy₀
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hy₀z : algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) y₀ =
        (algebraMap _ _ a / algebraMap _ _ c) * (algebraMap _ _ c) ^ p := by
    have hcp : (algebraMap (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
        (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) c) ^ p =
          (algebraMap _ _ c) ^ (p - 1) * algebraMap _ _ c := by
      rw [← pow_succ, hp1]
    rw [hy₀, map_mul, map_pow, hcp]
    field_simp

  have hkill : ∀ (D : Derivation ℤ (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) (Γ : Finset B),
      (∀ f ∈ jacobianSeries_sub p (jacobianSeries_F p B Γ) n m, D f = 0) → D y₀ = 0 := by
    intro D Γ hDΓ
    obtain ⟨D', hD'l, hD'⟩ := derivationCompletion_exists_localization_addMonoidHom
      (nonZeroDivisors (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)))
      (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) D.toLinearMap.toAddMonoidHom
      (fun x y => by simp [Derivation.leibniz, smul_eq_mul])
    have hzk : D' (algebraMap _ _ a / algebraMap _ _ c) = 0 := by
      apply jacobianSeries_closure_ker D' hD'l _ _ _ (hz Γ)
      rintro _ ⟨f, hf, rfl⟩
      rw [hD']
      change algebraMap _ _ (D f) = 0
      rw [hDΓ f hf, map_zero]
    apply IsFractionRing.injective (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))
      (FractionRing (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)))
    rw [map_zero]
    have h1 := hD' y₀
    change D' _ = algebraMap _ _ (D y₀) at h1
    rw [← h1, hy₀z, hD'l, hzk, jacobianSeries_map_pow D' hD'l, mul_zero, mul_zero, add_zero]

  choose Db hDb using fun b => jacobianSeries_exists_derivation_coeff n m (δ b) (hδl b)
  choose Dt hDt using fun i => jacobianSeries_exists_derivation_t (κ := κ) n m i
  choose DX hDX using fun j => jacobianSeries_exists_derivation_X (κ := κ) n m j
  have hb0 : ∀ b, Db b y₀ = 0 := fun b => hkill (Db b) {b} fun f hf =>
    jacobianSeries_derivC_kills _ (δ b) (jacobianSeries_dual_kills δ hδl hδ {b} b
      (Finset.mem_singleton_self b)) (Db b) (hDb b) f hf
  have ht0 : ∀ i, Dt i y₀ = 0 := fun i => hkill (Dt i) ∅ fun f hf =>
    jacobianSeries_derivT_kills _ i (Dt i) (hDt i) f hf
  have hx0 : ∀ j, DX j y₀ = 0 := fun j => hkill (DX j) ∅ fun f hf =>
    jacobianSeries_derivX_kills _ j (DX j) (hDX j) f hf
  obtain ⟨w, hw⟩ := jacobianSeries_pow_of_kills hB δ hδl hδ y₀
    (fun b β α => by rw [← hDb b, hb0 b]; simp)
    (fun i β α => by rw [← hDt i, ht0 i]; simp)
    (fun j β α => by rw [← hDX j, hx0 j]; simp)
  refine ⟨algebraMap _ _ w / algebraMap _ _ c, ?_⟩
  rw [div_pow, ← map_pow, hw, hy₀z]
  field_simp

def jacobianSeries_gen {n m : ℕ} (Γ : Finset κ) :
    Γ ⊕ Fin n ⊕ Fin m → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) :=
  Sum.elim (fun b => MvPolynomial.C (MvPowerSeries.C (b : κ)))
    (Sum.elim (fun i => MvPolynomial.C (MvPowerSeries.X i)) MvPolynomial.X)

theorem jacobianSeries_monomial_mem {p : ℕ} {n m : ℕ} (Γ : Finset κ)
    (μ : (Γ → Fin p) × (Fin n → Fin p) × (Fin m → Fin p)) :
    jacobianSeries_monomial μ ∈ Subring.closure (Set.range (jacobianSeries_gen (n := n) (m := m) Γ)) := by
  unfold jacobianSeries_monomial
  refine Subring.mul_mem _ (Subring.mul_mem _ ?_ ?_) ?_
  · exact Subring.prod_mem _ fun b _ => Subring.pow_mem _
      (Subring.subset_closure (Set.mem_range_self (f := jacobianSeries_gen (n := n) (m := m) Γ) (Sum.inl b))) _
  · exact Subring.prod_mem _ fun i _ => Subring.pow_mem _
      (Subring.subset_closure (Set.mem_range_self (f := jacobianSeries_gen (n := n) (m := m) Γ) (Sum.inr (Sum.inl i)))) _
  · exact Subring.prod_mem _ fun j _ => Subring.pow_mem _
      (Subring.subset_closure (Set.mem_range_self (f := jacobianSeries_gen (n := n) (m := m) Γ) (Sum.inr (Sum.inr j)))) _

theorem jacobianSeries_closure_top {p : ℕ} [Fact p.Prime] [CharP κ p] {B : Set κ}
    (hB : IsPBasis p (Subtype.val : B → κ)) (Γ : Finset κ) (hΓ : (Γ : Set κ) ⊆ B) {n m : ℕ}
    {K : Type u} [Field K] (φ : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+* K)
    (hφ : ∀ x : K, ∃ a c, x = φ a / φ c) (E : Subfield K)
    (hE : ∀ f ∈ jacobianSeries_sub p (jacobianSeries_subfield p B Γ) n m, φ f ∈ E)
    (σ : Fin (Fintype.card (Γ ⊕ Fin n ⊕ Fin m)) ≃ (Γ ⊕ Fin n ⊕ Fin m)) :
    Subfield.closure ((E : Set K) ∪ Set.range (φ ∘ jacobianSeries_gen Γ ∘ σ)) = ⊤ := by
  classical
  have hφmem : ∀ a, φ a ∈ Subfield.closure ((E : Set K) ∪ Set.range (φ ∘ jacobianSeries_gen Γ ∘ σ)) := by
    intro a
    obtain ⟨s, hs, rfl⟩ := jacobianSeries_generation hB Γ hΓ n m a
    rw [map_sum]
    refine Subfield.sum_mem _ fun μ _ => ?_
    rw [map_mul]
    refine Subfield.mul_mem _ (Subfield.subset_closure (Or.inl (hE _ (hs μ)))) ?_
    have h1 := jacobianSeries_monomial_mem (n := n) (m := m) Γ μ
    refine (Subring.closure_le.2 ?_ : _ ≤ ((Subfield.closure ((E : Set K) ∪
      Set.range (φ ∘ jacobianSeries_gen Γ ∘ σ))).toSubring.comap φ)) h1
    rintro _ ⟨i, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨σ.symm i, by simp⟩)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, c, rfl⟩ := hφ x
  exact Subfield.div_mem _ (hφmem a) (hφmem c)

theorem jacobianSeries_pow_mem_field {p : ℕ} [Fact p.Prime] [CharP κ p] (F : Subfield κ)
    (hF : ∀ c : κ, c ^ p ∈ F) {n m : ℕ} {K : Type u} [Field K]
    (φ : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) →+* K)
    (hφ : ∀ x : K, ∃ a c, x = φ a / φ c) (E : Subfield K)
    (hE : ∀ f ∈ jacobianSeries_sub p F n m, φ f ∈ E) (x : K) : x ^ p ∈ E := by
  obtain ⟨a, c, rfl⟩ := hφ x
  rw [div_pow, ← map_pow, ← map_pow]
  exact E.div_mem (hE _ (jacobianSeries_pow_mem_sub F hF n m a))
    (hE _ (jacobianSeries_pow_mem_sub F hF n m c))

theorem jacobianSeries_map_one {R : Type u} [CommRing R] (D : R →+ R)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) : D 1 = 0 := by
  have := hD 1 1
  simp only [mul_one, one_mul] at this
  simpa using this

end Derivations

abbrev jacobianSeriesRing (κ : Type u) [Field κ] (n m : ℕ) : Type u :=
  MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in

theorem jacobianSeries_exists {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] (n m : ℕ)
    (r : Ideal (jacobianSeriesRing κ n m)) [r.IsPrime] :
    ∃ (h : ℕ) (g : Fin h → jacobianSeriesRing κ n m)
      (d : Fin h → Derivation ℤ (jacobianSeriesRing κ n m) (jacobianSeriesRing κ n m)),
      r.height = h ∧ (∀ j, g j ∈ r) ∧
      r.map (algebraMap _ (Localization.AtPrime r)) =
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime r) (g j)) ∧
      (Matrix.of fun i j => d i (g j)).det ∉ r := by
  classical

  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) κ
  choose δ hδl hδ using fun b : B => derivationCompletion_exists_dual_addMonoidHom hB b

  obtain ⟨n', e, T, hT, ξ, k, y, hξ, hinj, hgen, halg, hdim⟩ := jacobianSeriesNormal_exists n m r
  set ψ := jacobianSeriesNormal_map T hT ξ with hψdef

  set π : jacobianSeriesRing κ n m →+* FractionRing (jacobianSeriesRing κ n m ⧸ r) :=
    (algebraMap (jacobianSeriesRing κ n m ⧸ r) (FractionRing (jacobianSeriesRing κ n m ⧸ r))).comp
      (Ideal.Quotient.mk r) with hπdef
  have hπ : ∀ f, π f = 0 ↔ f ∈ r := fun f => by
    rw [hπdef, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  have hπfrac : ∀ x : FractionRing (jacobianSeriesRing κ n m ⧸ r), ∃ a c, x = π a / π c := by
    intro x
    obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := jacobianSeriesRing κ n m ⧸ r) x
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨a', c', rfl⟩
  have hψinj : Function.Injective (π.comp ψ) :=
    (IsFractionRing.injective (jacobianSeriesRing κ n m ⧸ r) _).comp hinj
  let _ : Algebra (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
      (FractionRing (jacobianSeriesRing κ n m ⧸ r)) := (IsFractionRing.lift hψinj).toAlgebra
  have hlift : ∀ z, algebraMap (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
      (FractionRing (jacobianSeriesRing κ n m ⧸ r))
        (algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)) _ z) = π (ψ z) :=
    fun z => IsFractionRing.lift_algebraMap hψinj z
  have hK₁frac : ∀ x : FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)),
      ∃ a c, x = algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)) _ a /
        algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)) _ c := by
    intro x
    obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective
      (A := MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)) x
    exact ⟨a, c, rfl⟩
  have : CharP (FractionRing (jacobianSeriesRing κ n m ⧸ r)) p :=
    charP_of_injective_ringHom (algebraMap κ _).injective p
  have : CharP (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) p :=
    charP_of_injective_ringHom (algebraMap κ _).injective p

  have hfd : FiniteDimensional (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
      (FractionRing (jacobianSeriesRing κ n m ⧸ r)) := by
    have hc : (algebraMap (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
        (FractionRing (jacobianSeriesRing κ n m ⧸ r))).comp
          (algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)) _) = π.comp ψ :=
      RingHom.ext hlift
    have hGint : ∀ x ∈ Set.range (fun l => π (y l)),
        IsIntegral (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) x := by
      rintro _ ⟨l, rfl⟩
      obtain ⟨P, hP0, hP⟩ := halg l
      refine IsAlgebraic.isIntegral (show IsAlgebraic
        (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) (π (y l)) from
        ⟨P.map (algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))
        (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))),
        (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).2 hP0, ?_⟩)
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
      have h1 := congrArg (algebraMap (jacobianSeriesRing κ n m ⧸ r)
        (FractionRing (jacobianSeriesRing κ n m ⧸ r))) hP
      rw [map_zero, Polynomial.hom_eval₂] at h1
      exact h1
    have : Finite (Set.range (fun l => π (y l))) := Set.finite_range _ |>.to_subtype
    have hfdE := IntermediateField.finiteDimensional_adjoin hGint
    have htop : IntermediateField.adjoin (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
        (Set.range (fun l => π (y l))) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hmem : ∀ f, π f ∈ IntermediateField.adjoin
          (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) (Set.range (fun l => π (y l))) := by
        intro f
        refine (Subring.closure_le.2 ?_ : _ ≤ (IntermediateField.adjoin
          (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
            (Set.range (fun l => π (y l)))).toSubalgebra.toSubring.comap
              (algebraMap (jacobianSeriesRing κ n m ⧸ r) (FractionRing (jacobianSeriesRing κ n m ⧸ r))))
          (hgen f)
        rintro _ (⟨z, rfl⟩ | ⟨l, rfl⟩)
        · show π (ψ z) ∈ IntermediateField.adjoin
            (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) (Set.range (fun l => π (y l)))
          rw [← hlift]
          exact IntermediateField.algebraMap_mem _ _
        · show π (y l) ∈ IntermediateField.adjoin
            (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) (Set.range (fun l => π (y l)))
          exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
      obtain ⟨a, c, rfl⟩ := hπfrac x
      exact IntermediateField.div_mem _ (hmem a) (hmem c)
    rw [htop] at hfdE
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

  set L : Finset B → Subfield (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) :=
    fun Γ => Subfield.closure (algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))
      (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) ''
        (jacobianSeries_sub p (jacobianSeries_F p B Γ) n' e : Set _)) with hLdef
  have hL : ∀ Γ Γ', Γ ⊆ Γ' → L Γ' ≤ L Γ := fun Γ Γ' h =>
    Subfield.closure_mono (Set.image_mono fun f hf =>
      jacobianSeries_sub_mono (jacobianSeries_F_anti p B h) hf)
  have hint : ∀ z, (∀ Γ, z ∈ L Γ) → ∃ w, w ^ p = z := fun z hz =>
    jacobianSeries_inter_pow hB δ hδl hδ n' e z hz
  have := hfd
  obtain ⟨Γ₀, hΓ₀⟩ := jacobianSeries_field_degree (K := FractionRing (jacobianSeriesRing κ n m ⧸ r))
    L hL hint
  set Γκ : Finset κ := Γ₀.map (Function.Embedding.subtype (· ∈ B)) with hΓκ
  have hΓκB : (Γκ : Set κ) ⊆ B := by
    intro x hx
    simp only [hΓκ, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact b.2
  have hFpow : ∀ c : κ, c ^ p ∈ jacobianSeries_F p B Γ₀ := jacobianSeries_F_pow p B Γ₀

  have hLmem : ∀ f ∈ jacobianSeries_sub p (jacobianSeries_subfield p B Γκ) n' e,
      algebraMap (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))
        (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) f ∈ L Γ₀ :=
    fun f hf => Subfield.subset_closure ⟨f, hf, rfl⟩
  set σ₁ := (Fintype.equivFin (Γκ ⊕ Fin n' ⊕ Fin e)).symm with hσ₁
  obtain ⟨T₁, hfd₁, hrank₁, -⟩ := jacobianSeries_field_basis (L Γ₀)
    (jacobianSeries_pow_mem_field _ hFpow _ hK₁frac (L Γ₀) hLmem)
    ((algebraMap _ _) ∘ jacobianSeries_gen Γκ ∘ σ₁)
    (jacobianSeries_closure_top hB Γκ hΓκB _ hK₁frac (L Γ₀) hLmem σ₁)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hrank₁le : Module.finrank (L Γ₀) (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))) ≤
      p ^ Fintype.card (Γκ ⊕ Fin n' ⊕ Fin e) := by
    rw [hrank₁]
    exact Nat.pow_le_pow_right (by omega) ((Finset.card_le_univ T₁).trans (by simp))

  set KΓ : Subfield (FractionRing (jacobianSeriesRing κ n m ⧸ r)) :=
    Subfield.closure (π '' (jacobianSeries_sub p (jacobianSeries_F p B Γ₀) n m : Set _)) with hKΓdef
  have hKmem : ∀ f ∈ jacobianSeries_sub p (jacobianSeries_subfield p B Γκ) n m, π f ∈ KΓ :=
    fun f hf => Subfield.subset_closure ⟨f, hf, rfl⟩
  have hLK : ∀ z ∈ L Γ₀, algebraMap (FractionRing (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)))
      (FractionRing (jacobianSeriesRing κ n m ⧸ r)) z ∈ KΓ := by
    intro z hz
    refine (Subfield.closure_le.2 ?_ : L Γ₀ ≤ KΓ.comap _) hz
    rintro _ ⟨f, hf, rfl⟩
    show _ ∈ KΓ
    rw [hlift]
    exact hKmem _ (jacobianSeriesNormal_map_sub _ hFpow T hT ξ hξ f hf)
  have hrankK := hΓ₀ KΓ _ (jacobianSeries_pow_mem_field _ hFpow π hπfrac KΓ hKmem) hLK hfd₁ hrank₁le
  set σ := (Fintype.equivFin (Γκ ⊕ Fin n ⊕ Fin m)).symm with hσ
  obtain ⟨T, -, hrankT, hadj⟩ := jacobianSeries_field_basis KΓ
    (jacobianSeries_pow_mem_field _ hFpow π hπfrac KΓ hKmem)
    (π ∘ jacobianSeries_gen Γκ ∘ σ) (jacobianSeries_closure_top hB Γκ hΓκB π hπfrac KΓ hKmem σ)
  have hTcard : T.card ≤ Fintype.card (Γκ ⊕ Fin n' ⊕ Fin e) := by
    rw [hrankT] at hrankK
    exact (Nat.pow_le_pow_iff_right (by omega)).1 hrankK

  choose Db hDb using fun b : B => jacobianSeries_exists_derivation_coeff n m (δ b) (hδl b)
  choose Dt hDt using fun i => jacobianSeries_exists_derivation_t (κ := κ) n m i
  choose DX hDX using fun j => jacobianSeries_exists_derivation_X (κ := κ) n m j
  have hΓκmem : ∀ b : Γκ, ∃ b' : B, b' ∈ Γ₀ ∧ (b' : κ) = b := fun b => by
    have := b.2
    simp only [hΓκ, Finset.mem_map, Function.Embedding.coe_subtype] at this
    exact this
  choose bB hbBΓ hbB using hΓκmem
  set Dfam : Γκ ⊕ Fin n ⊕ Fin m → Derivation ℤ (jacobianSeriesRing κ n m) (jacobianSeriesRing κ n m) :=
    Sum.elim (fun b => Db (bB b)) (Sum.elim Dt DX) with hDfam
  have hC := fun b : Γκ => jacobianSeries_derivC_gen (δ (bB b))
    (jacobianSeries_map_one _ (hδl (bB b))) (Db (bB b)) (hDb (bB b))
  have hT' := fun i => jacobianSeries_derivT_gen i (Dt i) (hDt i)
  have hX' := fun j => jacobianSeries_derivX_gen j (DX j) (hDX j)
  have hdual : ∀ i i', Dfam i (jacobianSeries_gen Γκ i') = if i' = i then 1 else 0 := by
    intro i i'
    rcases i with b | i | j <;> rcases i' with b' | i' | j'
    · simp only [hDfam, jacobianSeries_gen, Sum.elim_inl]
      rw [(hC b).1, ← hbB b', hδ]
      simp only [Sum.inl.injEq]
      by_cases h : b' = b
      · subst h
        simp
      · have h' : bB b' ≠ bB b := fun h' => h (Subtype.ext (by rw [← hbB b', ← hbB b, h']))
        simp [h, h']
    · simp [hDfam, jacobianSeries_gen, (hC b).2.1]
    · simp [hDfam, jacobianSeries_gen, (hC b).2.2]
    · simp [hDfam, jacobianSeries_gen, (hT' i).1]
    · simp only [hDfam, jacobianSeries_gen, Sum.elim_inr, Sum.elim_inl]
      rw [(hT' i).2.1]
      simp
    · simp [hDfam, jacobianSeries_gen, (hT' i).2.2]
    · simp [hDfam, jacobianSeries_gen, (hX' j).1]
    · simp [hDfam, jacobianSeries_gen, (hX' j).1]
    · simp only [hDfam, jacobianSeries_gen, Sum.elim_inr]
      rw [(hX' j).2]
      simp
  have hkills : ∀ i, ∀ f ∈ jacobianSeries_sub p (jacobianSeries_F p B Γ₀) n m, Dfam i f = 0 := by
    rintro (b | i | j) f hf
    · exact jacobianSeries_derivC_kills _ (δ (bB b))
        (jacobianSeries_dual_kills δ hδl hδ Γ₀ (bB b) (hbBΓ b)) _ (hDb _) f hf
    · exact jacobianSeries_derivT_kills _ i _ (hDt i) f hf
    · exact jacobianSeries_derivX_kills _ j _ (hDX j) f hf

  set bt : Fin (Fintype.card (Γκ ⊕ Fin n ⊕ Fin m)) → jacobianSeriesRing κ n m :=
    jacobianSeries_gen Γκ ∘ σ with hbt
  choose s hs hs0 Q hQ hsQ using fun j : {j // j ∉ T} =>
    jacobianSeries_adjoin_clear π (jacobianSeries_sub p (jacobianSeries_F p B Γ₀) n m)
      (bt '' (T : Set _)) (π (bt j)) (by
        have := hadj j.1 j.2
        rwa [Set.image_comp] at this)
  set g : {j // j ∉ T} → jacobianSeriesRing κ n m := fun j => s j * bt j - Q j with hgdef
  have hg : ∀ j, g j ∈ r := fun j => by
    rw [← hπ, hgdef, map_sub, map_mul, hsQ, sub_self]
  have hDQ : ∀ (i j : {j // j ∉ T}), Dfam (σ i) (Q j) = 0 := by
    intro i j
    refine jacobianSeries_closure_ker_ring (Dfam (σ i)).toLinearMap.toAddMonoidHom
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul]) _ ?_ (Q j) (hQ j)
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact hkills _ x hx
    · show Dfam (σ i) (jacobianSeries_gen Γκ (σ k)) = 0
      rw [hdual, if_neg]
      intro h
      exact i.2 (σ.injective h ▸ hk)
  set M := Matrix.of fun i j : {j // j ∉ T} => Dfam (σ i) (g j) with hMdef
  have hM : M = Matrix.diagonal (fun j => s j) := by
    refine Matrix.ext fun i j => ?_
    rw [hMdef, Matrix.of_apply, hgdef, map_sub, Derivation.leibniz, hDQ, hkills _ _ (hs j),
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, sub_zero, Matrix.diagonal_apply]
    show s j * Dfam (σ i) (jacobianSeries_gen Γκ (σ j)) = _
    rw [hdual]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg (fun h => hij (Subtype.ext (σ.injective h).symm)), if_neg hij, mul_zero]
  have hdetM : M.det ∉ r := by
    rw [hM, Matrix.det_diagonal]
    intro h
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hs0 j ((hπ _).2 hj)

  have hind := regularQuotient_independent_of_derivation r g hg
    (fun i => (Dfam (σ i)).toLinearMap.toAddMonoidHom)
    (fun i a b => by simp [Derivation.leibniz, smul_eq_mul]) hdetM
  have : IsRegularRing (MvPowerSeries (Fin n) κ) := mvPowerSeries_isRegularRing (Fin n)
  have hx : ∀ j, algebraMap (jacobianSeriesRing κ n m) (Localization.AtPrime r) (g j) ∈
      maximalIdeal (Localization.AtPrime r) := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime r) r (g j)).2 (hg j)
  have hdimr := IsLocalization.AtPrime.ringKrullDim_eq_height r (Localization.AtPrime r)
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℕ, r.height = h0 :=
    ENat.ne_top_iff_exists.1 Ideal.height_ne_top_of_isPrime |>.imp fun _ h => h.symm
  have hcardT : h0 ≤ Fintype.card {j // j ∉ T} := by
    rw [hh0] at hdim
    have h1 : h0 + n' + e ≤ n + m := by exact_mod_cast hdim
    have h2 : Fintype.card {j // j ∉ T} =
        Fintype.card (Fin (Fintype.card (Γκ ⊕ Fin n ⊕ Fin m))) - T.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at h2 hTcard
    omega
  have hle : ringKrullDim (Localization.AtPrime r) ≤ Fintype.card {j // j ∉ T} := by
    rw [hdimr, hh0]
    exact_mod_cast hcardT
  obtain ⟨hspan, hcount⟩ := jacobianSeries_regular_count
    (fun j => algebraMap (jacobianSeriesRing κ n m) (Localization.AtPrime r) (g j)) hx hind hle

  set e' := (Fintype.equivFin {j // j ∉ T}).symm with he'
  refine ⟨Fintype.card {j // j ∉ T}, fun a => g (e' a), fun a => Dfam (σ (e' a)), ?_,
    fun a => hg _, ?_, ?_⟩
  · rw [hdimr] at hcount
    exact_mod_cast hcount
  · rw [Localization.AtPrime.map_eq_maximalIdeal, ← hspan]
    congr 1
    exact (e'.surjective.range_comp (fun j => algebraMap (jacobianSeriesRing κ n m)
      (Localization.AtPrime r) (g j))).symm
  · have hsub : (Matrix.of fun a b => Dfam (σ (e' a)) (g (e' b))) = M.submatrix e' e' := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdetM

theorem jacobianSeries_fibre {S H : Type u} [CommRing S] [IsDomain S] [CommRing H]
    [Algebra S H] [IsRegularRing H] (r : Ideal S) [r.IsPrime] {h : ℕ} (g : Fin h → S)
    (hg : ∀ j, g j ∈ r)
    (hspan : r.map (algebraMap S (Localization.AtPrime r)) =
      Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime r) (g j)))
    (d : Fin h → S →+ S) (D : Fin h → H →+ H)
    (hDl : ∀ i a b, D i (a * b) = a * D i b + b * D i a)
    (hD : ∀ i z, D i (algebraMap S H z) = algebraMap S H (d i z))
    (hdet : (Matrix.of fun i j => d i (g j)).det ∉ r)
    (Y : Ideal H) [Y.IsPrime] (hY : Y.comap (algebraMap S H) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸ r.map (algebraMap S (Localization.AtPrime Y))) := by
  classical
  set G : Fin h → H := fun j => algebraMap S H (g j) with hGdef
  have hG : ∀ j, G j ∈ Y := fun j => by
    rw [hGdef, ← Ideal.mem_comap, hY]
    exact hg j
  have hdetH : (Matrix.of fun i j => D i (G j)).det ∉ Y := by
    have hM : (Matrix.of fun i j => D i (G j)) =
        (algebraMap S H).mapMatrix (Matrix.of fun i j => d i (g j)) := by
      ext i j
      simp [hGdef, hD]
    rw [hM, ← RingHom.map_det, ← Ideal.mem_comap, hY]
    exact hdet
  set x : Fin h → Localization.AtPrime Y := fun j => algebraMap H (Localization.AtPrime Y) (G j)
    with hxdef
  have hx : ∀ j, x j ∈ maximalIdeal (Localization.AtPrime Y) := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Y) Y (G j)).2 (hG j)
  have hind := regularQuotient_independent_of_derivation Y G hG D hDl hdetH
  obtain ⟨hreg, -⟩ := regularQuotient_of_independent x hx hind
  have hxS : ∀ j, x j = algebraMap S (Localization.AtPrime Y) (g j) := fun j => by
    rw [hxdef, hGdef, IsScalarTower.algebraMap_apply S H (Localization.AtPrime Y)]
  have heq : r.map (algebraMap S (Localization.AtPrime Y)) = Ideal.span (Set.range x) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      have hz' : algebraMap S (Localization.AtPrime r) z ∈
          (Ideal.span (Set.range g)).map (algebraMap S (Localization.AtPrime r)) := by
        rw [Ideal.map_span, ← Set.range_comp, Function.comp_def, ← hspan]
        exact Ideal.mem_map_of_mem _ hz
      obtain ⟨⟨a, s⟩, has⟩ := (IsLocalization.mem_map_algebraMap_iff r.primeCompl
        (Localization.AtPrime r)).1 hz'
      have has' : z * s = a := by
        apply IsLocalization.injective (Localization.AtPrime r)
          (M := r.primeCompl) (Ideal.primeCompl_le_nonZeroDivisors r)
        rw [map_mul]
        exact has
      have hsY : algebraMap S H s ∉ Y := by
        rw [← Ideal.mem_comap, hY]
        exact s.2
      have hu : IsUnit (algebraMap S (Localization.AtPrime Y) s) := by
        rw [IsScalarTower.algebraMap_apply S H (Localization.AtPrime Y)]
        exact IsLocalization.map_units (Localization.AtPrime Y) (⟨_, hsY⟩ : Y.primeCompl)
      have ha : algebraMap S (Localization.AtPrime Y) a ∈ Ideal.span (Set.range x) := by
        have h1 : (Ideal.span (Set.range g)).map (algebraMap S (Localization.AtPrime Y)) =
            Ideal.span (Set.range x) := by
          have hx' : x = fun j => algebraMap S (Localization.AtPrime Y) (g j) := funext hxS
          rw [hx', Ideal.map_span, ← Set.range_comp]
          rfl
        rw [← h1]
        exact Ideal.mem_map_of_mem _ a.2
      rw [Ideal.mem_comap]
      have h2 : algebraMap S (Localization.AtPrime Y) z =
          algebraMap S (Localization.AtPrime Y) a * ↑hu.unit⁻¹ := by
        rw [← has', map_mul, mul_assoc, hu.mul_val_inv, mul_one]
      rw [h2]
      exact Ideal.mul_mem_right _ _ ha
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hxS]
      exact Ideal.mem_map_of_mem _ (hg j)
  rw [heq]
  exact hreg

theorem jacobianSeries_completedFibre {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    (n m : ℕ) (q r : Ideal (jacobianSeriesRing κ n m)) [q.IsPrime] [r.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
    [Y.IsPrime]
    (hY : Y.comap (algebraMap (jacobianSeriesRing κ n m)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      r.map (algebraMap (jacobianSeriesRing κ n m) (Localization.AtPrime Y))) := by
  classical
  obtain ⟨h, g, d, -, hg, hspan, hdet⟩ := jacobianSeries_exists (p := p) n m r
  have : IsRegularRing (MvPowerSeries (Fin n) κ) := mvPowerSeries_isRegularRing (Fin n)
  have : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have : IsNoetherianRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) := completionFacts_isNoetherianRing _
  have : IsRegularLocalRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) := (completionFacts_isRegularLocalRing_iff _).2 inferInstance
  have : CharP (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) p :=
    charP_of_injective_ringHom (algebraMap κ _).injective p
  have : CharP (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q))) p :=
    charP_of_injective_ringHom (algebraMap κ _).injective p
  obtain ⟨N, -, ⟨e⟩⟩ := exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing (p := p)
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
  have : IsRegularRing (MvPowerSeries (Fin N) (ResidueField (AdicCompletion
      (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))) :=
    mvPowerSeries_isRegularRing (Fin N)
  have : IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q)) := IsRegularRing.of_ringEquiv e
  choose D₁ hD₁l hD₁ using fun i => derivationCompletion_exists_localization_addMonoidHom
    q.primeCompl (Localization.AtPrime q) (d i).toLinearMap.toAddMonoidHom
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  choose D hDl hD using fun i => derivationCompletion_exists_adicCompletion_addMonoidHom
    (maximalIdeal (Localization.AtPrime q)) (D₁ i) (hD₁l i)
  refine jacobianSeries_fibre r g hg hspan (fun i => (d i).toLinearMap.toAddMonoidHom) D hDl
    (fun i z => ?_) (by simpa using hdet) Y hY
  rw [IsScalarTower.algebraMap_apply (jacobianSeriesRing κ n m) (Localization.AtPrime q),
    hD, hD₁ i z, ← IsScalarTower.algebraMap_apply]

end Excellent

end LargeCharacteristic

end
