import Foliation.Curves.GaloisCharts.SaturatedCoverClauses
import Foliation.Curves.GaloisCharts.SeparatedAcrossCharts

open Foliation.Statement CompleteModels

universe u

namespace Foliation.Curves.GaloisCharts

section Gen
variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] [IsLocalRing O]

theorem derivation_iterate_add (D : Derivation k O O) (n : ℕ) (a b : O) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      map_add]

theorem derivation_mem_maximalIdeal_sq (D : Derivation k O O) (hD : ∀ z, D z ∈ IsLocalRing.maximalIdeal O) (x : O)
    (hx : x ∈ IsLocalRing.maximalIdeal O ^ 2) : D x ∈ IsLocalRing.maximalIdeal O ^ 2 := by
  rw [sq] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hD b)) (Ideal.mul_mem_mul hb (hD a))
  · rw [map_add]; exact add_mem ha hb

theorem derivation_iterate_mem_maximalIdeal_sq (D : Derivation k O O) (hD : ∀ z, D z ∈ IsLocalRing.maximalIdeal O) (n : ℕ) (x : O)
    (hx : x ∈ IsLocalRing.maximalIdeal O ^ 2) : (⇑D)^[n] x ∈ IsLocalRing.maximalIdeal O ^ 2 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact derivation_mem_maximalIdeal_sq D hD _ ih

theorem derivation_iterate_mul_sub_mem_sq (D : Derivation k O O) (hD : ∀ z, D z ∈ IsLocalRing.maximalIdeal O) (w : O) (n : ℕ) :
    ∀ z ∈ IsLocalRing.maximalIdeal O,
      (⇑D)^[n] (z * w) - w * (⇑D)^[n] z ∈ IsLocalRing.maximalIdeal O ^ 2 := by
  induction n with
  | zero => intro z _; simp [mul_comm]
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivation_iterate_add]
    have h1 : (⇑D)^[n] (z * D w) ∈ IsLocalRing.maximalIdeal O ^ 2 :=
      derivation_iterate_mem_maximalIdeal_sq D hD n _ (by rw [sq]; exact Ideal.mul_mem_mul hz (hD w))
    have h2 := ih (D z) (hD z)
    have h3 : (⇑D)^[n] (w * D z) = (⇑D)^[n] (D z * w) := by rw [mul_comm]
    have : (⇑D)^[n] (z * D w) + (⇑D)^[n] (w * D z) - w * (⇑D)^[n] (D z) =
        (⇑D)^[n] (z * D w) + ((⇑D)^[n] (D z * w) - w * (⇑D)^[n] (D z)) := by rw [h3]; ring
    rw [this]
    exact add_mem h1 h2

theorem smul_derivation_iterate_sub_mem_sq (D : Derivation k O O) (hD : ∀ z, D z ∈ IsLocalRing.maximalIdeal O) (v : O) (n : ℕ)
    (x : O) (hx : x ∈ IsLocalRing.maximalIdeal O) :
    (⇑(v • D))^[n] x - v ^ n * (⇑D)^[n] x ∈ IsLocalRing.maximalIdeal O ^ 2 := by
  have hDm : ∀ j, (⇑D)^[j] x ∈ IsLocalRing.maximalIdeal O := by
    intro j; cases j with
    | zero => exact hx
    | succ j => rw [Function.iterate_succ_apply']; exact hD _
  have hvD : ∀ z, (v • D) z ∈ IsLocalRing.maximalIdeal O := fun z => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hD z)
  induction n with
  | zero => simp
  | succ n ih =>
    set d := (⇑(v • D))^[n] x - v ^ n * (⇑D)^[n] x with hd
    have e : (⇑(v • D))^[n] x = v ^ n * (⇑D)^[n] x + d := by rw [hd]; ring
    rw [Function.iterate_succ_apply', e, map_add, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
      smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Function.iterate_succ_apply']
    have h1 : v * ((⇑D)^[n] x * D (v ^ n)) ∈ IsLocalRing.maximalIdeal O ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hDm n) (hD _))
    have h2 : (v • D) d ∈ IsLocalRing.maximalIdeal O ^ 2 := derivation_mem_maximalIdeal_sq (v • D) hvD d ih
    rw [Derivation.smul_apply, smul_eq_mul] at h2
    have : v * (v ^ n * D ((⇑D)^[n] x) + (⇑D)^[n] x * D (v ^ n)) + v * D d - v ^ (n + 1) * D ((⇑D)^[n] x) =
        v * ((⇑D)^[n] x * D (v ^ n)) + v * D d := by ring
    rw [this]
    exact add_mem h1 h2

end Gen

theorem logCanonicalDescendsFromLocalization : LogCanonicalDescendsFromLocalization.{u} := by
  intro k L _ _ _ B O hBO _ p hp hpO hloc θB θO u huO hunu hθ hlc
  classical
  have hmem_m : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ↔ IsNonunitIn (O : Set L) (x : L) := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero_and_inv_mem_subalgebra]
    simp only [IsNonunitIn, SetLike.mem_coe]; tauto
  have hmax : maximalIdealOf k O = IsLocalRing.maximalIdeal O := by
    unfold maximalIdealOf
    have : {x : O | IsNonunitIn (O : Set L) (x : L)} = (IsLocalRing.maximalIdeal O : Set O) := by
      ext x; exact (hmem_m x).symm
    rw [this, Ideal.span_eq]
  rw [hmax] at hlc
  set m := IsLocalRing.maximalIdeal O with hm
  let ι := Subalgebra.inclusion hBO
  have hp_iff : ∀ b : B, ι b ∈ m ↔ b ∈ p := fun b => (hmem_m _).trans (hpO b)
  let uO : O := ⟨u, huO⟩
  have huU : IsUnit uO := by
    rw [isUnit_iff_ne_zero_and_inv_mem_subalgebra]
    simp only [IsNonunitIn, not_or, not_not] at hunu
    exact hunu
  let θ' : Derivation k O O := uO • θO
  have hθB : ∀ b : B, ι (θB b) = θ' (ι b) := fun b => Subtype.ext (hθ b)
  have hunit_of : ∀ z : O, z ∉ m → IsUnit z := fun z hz => by
    by_contra h; exact hz ((IsLocalRing.mem_maximalIdeal z).2 h)

  have hlc' : LogCanonicalAt θ' m := by
    by_cases h0 : ∃ z, θO z ∉ m
    · obtain ⟨z, hz⟩ := h0
      left
      refine ⟨z, fun h => hz ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul] at h
      exact (Ideal.unit_mul_mem_iff_mem m huU).1 h
    · push_neg at h0
      rcases hlc with ⟨b, hb⟩ | hlc
      · exact absurd (h0 b) hb
      right
      intro n
      obtain ⟨x, hx, hxn⟩ := hlc n
      refine ⟨x, hx, fun h => hxn ?_⟩
      have hc := smul_derivation_iterate_sub_mem_sq θO h0 uO n x hx
      have h2 : uO ^ n * (⇑θO)^[n] x ∈ m ^ 2 := by
        have := sub_mem h hc
        rwa [sub_sub_cancel] at this
      exact (Ideal.unit_mul_mem_iff_mem _ (huU.pow n)).1 h2

  by_cases hB : ∃ b, θB b ∉ p
  · exact Or.inl hB
  push_neg at hB
  right
  intro n
  have hθ'B : ∀ b : B, θ' (ι b) ∈ m := fun b => by rw [← hθB]; exact (hp_iff _).2 (hB b)
  have hrep : ∀ z : O, ∃ b s : B, s ∉ p ∧ z * ι s = ι b := by
    intro z
    obtain ⟨b, s, hs, hz⟩ := hloc z z.2
    refine ⟨b, s, hs, Subtype.ext ?_⟩
    have hs0 : (s : L) ≠ 0 := by
      intro h0
      have : s = 0 := Subtype.ext h0
      exact hs (this ▸ p.zero_mem)
    show (z : L) * (s : L) = b
    rw [hz, div_mul_cancel₀ _ hs0]
  have hsU : ∀ s : B, s ∉ p → IsUnit (ι s) := fun s hs => hunit_of _ (fun h => hs ((hp_iff s).1 h))
  have hθ'O : ∀ z : O, θ' z ∈ m := by
    intro z
    obtain ⟨b, s, hs, hzs⟩ := hrep z
    have h1 : θ' (z * ι s) ∈ m := by rw [hzs]; exact hθ'B b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : z * θ' (ι s) ∈ m := Ideal.mul_mem_left _ _ (hθ'B s)
    have h3 : ι s * θ' z ∈ m := by
      have := sub_mem h1 h2
      rwa [add_sub_cancel_left] at this
    exact (Ideal.unit_mul_mem_iff_mem m (hsU s hs)).1 h3
  rcases hlc' with ⟨z, hz⟩ | hlc'
  · exact absurd (hθ'O z) hz
  obtain ⟨z, hz, hzn⟩ := hlc' n
  obtain ⟨b, s, hs, hzs⟩ := hrep z
  have hbp : b ∈ p := by rw [← hp_iff, ← hzs]; exact Ideal.mul_mem_right _ _ hz
  have hit : ∀ j (c : B), ι ((⇑θB)^[j] c) = (⇑θ')^[j] (ι c) := by
    intro j
    induction j with
    | zero => intro c; rfl
    | succ j ih => intro c; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hθB, ih]
  refine ⟨b, hbp, fun h => hzn ?_⟩
  have h1 : ι ((⇑θB)^[n] b) ∈ m ^ 2 := by
    have hle : p ^ 2 ≤ (m ^ 2).comap ι.toRingHom :=
      (Ideal.pow_right_mono (fun c hc => (hp_iff c).2 hc) 2).trans (Ideal.le_comap_pow _ 2)
    exact hle h
  rw [hit, ← hzs] at h1
  have hc := derivation_iterate_mul_sub_mem_sq θ' hθ'O (ι s) n z hz
  have h2 : ι s * (⇑θ')^[n] z ∈ m ^ 2 := by
    have := sub_mem h1 hc
    rwa [sub_sub_cancel] at this
  exact (Ideal.unit_mul_mem_iff_mem _ (hsU s hs)).1 h2

end Foliation.Curves.GaloisCharts
