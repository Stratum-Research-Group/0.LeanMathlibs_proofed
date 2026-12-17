import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CurveIdealInPowerSeries
import Foliation.CodimOne.ClosedForms.PowerSeriesDerivations
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open MvPowerSeries IsLocalRing

section Der

variable {K : Type u} [Field K] {n : ℕ}

theorem pderiv_some_embedTVariable (i : Fin n) (g : PowerSeries K) : MvPowerSeries.pderiv (R := K) (some i) (embedTVariable K n g) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_embedTVariable, if_neg, MulZeroClass.zero_mul, map_zero]
  intro h
  have := congrArg (fun q => q (some i)) h
  simp at this

theorem derivation_embedTVariable_eq_zero' (D : Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K))
    (hD : D (X none) = 0) (g : PowerSeries K) : D (embedTVariable K n g) = 0 := by
  classical
  rw [CodimOne.ClosedForms.PowerSeriesDerivations.derivation_eq_sum_smul_pderiv D, CodimOne.PowerSeries.derivation_sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Derivation.smul_apply]
  cases v with
  | none => rw [hD, zero_smul]
  | some i => rw [pderiv_some_embedTVariable, smul_zero]

theorem derivation_mem_curveIdeal_of_X_mem (D : Derivation K (MvPowerSeries (Option (Fin n)) K) (MvPowerSeries (Option (Fin n)) K))
    (hD : D (X none) = 0) (hx : ∀ i, D (X (some i)) ∈ curveIdeal K n) (f : MvPowerSeries (Option (Fin n)) K) :
    D f ∈ curveIdeal K n := by
  classical
  rw [CodimOne.ClosedForms.PowerSeriesDerivations.derivation_eq_sum_smul_pderiv D, CodimOne.PowerSeries.derivation_sum_apply]
  refine Ideal.sum_mem _ fun v _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  cases v with
  | none => rw [hD, MulZeroClass.zero_mul]; exact zero_mem _
  | some i => exact Ideal.mul_mem_right _ _ (hx i)

end Der

section Nil

open scoped Matrix

theorem matrix_pow_dim_eq_zero_of_isNilpotent_field {F : Type*} [Field F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (h : IsNilpotent M) :
    M ^ m = 0 := by
  have h1 : IsNilpotent (Matrix.toLin' M) := h.map (Matrix.toLinAlgEquiv' (R := F) (n := Fin m))
  have h2 := IsNilpotent.charpoly_eq_X_pow_finrank h1
  have h3 := LinearMap.aeval_self_charpoly (Matrix.toLin' M)
  rw [h2, Module.finrank_fin_fun, _root_.map_pow, Polynomial.aeval_X] at h3
  have h4 : Matrix.toLinAlgEquiv' (R := F) (n := Fin m) (M ^ m) = 0 := by
    rw [_root_.map_pow]; exact h3
  exact (Matrix.toLinAlgEquiv' (R := F) (n := Fin m)).injective (by rw [h4, _root_.map_zero])

theorem quotientMk_sum_mul_eq_mulVec {S : Type*} [CommRing S] (J : Ideal S) {A F : Type*} [Fintype F] (M : Matrix A F S) (v : F → S)
    (a : A) : Ideal.Quotient.mk J (∑ l, M a l * v l) =
      (M.map (Ideal.Quotient.mk J) *ᵥ fun l => Ideal.Quotient.mk J (v l)) a := by
  simp [Matrix.mulVec, dotProduct, map_sum, _root_.map_mul]

variable {k : Type*} [Field k] {S : Type*} [CommRing S] [Algebra k S] [IsLocalRing S]

theorem derivation_mem_maximalIdeal_sq (ξ : Derivation k S S) (hξ : ∀ s, ξ s ∈ maximalIdeal S) {z : S} (hz : z ∈ maximalIdeal S ^ 2) :
    ξ z ∈ maximalIdeal S ^ 2 := by
  rw [pow_two] at hz ⊢
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hξ b)) (Ideal.mul_mem_mul hb (hξ a))
  · intro x y hx hy; rw [_root_.map_add]; exact add_mem hx hy

theorem linearPart_isNilpotent_of_block {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E] (ξ : Derivation k S S)
    (hξ : ∀ s, ξ s ∈ maximalIdeal S) (x : Fin m → S) (hx : ∀ i, x i ∈ maximalIdeal S)
    (hind : ∀ c : Fin m → S, ∑ l, c l * x l ∈ maximalIdeal S ^ 2 → ∀ l, c l ∈ maximalIdeal S)
    (e : E → S) (Em : Matrix E (Fin m) S) (hE : ∀ a, e a - ∑ l, Em a l * x l ∈ maximalIdeal S ^ 2)
    (β : Matrix (Fin m) E S) (h1 : ∀ i, ξ (x i) - ∑ a, β i a * e a ∈ maximalIdeal S ^ 2)
    (C : Matrix E E S) (h2 : ∀ a, ξ (e a) - ∑ b, C a b * e b ∈ maximalIdeal S ^ 2)
    (hC : IsNilpotent (C.map (residue S))) :
    (∀ i, ξ (x i) - ∑ l, (β * Em) i l * x l ∈ maximalIdeal S ^ 2) ∧ IsNilpotent ((β * Em).map (residue S)) := by
  classical
  set J := maximalIdeal S ^ 2 with hJ
  let π := Ideal.Quotient.mk J
  have hπ : ∀ z, z ∈ J ↔ π z = 0 := fun z => (Ideal.Quotient.eq_zero_iff_mem).symm
  let xb : Fin m → S ⧸ J := fun l => π (x l)
  let eb : E → S ⧸ J := fun a => π (e a)
  let ξx : Fin m → S ⧸ J := fun i => π (ξ (x i))
  let ξe : E → S ⧸ J := fun a => π (ξ (e a))
  have eq_of_mem : ∀ {u v : S}, u - v ∈ J → π u = π v := fun h => by
    have := (hπ _).1 h; rwa [_root_.map_sub, sub_eq_zero] at this
  have hE' : eb = Em.map π *ᵥ xb := funext fun a => by rw [← quotientMk_sum_mul_eq_mulVec J]; exact eq_of_mem (hE a)
  have h1' : ξx = β.map π *ᵥ eb := funext fun i => by rw [← quotientMk_sum_mul_eq_mulVec J]; exact eq_of_mem (h1 i)
  have h2' : ξe = C.map π *ᵥ eb := funext fun a => by rw [← quotientMk_sum_mul_eq_mulVec J]; exact eq_of_mem (h2 a)
  have part1 : ξx = (β * Em).map π *ᵥ xb := by
    rw [h1', hE', Matrix.mulVec_mulVec, Matrix.map_mul]
  refine ⟨fun i => (hπ _).2 ?_, ?_⟩
  · rw [_root_.map_sub, sub_eq_zero, quotientMk_sum_mul_eq_mulVec J]
    exact congrFun part1 i

  have hxiE : ξe = Em.map π *ᵥ ξx := by
    funext a
    have hd : ξ (e a) - ξ (∑ l, Em a l * x l) ∈ J := by
      rw [← _root_.map_sub]; exact derivation_mem_maximalIdeal_sq ξ hξ (hE a)
    have hs : ξ (∑ l, Em a l * x l) - ∑ l, Em a l * ξ (x l) ∈ J := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, hJ, pow_two]
      exact Ideal.mul_mem_mul (hx l) (hξ _)
    have hds := add_mem hd hs
    rw [sub_add_sub_cancel] at hds
    have := eq_of_mem hds
    show π (ξ (e a)) = _
    rw [this, quotientMk_sum_mul_eq_mulVec J]
  have hrel : ∀ a l, (Em * (β * Em) - C * Em) a l ∈ maximalIdeal S := by
    intro a
    apply hind
    rw [hπ, quotientMk_sum_mul_eq_mulVec J]
    have : (Em * (β * Em) - C * Em).map π *ᵥ xb = 0 := by
      rw [Matrix.map_sub _ (fun a b => _root_.map_sub π a b), Matrix.sub_mulVec, Matrix.map_mul, show (C * Em).map π = C.map π * Em.map π from Matrix.map_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← part1, ← hE', ← hxiE, ← h2', sub_self]
    exact congrFun this a
  set ρ := residue S
  have hres : Em.map ρ * (β * Em).map ρ = C.map ρ * Em.map ρ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext a l
    simp only [Matrix.map_apply]
    rw [← sub_eq_zero, ← _root_.map_sub]
    exact (residue_eq_zero_iff _).2 (by simpa [Matrix.sub_apply] using hrel a l)
  set M := (β * Em).map ρ with hM
  have hM' : M = β.map ρ * Em.map ρ := by rw [hM, Matrix.map_mul]
  have hpow : ∀ N, Em.map ρ * M ^ N = (C.map ρ) ^ N * Em.map ρ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hres, ← Matrix.mul_assoc, ← pow_succ]
  obtain ⟨N, hN⟩ := hC
  refine ⟨N + 1, ?_⟩
  have : M ^ (N + 1) = β.map ρ * (Em.map ρ * M ^ N) := by
    rw [pow_succ', ← Matrix.mul_assoc, ← hM']
  rw [this, hpow, hN, Matrix.zero_mul, Matrix.mul_zero]

end Nil
end Foliation.AllRanks.Local.GoodLocus
