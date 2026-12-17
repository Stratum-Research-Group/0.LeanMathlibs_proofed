import Desingularization.WeakFactorization.Fans.PrimitiveVectors
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem one_le_of_isPrimitive {k : ℕ} {w z : Fin k → ℤ} (hw : IsPrimitive w) {e : ℚ} (he : 0 < e) (h : toRatVec z = e • toRatVec w) :
    1 ≤ e := by
  have hden : ∀ i, (e.den : ℤ) ∣ w i := by
    intro i
    have hi := congrFun h i
    simp only [toRatVec, Pi.smul_apply, smul_eq_mul] at hi
    have h2 : (z i : ℚ) * (e.den : ℚ) = (e.num : ℚ) * (w i : ℚ) := by
      rw [hi, ← Rat.mul_den_eq_num e]
      ring
    have h3 : z i * (e.den : ℤ) = e.num * w i := by exact_mod_cast h2
    have hcop : IsCoprime (e.den : ℤ) e.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact e.reduced
    exact hcop.dvd_of_dvd_mul_left ⟨z i, by rw [← h3]; ring⟩
  have hg : (e.den : ℤ) ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun i _ => hden i)
  rw [show Finset.univ.gcd w = 1 from hw] at hg
  have hd1 : e.den = 1 := by
    have := Int.eq_one_of_dvd_one (by positivity) hg
    exact_mod_cast this
  have he' : ((e.num : ℤ) : ℚ) = e := (Rat.den_eq_one_iff e).mp hd1
  have hnum : 0 < e.num := Rat.num_pos.mpr he
  rw [← he']
  exact_mod_cast hnum

theorem exists_primitive_centre {θ : Finset (Fin (m + 1) → ℤ)} {r : (Fin (m + 1) → ℤ) → ℚ}
    (hind : LinearIndependent ℚ (fun u : (θ : Set (Fin (m + 1) → ℤ)) => toRatVec (u : Fin (m + 1) → ℤ)))
    (hpr : ∀ u ∈ θ, projInt u ≠ 0)
    (hrel : ∑ u ∈ θ, r u • toRatVec (primitivePart (projInt u)) = 0) (hr1 : ∀ u ∈ θ, |r u| ≤ 1) (hr0 : ∀ u ∈ θ, r u ≠ 0)
    (hC : (∑ u ∈ θ.filter (fun u => r u < 0), primitivePart (projInt u)) ≠ 0) :
    ∃ v : Fin (m + 1) → ℤ, IsPrimitive v ∧ InRelativeInterior θ v ∧ ∃ e : ℚ, 1 ≤ e ∧
      toRatVec (∑ u ∈ θ.filter (fun u => r u < 0), primitivePart (projInt u)) = e • toRatVec (primitivePart (projInt v)) := by
  classical
  have hg : ∀ u ∈ θ, ∃ g : ℚ, 0 < g ∧
      projRat (toRatVec u) = g • toRatVec (primitivePart (projInt u)) :=
    fun u hu => exists_pos_projRat_eq_smul (hpr u hu)
  choose! g hgpos hgeq using hg
  set C := ∑ u ∈ θ.filter (fun u => r u < 0), primitivePart (projInt u) with hCdef
  have hCq : toRatVec C ≠ 0 := by
    intro h0
    apply hC
    apply toRatVec_injective
    rw [h0, toRatVec_zero]
  set d : (Fin (m + 1) → ℤ) → ℚ := fun u => (if r u < 0 then 2 else 0) + r u with hd
  have hdpos : ∀ u ∈ θ, 0 < d u := by
    intro u hu
    simp only [hd]
    split_ifs with hneg
    · have h1 := (abs_le.mp (hr1 u hu)).1
      linarith
    · have h0 := hr0 u hu
      rw [not_lt] at hneg
      simpa using lt_of_le_of_ne hneg (Ne.symm h0)
  set p : Fin (m + 1) → ℚ := ∑ u ∈ θ, (d u / g u) • toRatVec u with hp
  have hprojSum : ∀ (a : (Fin (m + 1) → ℤ) → ℚ),
      projRat (∑ u ∈ θ, a u • toRatVec u) = ∑ u ∈ θ, a u • projRat (toRatVec u) := by
    intro a
    funext i
    simp [projRat, Finset.sum_apply, Pi.smul_apply]
  have hprojSmul : ∀ (c : ℚ) (x : Fin (m + 1) → ℚ), projRat (c • x) = c • projRat x := by
    intro c x
    funext i
    simp [projRat]
  have hpp : projRat p = (2 : ℚ) • toRatVec C := by
    rw [hp, hprojSum]
    have e1 : ∑ u ∈ θ, (d u / g u) • projRat (toRatVec u)
        = ∑ u ∈ θ, d u • toRatVec (primitivePart (projInt u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hgeq u hu, smul_smul, div_mul_cancel₀ _ (ne_of_gt (hgpos u hu))]
    rw [e1]
    simp only [hd, add_smul, Finset.sum_add_distrib, hrel, add_zero]
    rw [hCdef, toRatVec_sum, Finset.sum_filter, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp
  obtain ⟨N, hN, hz⟩ := exists_clear_denominators p
  choose w hw using hz
  have hwq : toRatVec w = (N : ℚ) • p := by
    funext i
    simp [toRatVec, ← hw i]
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, toRatVec_zero] at hwq
    have hp0 : p = 0 := by
      have := congrArg (fun x => (N : ℚ)⁻¹ • x) hwq
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hNq)] using this.symm
    rw [hp0] at hpp
    apply hCq
    have h2 : (2 : ℚ) • toRatVec C = 0 := by
      rw [← hpp]
      funext i
      simp [projRat]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  set v := primitivePart w with hvdef
  have hGpos : (0 : ℚ) < ((Finset.univ.gcd w : ℤ) : ℚ) := by
    exact_mod_cast gcd_pos_of_ne_zero hw0
  set G : ℚ := ((Finset.univ.gcd w : ℤ) : ℚ) with hG
  have hv : toRatVec v = (G⁻¹ * N) • p := by
    have h1 := toRatVec_eq_gcd_smul_primitivePart w
    rw [hwq] at h1
    rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hGpos), one_smul]
  have hπv : toRatVec (projInt v) = (G⁻¹ * N * 2) • toRatVec C := by
    rw [toRatVec_projInt, hv, hprojSmul, hpp, smul_smul]
  have hcpos : (0 : ℚ) < G⁻¹ * N * 2 := by positivity
  have hπv0 : projInt v ≠ 0 := by
    intro h0
    rw [h0, toRatVec_zero] at hπv
    exact hCq ((smul_eq_zero.mp hπv.symm).resolve_left (ne_of_gt hcpos))
  have hHpos : (0 : ℚ) < ((Finset.univ.gcd (projInt v) : ℤ) : ℚ) := by
    exact_mod_cast gcd_pos_of_ne_zero hπv0
  set H : ℚ := ((Finset.univ.gcd (projInt v) : ℤ) : ℚ) with hH
  have hCeq : toRatVec C = ((G⁻¹ * N * 2)⁻¹ * H) • toRatVec (primitivePart (projInt v)) := by
    rw [mul_smul, ← toRatVec_eq_gcd_smul_primitivePart, hπv, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hcpos), one_smul]
  have hepos : (0 : ℚ) < (G⁻¹ * N * 2)⁻¹ * H := by positivity
  refine ⟨v, ?_, ?_, (G⁻¹ * N * 2)⁻¹ * H, ?_, hCeq⟩
  · exact isPrimitive_primitivePart hw0
  · refine ⟨fun u => G⁻¹ * N * (d u / g u), ?_, ?_⟩
    · intro u hu
      have := hdpos u hu
      have := hgpos u hu
      positivity
    · rw [hv, hp, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [smul_smul]
  · exact one_le_of_isPrimitive (isPrimitive_primitivePart hπv0) hepos hCeq

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
