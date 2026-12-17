import Desingularization.WeakFactorization.Fans.Cobordism.CoordinateSums
import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem sum_ite_mem_smul_toRatVec {d : ℕ} (σ σ₀ : Finset (Fin d → ℤ)) (e : (Fin d → ℤ) → ℚ) :
    ∑ v ∈ σ, (if v ∈ σ₀ then e v else 0) • toRatVec v = ∑ v ∈ σ ∩ σ₀, e v • toRatVec v := by
  simp only [ite_smul, zero_smul]
  exact Finset.sum_ite_mem σ σ₀ (fun v => e v • toRatVec v)

private theorem coordinateSum_eq_of_mem {m : ℕ} {Δ₀ : RegularFan m} {σ₀ τ : Finset (Fin m → ℤ)}
    (hσ₀ : σ₀ ∈ Δ₀.cones) (hτ : τ ∈ Δ₀.cones) (L : (Fin m → ℚ) →ₗ[ℚ] ℚ)
    (hL : ∀ v ∈ σ₀, L (toRatVec v) = 1) {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀)
    (c : (Fin m → ℤ) → ℚ) (hc : (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ τ, c v • toRatVec v) :
    ∑ v ∈ τ, c v = L x := by
  have hxτ : x ∈ rationalCone τ := mem_cone_iff.2 ⟨c, hc.1, hc.2⟩
  have hint : x ∈ rationalCone (τ ∩ σ₀) := by
    rw [← Δ₀.cone_inter τ hτ σ₀ hσ₀]
    exact ⟨hxτ, hx⟩
  obtain ⟨c', -, hc'⟩ := mem_cone_iff.1 hint
  have heq : ∑ v ∈ τ, c v • toRatVec v = ∑ v ∈ τ, (if v ∈ σ₀ then c' v else 0) • toRatVec v := by
    rw [sum_ite_mem_smul_toRatVec, ← hc', ← hc.2]
  have hcoef := coeffs_eq_of_linearIndependent (linearIndependent_of_mem_cones hτ) heq
  rw [Finset.sum_congr rfl hcoef, Finset.sum_ite_mem, hc', map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, hL v (Finset.mem_inter.1 hv).2, smul_eq_mul, mul_one]

theorem coordinateSumLinear : CoordinateSumLinear := by
  intro m Δ₀ σ₀ hσ₀
  obtain ⟨L, hL1, -⟩ := exists_coordinateSum_functional hσ₀
  refine ⟨L, fun x hx => ?_, hL1⟩
  have h : ∃ σ ∈ Δ₀.cones, x ∈ rationalCone σ := ⟨σ₀, hσ₀, hx⟩
  unfold coordinateSum
  rw [dif_pos h]
  exact coordinateSum_eq_of_mem hσ₀ h.choose_spec.1 L hL1 hx _ h.choose_spec.2.choose_spec

theorem supportDenominator_pos {m : ℕ} (Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : 0 < supportDenominator Δ' ψ := by
  unfold supportDenominator
  exact Finset.prod_pos fun w _ => Nat.pos_of_ne_zero (Rat.den_nz _)

theorem exists_int_supportDenominator_mul {m : ℕ} (Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) {w : Fin m → ℤ} (hw : w ∈ rays Δ') :
    ∃ k : ℤ, (supportDenominator Δ' ψ : ℚ) * ψ (toRatVec w) = k := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun w => (ψ (toRatVec w)).den) hw
  have hk2 : supportDenominator Δ' ψ = (ψ (toRatVec w)).den * k := hk
  refine ⟨k * (ψ (toRatVec w)).num, ?_⟩
  rw [hk2]
  push_cast
  rw [mul_comm ((ψ (toRatVec w)).den : ℚ) (k : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem exists_int_heightBound {m : ℕ} (Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : ∃ k : ℤ, heightBound Δ' ψ = k := by
  choose k hk using fun w (hw : w ∈ rays Δ') => exists_int_supportDenominator_mul Δ' ψ hw
  refine ⟨1 + ∑ w ∈ (rays Δ').attach, |k w.1 w.2|, ?_⟩
  unfold heightBound
  push_cast
  rw [← Finset.sum_attach (rays Δ') (fun w => |(supportDenominator Δ' ψ : ℚ) * ψ (toRatVec w)|)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hk w.1 w.2]

theorem le_heightBound {m : ℕ} (Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) {w : Fin m → ℤ} (hw : w ∈ rays Δ') :
    1 + |(supportDenominator Δ' ψ : ℚ) * ψ (toRatVec w)| ≤ heightBound Δ' ψ := by
  unfold heightBound
  have h := Finset.single_le_sum (f := fun v => |(supportDenominator Δ' ψ : ℚ) * ψ (toRatVec v)|)
    (fun v _ => abs_nonneg _) hw
  linarith

theorem mem_rays_iff {m : ℕ} {Δ : RegularFan m} {w : Fin m → ℤ} : w ∈ rays Δ ↔ ∃ σ ∈ Δ.cones, w ∈ σ := by
  unfold rays
  simp only [Finset.mem_biUnion, id]

theorem exists_int_coordinateSum_ray {m : ℕ} (Δ₀ Δ' : RegularFan m) (hr : Δ'.IsRefinement Δ₀) {w : Fin m → ℤ} (hw : w ∈ rays Δ') :
    ∃ k : ℤ, 1 ≤ k ∧ coordinateSum Δ₀ (toRatVec w) = k := by
  obtain ⟨σ', hσ', hwσ'⟩ := mem_rays_iff.1 hw
  obtain ⟨σ, hσ, hsub⟩ := hr.2 σ' hσ'
  have hxσ : toRatVec w ∈ rationalCone σ := hsub (toRatVec_mem_cone hwσ')
  obtain ⟨L, hL, hL1⟩ := coordinateSumLinear Δ₀ σ hσ
  obtain ⟨b, B, hσb, hB, hB'⟩ := exists_basis_of_mem_cones hσ
  have hrepr := (mem_cone_iff_basis_repr b B hB hB' hσb (toRatVec w)).1 hxσ
  have hnn : ∀ i, 0 ≤ b.repr w i := fun i => by
    have h := hrepr.1 i
    rw [hB'] at h
    exact_mod_cast h
  refine ⟨∑ i, b.repr w i, ?_, ?_⟩
  · have hne : w ≠ 0 := by
      obtain ⟨b', hb'⟩ := Δ'.unimodular σ' hσ'
      obtain ⟨i, hi⟩ := hb' (Finset.mem_coe.2 hwσ')
      rw [← hi]
      exact b'.ne_zero i
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hsum0 : ∑ i, b.repr w i = 0 := le_antisymm (by omega) (Finset.sum_nonneg fun i _ => hnn i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum0
    have hrep0 : b.repr w = 0 := by
      ext i
      exact hall i (Finset.mem_univ i)
    exact hne (b.repr.injective (hrep0.trans (map_zero b.repr).symm))
  · rw [hL _ hxσ]
    conv_lhs => rw [← B.sum_repr (toRatVec w)]
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hB']
    by_cases hi : b i ∈ σ
    · rw [hB, hL1 _ hi, mul_one]
    · have h := hrepr.2 i hi
      rw [hB'] at h
      rw [h, zero_mul]

theorem upperHeightIntegralOnRays : UpperHeightIntegralOnRays := by
  intro m Δ₀ Δ' ψ hyp w hw
  obtain ⟨a, ha⟩ := exists_int_supportDenominator_mul Δ' ψ hw
  obtain ⟨H, hH⟩ := exists_int_heightBound Δ' ψ
  obtain ⟨k, hk1, hk⟩ := exists_int_coordinateSum_ray Δ₀ Δ' hyp.1 hw
  have hle := le_heightBound Δ' ψ hw
  have hval : upperHeight Δ₀ Δ' ψ (toRatVec w) = ((a + H * k : ℤ) : ℚ) := by
    unfold upperHeight
    rw [ha, hH, hk]
    push_cast
    ring
  have hfl : upperVertexHeight Δ₀ Δ' ψ w = a + H * k := by
    unfold upperVertexHeight
    rw [hval, Int.floor_intCast]
  refine ⟨by rw [hfl, hval], ?_⟩
  rw [hfl]
  rw [ha, hH] at hle
  have hle' : (1 : ℤ) + |a| ≤ H := by exact_mod_cast hle
  have hHk : H * 1 ≤ H * k := mul_le_mul_of_nonneg_left hk1 (by linarith [abs_nonneg a])
  linarith [neg_abs_le a]

theorem upperHeightConcave : UpperHeightConcave := by
  intro m Δ₀ Δ' ψ hyp σ₀ hσ₀ Q hQ hsub hcard
  obtain ⟨ℓ, hℓ⟩ := hyp.2 σ₀ hσ₀ Q hQ hsub hcard
  obtain ⟨L, hL, -⟩ := coordinateSumLinear Δ₀ σ₀ hσ₀
  have hD : (0 : ℚ) < supportDenominator Δ' ψ := by exact_mod_cast supportDenominator_pos Δ' ψ
  refine ⟨(supportDenominator Δ' ψ : ℚ) • ℓ + heightBound Δ' ψ • L, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hℓ x hx
  simp only [upperHeight, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hL x hx]
  refine ⟨by linarith [mul_le_mul_of_nonneg_left h1 hD.le], ?_⟩
  rw [add_left_inj, mul_right_inj' hD.ne']
  exact h2

end Desingularization.WeakFactorization.Fans.Cobordism
