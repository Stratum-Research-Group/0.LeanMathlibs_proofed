import Desingularization.LogResolution.UniformizationStates.FinitePBasis
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis

open Desingularization.LogResolution.ThickLocalUniformization

theorem ringExpChar_eq_of_charP_prime (p : ℕ) [hp : Fact p.Prime] (K : Type u) [Field K] [CharP K p] : ringExpChar K = p :=
  ringExpChar.eq K p

theorem isPBasis_char_of_isPBasis_ringExpChar (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {n : ℕ} {τ : Fin n → K}
    (h : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis τ) : IsPBasis p τ := by
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis at h
  rw [ringExpChar_eq_of_charP_prime p K] at h
  exact h

theorem map_pow_char_eq_zero (p : ℕ) [Fact p.Prime] {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP K p]
    (D : Derivation k K K) (a : K) : D (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp [CharP.cast_eq_zero]

theorem polynomialAction_transfer : Desingularization.LogResolution.AlgClosedValuedFields.PolynomialActionTransfer.{u} := by
  intro k K _ _ _ p _ _ v h
  obtain ⟨θ, Λ, hF, hT, n, τ, hτ, hpol⟩ := h
  exact ⟨θ.toRingHom, Λ, ⟨hF.pos, hF.const, hF.coeff_mul_pow_degree_lt, hF.grp, hF.exits⟩, hT, n, τ,
    isPBasis_char_of_isPBasis_ringExpChar p hτ, hpol⟩

theorem thick_of_finitePBasis : Desingularization.LogResolution.AlgClosedValuedFields.ThickOfFinitePBasis.{u} := by
  intro k K _ _ _ p hp _ v hfin hth D
  obtain ⟨n, t, ht⟩ := hfin
  have htp := isPBasis_char_of_isPBasis_ringExpChar p ht
  classical
  let ι := (Fin n → Fin p)
  let e := Fintype.equivFin ι
  let b : Fin (Fintype.card ι) → K := fun j => ∏ i, t i ^ ((e.symm j) i : ℕ)
  have hind : IsPIndependent p b := by
    intro a ha
    obtain ⟨a0, _, huniq⟩ := htp 0
    have hz : ∀ a' : ι → K, 0 = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a' I ^ p → a' = a0 :=
      fun a' h' => huniq a' h'
    have e1 := hz (fun I => a (e I)) (by
      rw [← ha, eq_comm]
      exact Fintype.sum_equiv e _ _ (fun I => by simp [b]))
    have e2 := hz 0 (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    intro i
    have := congrFun (e1.trans e2.symm) (e.symm i)
    simpa using this
  obtain ⟨c, hc, hcb⟩ := hth _ b hind
  refine ⟨(∑ j, v (D (b j))) * c⁻¹, fun g => ?_⟩
  obtain ⟨a, hga, -⟩ := htp g
  have hg : g = ∑ j, b j * (a (e.symm j)) ^ p := by
    rw [hga]
    exact Fintype.sum_equiv e _ _ (fun I => by simp [b])
  have hDg : D g = ∑ j, (a (e.symm j)) ^ p * D (b j) := by
    conv_lhs => rw [hg]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Derivation.leibniz, map_pow_char_eq_zero p D, smul_zero, zero_add, smul_eq_mul]
  rw [hDg]
  refine Valuation.map_sum_le v (fun j _ => ?_)
  have h1 := hcb (fun j => a (e.symm j)) j
  rw [← hg] at h1
  rw [map_mul, map_pow]
  have hle : v (D (b j)) ≤ ∑ j, v (D (b j)) :=
    Finset.single_le_sum (f := fun j => v (D (b j))) (fun _ _ => zero_le) (Finset.mem_univ j)
  calc v (a (e.symm j)) ^ p * v (D (b j)) ≤ (c⁻¹ * v g) * (∑ j, v (D (b j))) := by
        gcongr
        rw [le_inv_mul_iff₀ hc]
        simpa using h1
    _ = (∑ j, v (D (b j))) * c⁻¹ * v g := by ring

theorem thickOfFinitePBasis : Desingularization.LogResolution.AlgClosedValuedFields.ThickOfFinitePBasis.{u} := thick_of_finitePBasis

theorem polynomialActionTransfer : Desingularization.LogResolution.AlgClosedValuedFields.PolynomialActionTransfer.{u} := polynomialAction_transfer

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis
