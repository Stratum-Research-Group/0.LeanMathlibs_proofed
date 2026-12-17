import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecComap
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem prod_zpow_eq_zpow_sum {x : K'} (hx : x ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ t ∈ s, x ^ e t = x ^ (∑ t ∈ s, e t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem prod_pow_eq_algHom_mul_pow (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (a : ι → ℕ) :
    ∏ t, h t ^ a t = i (∏ t, η t ^ a t) * μ ^ (∑ t, (a t : ℤ) * d t) := by
  simp_rw [hh, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  congr 1
  rw [← prod_zpow_eq_zpow_sum hμ]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

def normalizedPower (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (t : ι) : K' := h t ^ M * u ^ (-d t)

def weightGenerators (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (l : ℤ) : Set K' :=
  {x | ∃ r : ι → ℕ, (∀ t, r t < M) ∧ (M : ℤ) ∣ l - ∑ t, (r t : ℤ) * d t ∧
    x = u ^ ((l - ∑ t, (r t : ℤ) * d t) / M) * ∏ t, h t ^ r t}

theorem weightGenerators_finite (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (l : ℤ) : (weightGenerators h d u M l).Finite := by
  classical
  refine (Set.finite_range fun r : ι → Fin M =>
    u ^ ((l - ∑ t, ((r t : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (r t : ℕ)).subset ?_
  rintro x ⟨r, hr, -, rfl⟩
  exact ⟨fun t => ⟨r t, hr t⟩, rfl⟩

theorem prod_pow_eq_prod_normalizedPower_mul {h : ι → K'} {d : ι → ℤ} {u : K'} (hu0 : u ≠ 0) {M : ℕ} (hM : 0 < M) (α : ι → ℕ) (l : ℤ)
    (hw : ∑ t, (α t : ℤ) * d t = l) :
    (M : ℤ) ∣ l - ∑ t, ((α t % M : ℕ) : ℤ) * d t ∧
    ∏ t, h t ^ α t = (∏ t, normalizedPower h d u M t ^ (α t / M)) *
      (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M)) := by
  have key : l - ∑ t, ((α t % M : ℕ) : ℤ) * d t = M * ∑ t, ((α t / M : ℕ) : ℤ) * d t := by
    rw [← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ((α t : ℕ) : ℤ) = M * ((α t / M : ℕ) : ℤ) + ((α t % M : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (α t) M).symm
    rw [h1]; ring
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨⟨_, key⟩, ?_⟩
  rw [key, Int.mul_ediv_cancel_left _ hM']
  have ht : ∀ t, h t ^ α t = normalizedPower h d u M t ^ (α t / M) * u ^ (((α t / M : ℕ) : ℤ) * d t) *
      h t ^ (α t % M) := by
    intro t
    have e1 : normalizedPower h d u M t * u ^ d t = h t ^ M := by
      rw [normalizedPower, mul_assoc, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [← Nat.div_add_mod (α t) M]
    rw [pow_add, pow_mul, ← e1, mul_pow, ← zpow_natCast (u ^ d t), ← zpow_mul, mul_comm (d t)]
  simp_rw [ht, Finset.prod_mul_distrib]
  rw [prod_zpow_eq_zpow_sum hu0]
  ring

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WeightGenerators
