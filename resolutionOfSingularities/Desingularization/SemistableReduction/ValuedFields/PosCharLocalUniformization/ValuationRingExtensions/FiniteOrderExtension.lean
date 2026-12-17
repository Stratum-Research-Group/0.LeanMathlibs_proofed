import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ValuationCompatible
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem zpow_prod_eq {r : ℕ} (X : Fin r → ℝ≥0) (hX : ∀ i, X i ≠ 0) (u v : Fin r → ℤ) (g1 g2 : ℝ≥0)
    (hg1 : g1 ≠ 0) (h : (∏ i, X i ^ u i) * g1 = (∏ i, X i ^ v i) * g2) :
    ∏ i, X i ^ (u - v) i = g2 / g1 := by
  have hv : ∏ i, X i ^ v i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hX i)
  have e : ∏ i, X i ^ (u - v) i = (∏ i, X i ^ u i) / ∏ i, X i ^ v i := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.sub_apply, zpow_sub₀ (hX i)]
  rw [e, div_eq_div_iff hv hg1, h, mul_comm]

theorem prod_pow_mul_zpow {r N : ℕ} (X : Fin r → ℝ≥0) (hX : ∀ i, X i ≠ 0) (a : Fin r → ℕ)
    (b : Fin r → ℤ) : (∏ i, X i ^ a i) * ∏ i, (X i ^ N) ^ b i =
      ∏ i, X i ^ ((a i : ℤ) + N * b i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_add₀ (hX i), zpow_mul, zpow_natCast, zpow_natCast]

theorem extension_of_finiteOrder (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hv : ValuationCompatible p w C) (hn : NormalizationCompatible p w C) : IntegerRingCompatible p w C := by
  classical
  intro hp hS r s N x W θ x' θ' F F' hsh hT hF hF' c hc
  have hnorm := hn hp hS r s N x W θ x' θ' F F' hsh hT hF hF'
  have hval := hv hp hS r s x W θ F hsh hF
  have hx'0 : ∀ i, x' i ≠ 0 := hT.2.2.2.1.1.1
  have hX : ∀ i, w (x' i) ≠ 0 := fun i => (w.ne_zero_iff).2 (hx'0 i)
  have hθ1 : ∀ j : Fin (minpoly F θ').natDegree, w (θ' ^ (j : ℕ)) = 1 := by
    intro j
    have h := hnorm (Pi.single j 1) (fun k => by
      by_cases hk : k = j
      · subst hk; rw [Pi.single_eq_same]; exact F.one_mem
      · rw [Pi.single_eq_of_ne hk]; exact F.zero_mem)
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul])
      (by simp), Pi.single_eq_same, one_mul] at h
    rw [h]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      by_cases hk : k = j
      · subst hk; rw [Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hk, map_zero]; exact zero_le
    · have := Finset.le_sup (f := fun k => w ((Pi.single j (1 : Ω) : Fin (minpoly F θ').natDegree → Ω) k)) (Finset.mem_univ j)
      simpa using this
  set g : (Fin r → Fin N) → Ω := fun α => ∑ j, c (α, j) * θ' ^ (j : ℕ) with hgdef
  have hsum : ∑ i, c i * (uniformizerMonomial x' i.1 * θ' ^ (i.2 : ℕ)) = ∑ α, uniformizerMonomial x' α * g α := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hgdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hg : ∀ α, w (g α) = Finset.univ.sup fun j => w (c (α, j)) := fun α =>
    hnorm (fun j => c (α, j)) (fun j => hc _)
  have htm : ∀ α : Fin r → Fin N, w (uniformizerMonomial x' α) = ∏ i, w (x' i) ^ (α i : ℕ) := fun α => by
    simp [uniformizerMonomial, map_prod, map_pow]
  have hgv : ∀ α, g α ≠ 0 → ∃ (γ : C) (β : Fin r → ℤ), γ ≠ 0 ∧
      w (g α) = w (γ : Ω) * ∏ i, (w (x' i) ^ N) ^ β i := by
    intro α hα
    have hne : (Finset.univ : Finset (Fin (minpoly F θ').natDegree)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hα (by rw [hgdef]; simp only; rw [h, Finset.sum_empty])
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun j => w (c (α, j))
    have hc0 : c (α, j0) ≠ 0 := by
      intro h0
      apply hα
      apply (w.zero_iff).1
      rw [hg, hj0, h0, map_zero]
    obtain ⟨γ, β, hγ, hw⟩ := hval _ (hc _) hc0
    refine ⟨γ, β, hγ, ?_⟩
    rw [hg, hj0, hw]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← map_pow, hT.2.2.1 i]
  have hd : ∀ α β, uniformizerMonomial x' α * g α ≠ 0 → uniformizerMonomial x' β * g β ≠ 0 →
      w (uniformizerMonomial x' α * g α) = w (uniformizerMonomial x' β * g β) → α = β := by
    intro α β hα hβ he
    obtain ⟨γα, bα, hγα, hwα⟩ := hgv α (right_ne_zero_of_mul hα)
    obtain ⟨γβ, bβ, hγβ, hwβ⟩ := hgv β (right_ne_zero_of_mul hβ)
    rw [map_mul, map_mul, htm, htm, hwα, hwβ, mul_left_comm, mul_left_comm (∏ i, w (x' i) ^ (β i : ℕ)),
      prod_pow_mul_zpow _ hX, prod_pow_mul_zpow _ hX] at he
    have hγα' : w (γα : Ω) ≠ 0 := (w.ne_zero_iff).2 (by exact_mod_cast hγα)
    have he' : (∏ i, w (x' i) ^ ((α i : ℤ) + N * bα i)) * w (γα : Ω) =
        (∏ i, w (x' i) ^ ((β i : ℤ) + N * bβ i)) * w (γβ : Ω) := by
      rw [mul_comm, he, mul_comm]
    have hz := zpow_prod_eq _ hX _ _ _ _ hγα' he'
    have h0 := hT.2.2.2.1.1.2 _ (γβ / γα) (div_ne_zero hγβ hγα) (by
      rw [hz, Subfield.coe_div, map_div₀])
    funext i
    apply Fin.ext
    have hi := congrFun h0 i
    simp only [Pi.sub_apply, Pi.zero_apply] at hi
    have hαi := (α i).2
    have hβi := (β i).2
    have hN : 0 < N := hT.1
    by_contra hne
    rcases lt_trichotomy (bβ i - bα i) 0 with hl | hl | hl
    · nlinarith
    · have : ((α i : ℕ) : ℤ) = (β i : ℕ) := by nlinarith
      exact hne (by exact_mod_cast this)
    · nlinarith
  rw [hsum, valuation_sum_eq_sup_of_distinct _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun α _ => ?_
    rw [map_mul, hg]
    by_cases hne : (Finset.univ : Finset (Fin (minpoly F θ').natDegree)).Nonempty
    · obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun j => w (c (α, j))
      rw [hj0]
      refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun i => w (c i * (uniformizerMonomial x' i.1 * θ' ^ (i.2 : ℕ))))
        (Finset.mem_univ (α, j0)))
      simp only [map_mul, hθ1, mul_one]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sup_empty]
      simp
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨α, j⟩ := i
    refine le_trans ?_ (Finset.le_sup (f := fun α => w (uniformizerMonomial x' α * g α)) (Finset.mem_univ α))
    simp only [map_mul, hθ1, mul_one]
    rw [hg, mul_comm]
    gcongr
    exact Finset.le_sup (f := fun j => w (c (α, j))) (Finset.mem_univ j)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
