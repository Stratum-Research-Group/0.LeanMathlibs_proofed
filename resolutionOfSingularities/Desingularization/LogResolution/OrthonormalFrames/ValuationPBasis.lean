import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.ValuationPBasis

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {p : ℕ}

noncomputable def pMonomial {ι : Type} [Fintype ι] (w : ι → K) (I : ι → Fin p) : K := ∏ i, w i ^ (I i : ℕ)

def IsValuationPBasis (v : Valuation K ℝ≥0) (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → K) : Prop :=
  (∀ (A : (ι → Fin p) → K) J, v (pMonomial w J * A J ^ p) ≤ v (∑ I, pMonomial w I * A I ^ p)) ∧ (∀ i, w i ≠ 0) ∧
  ∀ g : K, g ≠ 0 → ∃ A : (ι → Fin p) → K, v (g - ∑ I, pMonomial w I * A I ^ p) < v g

theorem isValuationPBasis_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι) {w : ι → K} (h : IsValuationPBasis v p w) :
    IsValuationPBasis v p (fun i => w (σ i)) := by
  classical
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hmon : ∀ I : ι → Fin p, pMonomial (fun i => w (σ i)) (φ I) = pMonomial w I := by
    intro I
    simp only [pMonomial, hφ]
    exact Equiv.prod_comp σ (fun i => w i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → K, (∑ I', pMonomial (fun i => w (σ i)) I' * c I' ^ p) =
      ∑ I, pMonomial w I * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => pMonomial (fun i => w (σ i)) I' * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hmon]
  refine ⟨fun A' J' => ?_, fun i => h.2.1 _, fun g hg => ?_⟩
  · rw [hsum]
    have h1 := h.1 (fun I => A' (φ I)) (φ.symm J')
    simp only [Equiv.apply_symm_apply] at h1
    rw [← hmon (φ.symm J'), Equiv.apply_symm_apply] at h1
    exact h1
  · obtain ⟨A, hA⟩ := h.2.2 g hg
    refine ⟨fun I' => A (φ.symm I'), ?_⟩
    rw [hsum]
    simpa using hA

variable [hp : Fact p.Prime]

theorem valuation_sum_pMonomial_mul_pow_eq_of_isResiduePBasis {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → K} (hu : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p v u)
    (B : (ι → Fin p) → K) (I0 : ι → Fin p) (hI0 : ∀ I, v (B I) ≤ v (B I0)) :
    v (∑ I, pMonomial u I * B I ^ p) = v (B I0) ^ p := by
  classical
  obtain ⟨hu1, -, hu3⟩ := hu
  have hmon1 : ∀ I : ι → Fin p, v (pMonomial u I) = 1 := fun I => by
    simp [pMonomial, map_prod, map_pow, hu1]
  by_cases hB0 : B I0 = 0
  · have hall : ∀ I, B I = 0 := fun I => by
      have := hI0 I
      rw [hB0, map_zero] at this
      exact (map_eq_zero v).1 (le_antisymm this (by positivity))
    simp [hall, zero_pow hp.out.ne_zero]
  let C : (ι → Fin p) → K := fun I => B I / B I0
  have hC : ∀ I, B I = B I0 * C I := fun I => by simp [C, mul_div_cancel₀ _ hB0]
  have hCle : ∀ I, v (C I) ≤ 1 := fun I => by
    simp only [C, map_div₀]
    exact div_le_one_of_le₀ (hI0 I) (by positivity)
  have hsum : (∑ I, pMonomial u I * B I ^ p) = B I0 ^ p * ∑ I, pMonomial u I * C I ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hC I, mul_pow]; ring
  have hle : v (∑ I, pMonomial u I * C I ^ p) ≤ 1 := Valuation.map_sum_le v fun I _ => by
    rw [map_mul, map_pow, hmon1, one_mul]
    exact pow_le_one₀ (by positivity) (hCle I)
  have hge : 1 ≤ v (∑ I, pMonomial u I * C I ^ p) := by
    by_contra hlt
    push Not at hlt
    have := hu3 C hCle (by simpa [pMonomial, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.monomial] using hlt) I0
    simp [C, div_self hB0] at this
  rw [hsum, map_mul, map_pow, le_antisymm hle hge, mul_one]

theorem eq_of_valuation_monomial_mul_pow_eq {κ : Type} [Fintype κ] {x : κ → K} (hx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x) {β β' : κ → Fin p}
    {a a' : K} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : (∏ k, v (x k) ^ (β k : ℕ)) * v a ^ p = (∏ k, v (x k) ^ (β' k : ℕ)) * v a' ^ p) : β = β' := by
  classical
  obtain ⟨hx0, -, hx3⟩ := hx
  have hp0 := hp.out.pos
  let α : κ → Fin p := fun k => ⟨((β k : ℕ) + p - β' k) % p, Nat.mod_lt _ hp0⟩
  let ε : κ → ℕ := fun k => ((β k : ℕ) + p - β' k) / p
  have hαε : ∀ k, (β k : ℕ) + (p - β' k) = α k + p * ε k := fun k => by
    have h1 := (β' k).2
    have := Nat.mod_add_div ((β k : ℕ) + p - β' k) p
    simp only [α, ε]; omega
  let X : K := ∏ k, x k
  let Y : K := ∏ k, x k ^ ε k
  have hX : X ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx0 k
  have hY : Y ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hx0 k)
  let z : K := (X * a') / (Y * a)
  have key : (∏ k, v (x k) ^ (α k : ℕ)) * (v Y * v a) ^ p = (v X * v a') ^ p := by
    have e1 : (∏ k, v (x k) ^ (β k : ℕ)) * (∏ k, v (x k) ^ (p - (β' k : ℕ))) =
        (∏ k, v (x k) ^ (α k : ℕ)) * v Y ^ p := by
      simp only [Y, map_prod, map_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_add, ← pow_mul]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hαε k, mul_comm (ε k) p]
    have e2 : (∏ k, v (x k) ^ (β' k : ℕ)) * (∏ k, v (x k) ^ (p - (β' k : ℕ))) = v X ^ p := by
      simp only [X, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_add]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1; have := (β' k).2; omega
    calc (∏ k, v (x k) ^ (α k : ℕ)) * (v Y * v a) ^ p
        = ((∏ k, v (x k) ^ (α k : ℕ)) * v Y ^ p) * v a ^ p := by ring
      _ = ((∏ k, v (x k) ^ (β k : ℕ)) * v a ^ p) * (∏ k, v (x k) ^ (p - (β' k : ℕ))) := by rw [← e1]; ring
      _ = ((∏ k, v (x k) ^ (β' k : ℕ)) * v a' ^ p) * (∏ k, v (x k) ^ (p - (β' k : ℕ))) := by rw [h]
      _ = (v X * v a') ^ p := by rw [mul_pow, ← e2]; ring
  have hYa : v Y * v a ≠ 0 := by simp [hY, ha]
  have hz : ∏ k, v (x k) ^ (α k : ℕ) = v z ^ p := by
    simp only [z, map_div₀, map_mul, div_pow]
    rw [eq_div_iff (pow_ne_zero _ hYa), key]
  have h0 := hx3 α z hz
  funext k
  have hk := congrFun h0 k
  have h1 : ((β k : ℕ) + p - β' k) % p = 0 := by simpa [α] using congrArg Fin.val hk
  have h2 := (β k).2
  have h3 := (β' k).2
  apply Fin.ext
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
  have hn : (β k : ℕ) + p - β' k < 2 * p := by omega
  have hn0 : 0 < (β k : ℕ) + p - β' k := by omega
  have hq2 : q < 2 := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left p hc
    omega
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    omega
  have hq1 : q = 1 := by omega
  rw [hq1, mul_one] at hq
  omega

theorem isValuationPBasis_sumElim {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {u : ι → K} {x : κ → K}
    (hu : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p v u) (hx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x) : IsValuationPBasis v p (Sum.elim u x) := by
  classical
  have hp0 := hp.out.ne_zero
  let e := Equiv.sumArrowEquivProdArrow ι κ (Fin p)
  have hmonS : ∀ I1 I2, pMonomial (Sum.elim u x) (e.symm (I1, I2)) = pMonomial u I1 * pMonomial x I2 := by
    intro I1 I2
    simp [pMonomial, Fintype.prod_sum_type, e]
  have hsumS : ∀ A : (ι ⊕ κ → Fin p) → K, (∑ I, pMonomial (Sum.elim u x) I * A I ^ p) =
      ∑ I2, pMonomial x I2 * ∑ I1, pMonomial u I1 * A (e.symm (I1, I2)) ^ p := by
    intro A
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun I2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I1 _ => ?_
    rw [hmonS]; ring
  have hu1 : ∀ I : ι → Fin p, v (pMonomial u I) = 1 := fun I => by
    simp [pMonomial, map_prod, map_pow, hu.1]
  have hvx : ∀ β : κ → Fin p, v (pMonomial x β) = ∏ k, v (x k) ^ (β k : ℕ) := fun β => by
    simp [pMonomial, map_prod, map_pow]
  refine ⟨fun A J => ?_, fun i => ?_, fun g hg => ?_⟩
  · let G : (κ → Fin p) → K := fun β => ∑ I1, pMonomial u I1 * A (e.symm (I1, β)) ^ p
    let T : (κ → Fin p) → K := fun β => pMonomial x β * G β
    have hG : ∀ β, ∃ I0 : ι → Fin p, v (G β) = v (A (e.symm (I0, β))) ^ p ∧
        ∀ I1, v (A (e.symm (I1, β))) ≤ v (A (e.symm (I0, β))) := by
      intro β
      obtain ⟨I0, -, hI0⟩ := Finset.univ.exists_max_image (fun I1 => v (A (e.symm (I1, β)))) Finset.univ_nonempty
      exact ⟨I0, valuation_sum_pMonomial_mul_pow_eq_of_isResiduePBasis hu (fun I1 => A (e.symm (I1, β))) I0 fun I1 => hI0 I1 (Finset.mem_univ _),
        fun I1 => hI0 I1 (Finset.mem_univ _)⟩
    have hT : ∀ β, v (T β) ≤ v (∑ β, T β) := by
      obtain ⟨βs, -, hmax⟩ := Finset.univ.exists_max_image (fun β => v (T β)) Finset.univ_nonempty
      by_cases h0 : v (T βs) = 0
      · intro β
        have := hmax β (Finset.mem_univ _)
        rw [h0] at this
        exact this.trans (by positivity)
      have hS : v (∑ β, T β) = v (T βs) := by
        refine Valuation.map_sum_eq_of_lt v (Finset.mem_univ _) fun β hβ => ?_
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hβ
        refine lt_of_le_of_ne (hmax β (Finset.mem_univ _)) fun heq => hβ.2 ?_
        obtain ⟨I0, hI0, -⟩ := hG β
        obtain ⟨I0', hI0', -⟩ := hG βs
        have hTv : ∀ β I0, v (G β) = v (A (e.symm (I0, β))) ^ p →
            v (T β) = (∏ k, v (x k) ^ (β k : ℕ)) * v (A (e.symm (I0, β))) ^ p := fun β I0 h => by
          simp only [T, map_mul, hvx, h]
        have ha : A (e.symm (I0, β)) ≠ 0 := by
          intro ha0
          rw [hTv β I0 hI0, ha0, map_zero, zero_pow hp0, mul_zero] at heq
          exact h0 heq.symm
        have ha' : A (e.symm (I0', βs)) ≠ 0 := by
          intro ha0
          apply h0
          rw [hTv βs I0' hI0', ha0, map_zero, zero_pow hp0, mul_zero]
        rw [hTv β I0 hI0, hTv βs I0' hI0'] at heq
        exact eq_of_valuation_monomial_mul_pow_eq hx ha ha' heq
      intro β
      rw [hS]
      exact hmax β (Finset.mem_univ _)
    have hJ : J = e.symm ((e J).1, (e J).2) := by simp
    obtain ⟨I0, hI0, hle⟩ := hG (e J).2
    calc v (pMonomial (Sum.elim u x) J * A J ^ p)
        = v (pMonomial x (e J).2) * v (A (e.symm ((e J).1, (e J).2))) ^ p := by
          conv_lhs => rw [hJ]
          rw [hmonS, map_mul, map_mul, map_pow, hu1, one_mul]
      _ ≤ v (pMonomial x (e J).2) * v (G (e J).2) := by
          rw [hI0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hle _) _) (by positivity)
      _ = v (T (e J).2) := by simp only [T, map_mul]
      _ ≤ v (∑ β, T β) := hT _
      _ = v (∑ I, pMonomial (Sum.elim u x) I * A I ^ p) := by rw [hsumS]
  · cases i with
    | inl i =>
      intro h
      have := hu.1 i
      simp only [Sum.elim_inl] at h
      rw [h, map_zero] at this
      exact zero_ne_one this
    | inr k => exact hx.1 k
  · obtain ⟨α, z, hz, hvg⟩ := hx.2.1 g hg
    let X : K := pMonomial x α
    have hX : X ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hx.1 k)
    have hXz : X * z ^ p ≠ 0 := mul_ne_zero hX (pow_ne_zero _ hz)
    let h : K := g / (X * z ^ p)
    have hvXz : v (X * z ^ p) = v g := by
      rw [map_mul, map_pow, hvg]
      simp [X, hvx]
    have hvh : v h = 1 := by
      simp only [h, map_div₀, hvXz]
      exact div_self ((map_ne_zero v).2 hg)
    obtain ⟨B, -, hB⟩ := hu.2.1 h hvh.le
    refine ⟨fun J => if (e J).2 = α then z * B (e J).1 else 0, ?_⟩
    rw [hsumS]
    have hinner : (∑ I2, pMonomial x I2 * ∑ I1, pMonomial u I1 *
        (if (e (e.symm (I1, I2))).2 = α then z * B (e (e.symm (I1, I2))).1 else 0) ^ p) =
        X * z ^ p * ∑ I, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.monomial p u I * B I ^ p := by
      rw [Finset.sum_eq_single α]
      · simp only [Equiv.apply_symm_apply, if_true, mul_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [X, pMonomial, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.monomial]
        ring
      · intro β _ hβ
        simp [hβ, zero_pow hp0]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [hinner]
    have hg' : g = X * z ^ p * h := by simp only [h]; field_simp
    have : g - X * z ^ p * ∑ I, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.monomial p u I * B I ^ p =
        X * z ^ p * (h - ∑ I, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.monomial p u I * B I ^ p) := by
      conv_lhs => rw [hg']
      ring
    rw [this, map_mul, hvXz]
    have hvg0 : 0 < v g := pos_iff_ne_zero.2 ((map_ne_zero v).2 hg)
    calc v g * v (h - ∑ I, Desingularization.LogResolution.FFiniteRings.GroundFieldChange.monomial p u I * B I ^ p) < v g * 1 := mul_lt_mul_of_pos_left hB hvg0
      _ = v g := mul_one _

end
end Desingularization.LogResolution.DeckTransformations.ValuationPBasis
