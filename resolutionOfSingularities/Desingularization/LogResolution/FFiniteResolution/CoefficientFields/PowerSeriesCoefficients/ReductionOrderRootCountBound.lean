import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.LinkedStepRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.NonarchimedeanRouche
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ReductionOrder
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

set_option maxHeartbeats 1600000 in
theorem X_sub_one_pow_mul_dvd_of_choose_sum_eq_zero {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (c : ℕ → κ) (J j0 m k T : ℕ) (s : ℤ)
    (hm : 1 ≤ m) (hT : (J : ℤ) + |s| < T) (hdom : ∀ j ≤ J, c j ≠ 0 → ∃ t : ℕ, (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s))
    (hk : ∀ i < k, ∑ t ∈ Finset.range T, (t.choose i : κ) *
      ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s)), c j = 0) :
    (X - C 1) ^ (k * p) ∣ ∑ j ∈ Finset.range (J + 1), C (c j) * X ^ j := by
  classical
  have hp := (Fact.out : p.Prime)
  set e := p ^ m with he
  have he1 : (1 : ℤ) ≤ e := by exact_mod_cast Nat.one_le_pow _ _ hp.pos
  let d : ℕ → κ := fun t => ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + e * ((t : ℤ) - s)), c j
  let R : κ[X] := ∑ t ∈ Finset.range T, C (d t) * X ^ t
  have hR : (X - C 1) ^ k ∣ R := by
    rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    intro i hi
    rw [← hk i hi, Polynomial.sum_comp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul, mul_comm]
  have h1 : (X - C 1 : κ[X]) ^ (k * p) ∣ expand κ e R := by
    let E := (expand κ e).toRingHom
    have hexpand : E (X - C 1) = (X - C 1 : κ[X]) ^ e := by
      rw [E.map_sub]
      change expand κ e X - expand κ e (C 1) = _
      rw [expand_X, expand_C, C_1, he, sub_pow_char_pow, one_pow]
    have hpe : p ≤ e := Nat.le_self_pow (by omega : m ≠ 0) p
    have hdiv : (X - C 1 : κ[X]) ^ (k * p) ∣ E ((X - C 1) ^ k) := by
      rw [map_pow, hexpand, ← pow_mul, Nat.mul_comm e k]
      exact pow_dvd_pow _ (Nat.mul_le_mul_left k hpe)
    obtain ⟨Q, hQ⟩ := hR
    refine hdiv.trans ⟨E Q, ?_⟩
    change E R = _
    exact (congrArg E hQ).trans (map_mul E _ _)
  let a : ℕ := (-((j0 : ℤ) - e * s)).toNat
  let b : ℕ := ((j0 : ℤ) - e * s).toNat
  have hab : (b : ℤ) - a = j0 - e * s := Int.toNat_sub_toNat_neg _
  have key : X ^ a * ∑ j ∈ Finset.range (J + 1), C (c j) * X ^ j = X ^ b * expand κ e R := by
    have e1 : X ^ b * expand κ e R = ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range (J + 1),
        if (j : ℤ) = j0 + e * ((t : ℤ) - s) then X ^ a * (C (c j) * X ^ j) else 0 := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, expand_C, map_pow, expand_X, ← Finset.sum_filter, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := (Finset.mem_filter.1 hj).2
      have : b + e * t = a + j := by
        have : (b : ℤ) + e * t = a + j := by rw [h]; linarith
        exact_mod_cast this
      rw [← pow_mul, mul_left_comm, ← pow_add, this, pow_add]; ring
    rw [e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases h0 : c j = 0
    · simp [h0]
    obtain ⟨t, ht⟩ := hdom j hjJ h0
    have htT : t < T := by
      have h2 : (t : ℤ) - s ≤ J := by
        by_contra h
        have h3 : (J : ℤ) < t - s := not_le.1 h
        have h4 : (t : ℤ) - s ≤ e * (t - s) := le_mul_of_one_le_left (by omega) he1
        omega
      have := le_abs_self s
      omega
    rw [Finset.sum_eq_single t, if_pos ht]
    · intro t' _ hne
      refine if_neg fun h => hne ?_
      have : (e : ℤ) * ((t' : ℤ) - s) = e * ((t : ℤ) - s) := by linarith
      have := mul_left_cancel₀ (by omega) this
      omega
    · exact fun h => absurd (Finset.mem_range.2 htT) h
  have hcop : IsCoprime ((X - C 1 : κ[X]) ^ (k * p)) (X ^ a) := by
    have := (isCoprime_X_sub_C_of_isUnit_sub (R := κ) (a := 1) (b := 0) (by simp)).pow (m := k * p) (n := a)
    simpa using this
  exact hcop.dvd_of_dvd_mul_left (key ▸ h1.mul_left _)

theorem mul_le_rootCountInDisc_of_choose_sum_lt {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (w : Valuation Ω ℝ≥0)
    (hΩ : ThickLocalUniformization.IsCompleteValuation w) (psc D : ℕ → Ω) (u ψ : Ω) (J j0 m k : ℕ) (s : ℤ) (hm : 1 ≤ m) (hu : u ≠ 0)
    (hj0 : j0 ≤ J) (h0 : psc j0 ≠ 0) (hsum : ValuationHasSum w D ψ)
    (hle : ∀ j, j ≤ J → w (psc j * u ^ j) ≤ w (psc j0 * u ^ j0))
    (hdom : ∀ j, j ≤ J → w (psc j * u ^ j) = w (psc j0 * u ^ j0) → ∃ t : ℕ, (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s))
    (hD : ∀ t : ℕ, w (D t - ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s)),
      psc j * u ^ j) < w (psc j0 * u ^ j0))
    (hk : ∀ i < k, ∀ b : Ω, ValuationHasSum w (fun t => ((t.choose i : ℕ) : Ω) * D t) b → w b < w (psc j0 * u ^ j0)) :
    k * p ≤ RootCount.rootCountInDisc w psc J u := by
  classical
  set μ := psc j0 * u ^ j0 with hμ
  have hμ0 : μ ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ hu)
  have hwμ : 0 < w μ := pos_iff_ne_zero.2 ((map_ne_zero w).2 hμ0)
  let O := w.valuationSubring
  let ρ := IsLocalRing.residue O
  haveI : CharP (IsLocalRing.ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast ρ, show ((p : ℕ) : O) = 0 from Subtype.ext (CharP.cast_eq_zero Ω p), map_zero])
  have hρ : ∀ x : O, ρ x = 0 ↔ w ((x : Ω) * μ) < w μ := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, map_mul, mul_lt_iff_lt_one_left hwμ]
  have hO : ∀ x : O, w ((x : Ω) * μ) ≤ w μ := fun x => by
    rw [map_mul]; exact mul_le_of_le_one_left' x.2
  let c : ℕ → O := fun j => if h : j ≤ J then ⟨psc j * u ^ j / μ, by
    show w _ ≤ 1
    rw [map_div₀]; exact div_le_one_of_le₀ (hle j h) zero_le'⟩ else 0
  have hc : ∀ j ≤ J, (c j : Ω) * μ = psc j * u ^ j := fun j h => by
    simp only [c, dif_pos h]; exact div_mul_cancel₀ _ hμ0
  have hnat : ∀ n : ℕ, w (n : Ω) ≤ 1 := fun n => (n : O).2
  have hD0 : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ j, N ≤ j → w (D j) < ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hsum ε hε
    refine ⟨N, fun j hj => ?_⟩
    have := w.map_sub_lt (hN j hj) (hN (j + 1) (by omega))
    rwa [Finset.sum_range_succ, show ψ - ∑ x ∈ Finset.range j, D x - (ψ - (∑ x ∈ Finset.range j, D x + D j)) = D j by ring]
      at this
  have hb : ∀ i, ∃ N, i < k → ∀ M, N ≤ M → w (∑ t ∈ Finset.range M, ((t.choose i : ℕ) : Ω) * D t) < w μ := fun i => by
    obtain ⟨b, hb⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hΩ (a := fun t => ((t.choose i : ℕ) : Ω) * D t) fun ε hε => by
      obtain ⟨N, hN⟩ := hD0 ε hε
      exact ⟨N, fun j hj => by rw [map_mul]; exact (mul_le_of_le_one_left' (hnat _)).trans_lt (hN j hj)⟩
    obtain ⟨N, hN⟩ := hb _ hwμ
    refine ⟨N, fun hi M hM => ?_⟩
    have := w.map_sub_lt (hk i hi b hb) (hN M hM)
    rwa [sub_sub_cancel] at this
  choose N hN using hb
  let T := (Finset.range k).sup N + (J + s.natAbs + 1)
  have hdvd := X_sub_one_pow_mul_dvd_of_choose_sum_eq_zero p (fun j => ρ (c j)) J j0 m k T s hm (by simp only [T]; rw [Int.abs_eq_natAbs]; omega)
    (fun j hj h => hdom j hj (by
      rw [← hc j hj]; exact le_antisymm (hO _) (not_lt.1 fun h' => h ((hρ _).2 h')))) (fun i hi => by
      have e : ∑ t ∈ Finset.range T, (t.choose i : IsLocalRing.ResidueField O) *
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s)), ρ (c j) =
          ρ (∑ t ∈ Finset.range T, (t.choose i : O) *
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s)), c j) := by
        simp only [map_sum, map_mul, map_natCast]
      rw [e, hρ]
      have e2 : ((∑ t ∈ Finset.range T, (t.choose i : O) *
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s)), c j : O) : Ω) * μ =
          ∑ t ∈ Finset.range T, ((t.choose i : ℕ) : Ω) * D t - ∑ t ∈ Finset.range T, ((t.choose i : ℕ) : Ω) * (D t -
          ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + (p ^ m : ℕ) * ((t : ℤ) - s)), psc j * u ^ j) := by
        rw [← Finset.sum_sub_distrib, ← O.coe_subtype, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, map_natCast, map_sum, mul_assoc, Finset.sum_mul, ← mul_sub, sub_sub_cancel]
        congr 1
        exact Finset.sum_congr rfl fun j hj => hc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
      rw [e2]
      refine w.map_sub_lt (hN i hi T ((Finset.le_sup (Finset.mem_range.2 hi)).trans (Nat.le_add_right _ _)))
        (w.map_sum_lt hwμ.ne' fun t _ => ?_)
      rw [map_mul]; exact (mul_le_of_le_one_left' (hnat _)).trans_lt (hD t))
  set Q := ∑ j ∈ Finset.range (J + 1), C (ρ (c j)) * X ^ j with hQ
  have hQ0 : Q ≠ 0 := fun h => by
    have h1 := congrArg (fun P => P.coeff j0) h
    simp only [hQ, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff, hj0, if_true, coeff_zero] at h1
    rw [hρ, hc j0 hj0] at h1
    exact lt_irrefl _ h1
  let τ : ℕ → O := fun i => ∑ j ∈ Finset.range (J + 1), (j.choose i : O) * c j
  have hτ : ∀ i, ρ (τ i) = (Q.comp (X + C 1)).coeff i := fun i => by
    rw [hQ, Polynomial.sum_comp, finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul, map_mul, map_natCast, mul_comm]
  have hτ' : ∀ i, w ((taylor u (∑ j ∈ Finset.range (J + 1), C (psc j) * X ^ j)).coeff i) * w u ^ i = w ((τ i : Ω) * μ) :=
    fun i => by
    rw [← map_pow, ← map_mul, taylor_apply, Polynomial.sum_comp, finsetSum_coeff, ← O.coe_subtype, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_X_add_C_pow, map_mul, map_natCast, mul_assoc (j.choose i : Ω),
      O.coe_subtype, hc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    rcases lt_or_ge j i with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]; ring
  have hQ1 : Q.comp (X + C 1) ≠ 0 := by rw [← taylor_apply]; exact (taylor_eq_zero _ _).not.2 hQ0
  set n := (Q.comp (X + C 1)).natTrailingDegree with hn
  have hn1 : w ((τ n : Ω) * μ) = w μ := le_antisymm (hO _) (not_lt.1 fun h => by
    rw [← hρ, hτ] at h; exact (trailingCoeff_nonzero_iff_nonzero.2 hQ1) h)
  rw [NonarchimedeanRouche.rootCountInDisc_eq w psc J u (pos_iff_ne_zero.2 ((map_ne_zero w).2 hu)) n (fun h => by
      have := hτ' n
      rw [h, coeff_zero, map_zero, zero_mul, hn1] at this
      exact hwμ.ne this)
    (fun i => by rw [hτ', hτ', hn1]; exact hO _)
    (fun i hi => by rw [hτ', hτ', hn1, ← hρ, hτ]; exact coeff_eq_zero_of_lt_natTrailingDegree hi),
    hn, ← rootMultiplicity_eq_natTrailingDegree]
  exact (le_rootMultiplicity_iff hQ0).2 hdvd

theorem reductionOrderRootCountBound (p : ℕ) [Fact p.Prime] : ReductionOrderRootCountBound.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ _ _ _ σ j a rc hH S1 Ψζ psc J j0 s hL k hk
  obtain ⟨-, hP, -, -, hs, h1, h2, h3, -⟩ := hL
  obtain ⟨-, -, -, -, -, -, -, hne, ⟨m, he, hm⟩, -⟩ := hH.2.2.1.1
  rw [he] at h2 h3
  exact mul_le_rootCountInDisc_of_choose_sum_lt p w hΩ psc _ _ ψ J j0 m k s hm (fun h => hne 0 (zero_mem _) (by rw [h])) hP.1 hP.2.2.2.1 hs h1 h2 h3 hk
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ReductionOrder
