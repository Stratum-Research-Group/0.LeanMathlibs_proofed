import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PartialInverse
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {L : IntermediateField k Ω}

theorem aeval_le_one_of_coeff_le_one {ι : Type} (t : ι → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (p : MvPolynomial ι k) (hp : ∀ d, w (algebraMap k Ω (p.coeff d)) ≤ 1) : w (aeval t p) ≤ 1 := by
  rw [aeval_def, eval₂_eq]
  refine w.map_sum_le fun d _ => ?_
  rw [map_mul, map_prod]
  exact mul_le_one' (hp d) (Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (ht i) _)

theorem aeval_lt_one_of_coeff_lt_one {ι : Type} (t : ι → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (p : MvPolynomial ι k) (hp : ∀ d, w (algebraMap k Ω (p.coeff d)) < 1) : w (aeval t p) < 1 := by
  rw [aeval_def, eval₂_eq]
  refine w.map_sum_lt one_ne_zero fun d _ => ?_
  rw [map_mul, map_prod]
  exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (hp d)
    (Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (ht i) _)

theorem restrictValuation_apply (z : L) : restrictValuation w L z = w (z : Ω) := rfl

theorem exists_pow_eq_mul_prod_pow_of_valuesMulIndependent {r : ℕ} (hA : BddAbove {m | ∃ x : Fin m → L, ValuesMulIndependent k (restrictValuation w L) x})
    (hr : r = rationalRank k (restrictValuation w L)) (x : Fin r → Ω) (hxL : ∀ i, x i ∈ L) (hx : ValuesMulIndependent k w x)
    (z : Ω) (hzL : z ∈ L) (hz : z ≠ 0) :
    ∃ (n : ℕ) (γ : k) (a : Fin r → ℤ), 0 < n ∧ γ ≠ 0 ∧ w z ^ n = w (algebraMap k Ω γ) * ∏ i, w (x i) ^ a i := by
  by_contra hne0
  have hne : ∀ (n : ℕ) (γ : k) (a : Fin r → ℤ), 0 < n → γ ≠ 0 →
      w z ^ n = w (algebraMap k Ω γ) * ∏ i, w (x i) ^ a i → False :=
    fun n γ a h1 h2 h3 => hne0 ⟨n, γ, a, h1, h2, h3⟩
  let y : Fin (r + 1) → L := Fin.snoc (fun i => (⟨x i, hxL i⟩ : L)) ⟨z, hzL⟩
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => by simpa using hx.1 i
  have hzw : w z ≠ 0 := by simpa using hz
  have hy : ValuesMulIndependent k (restrictValuation w L) y := by
    refine ⟨fun i => ?_, fun a γ hγ ha0 => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [y, Fin.snoc_last]; intro h; exact hz (congrArg Subtype.val h)
      · simp only [y, Fin.snoc_castSucc]; intro h; exact hx.1 j (congrArg Subtype.val h)
    · have ha : ∏ i, w ((y i : L) : Ω) ^ a i = w (algebraMap k Ω γ) := ha0
      rw [Fin.prod_univ_castSucc] at ha
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last] at ha
      set Q := ∏ i : Fin r, w (x i) ^ a (Fin.castSucc i) with hQ
      have hQ0 : Q ≠ 0 := by
        rw [hQ, Finset.prod_ne_zero_iff]; intro i _; exact zpow_ne_zero _ (hxw i)
      rcases lt_trichotomy (a (Fin.last r)) 0 with hm | hm | hm
      · exfalso
        have e1 : w z ^ (-(a (Fin.last r))) = w (algebraMap k Ω γ⁻¹) * Q := by
          rw [zpow_neg, map_inv₀, map_inv₀, ← ha, mul_inv, mul_comm Q⁻¹, mul_assoc, inv_mul_cancel₀ hQ0, mul_one]
        have e2 : w z ^ (-(a (Fin.last r))).toNat = w (algebraMap k Ω γ⁻¹) * ∏ i, w (x i) ^ a (Fin.castSucc i) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), e1]
        exact hne _ _ _ (by omega) (inv_ne_zero hγ) e2
      · have hQ1 : Q = w (algebraMap k Ω γ) := by rw [hm, zpow_zero, mul_one] at ha; exact ha
        have h0 := hx.2 _ γ hγ hQ1
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hm
        · exact congrFun h0 j
      · exfalso
        have e1 : w z ^ (a (Fin.last r)) = w (algebraMap k Ω γ) * ∏ i, w (x i) ^ (-(a (Fin.castSucc i))) := by
          simp only [zpow_neg, Finset.prod_inv_distrib]
          rw [← hQ, ← ha, mul_comm Q, mul_assoc, mul_inv_cancel₀ hQ0, mul_one]
        have e2 : w z ^ (a (Fin.last r)).toNat = w (algebraMap k Ω γ) * ∏ i, w (x i) ^ (-(a (Fin.castSucc i))) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), e1]
        exact hne _ _ _ (by omega) hγ e2
  have : r + 1 ≤ rationalRank k (restrictValuation w L) := le_csSup hA ⟨y, hy⟩
  omega

theorem exists_aeval_lt_one_of_residuesAlgebraicIndependent {s : ℕ} (hA : BddAbove {m | ∃ W : Fin m → L, ResiduesAlgebraicIndependent k (restrictValuation w L) W})
    (hs : s = residueTrdeg k (restrictValuation w L)) (W : Fin s → Ω) (hWL : ∀ i, W i ∈ L) (hW1 : ∀ i, w (W i) ≤ 1)
    (z : Ω) (hzL : z ∈ L) (hz1 : w z ≤ 1) :
    ∃ p : MvPolynomial (Fin (s + 1)) k, (∀ d, w (algebraMap k Ω (p.coeff d)) ≤ 1) ∧
      (∃ d, w (algebraMap k Ω (p.coeff d)) = 1) ∧ w (aeval (Fin.cons z W : Fin (s + 1) → Ω) p) < 1 := by
  by_contra hne
  let Y : Fin (s + 1) → L := Fin.cons (⟨z, hzL⟩ : L) (fun i => (⟨W i, hWL i⟩ : L))
  have hY : (fun i => ((Y i : L) : Ω)) = (Fin.cons z W : Fin (s + 1) → Ω) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Y]
  have hResiduesAlgIndep : ResiduesAlgebraicIndependent k (restrictValuation w L) Y := by
    intro p hp1 hp2
    rw [restrictValuation_apply]
    have : ((aeval Y p : L) : Ω) = aeval (fun i => ((Y i : L) : Ω)) p := by
      have := MvPolynomial.comp_aeval_apply (f := Y) (L.val) p
      simpa using this.symm
    rw [this, hY]
    refine le_antisymm (aeval_le_one_of_coeff_le_one _ (fun i => ?_) p hp1) (not_lt.1 fun h3 => hne ⟨p, hp1, hp2, h3⟩)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hz1
    · simpa using hW1 j
  have : s + 1 ≤ residueTrdeg k (restrictValuation w L) := le_csSup hA ⟨Y, hResiduesAlgIndep⟩
  omega
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
