import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaurentMonomialNorm
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem secondChart_boundaryCoord_mem (j : Fin X.C₂.r) : X.C₂.x j ∈ K := mem_of_mem_ring X.C₂ (X.C₂.x_mem j).1

theorem norm_monomial_term_le_norm_sum (Z : LaterGaussExtension Y) (s : Finset (Fin (Z.m + 1) → ℤ)) (c : (Fin (Z.m + 1) → ℤ) → Ω)
    (hc : ∀ β ∈ s, c β ∈ K) :
    ∀ β ∈ s, ‖c β * ∏ l, allVars Z l ^ β l‖ ≤ ‖∑ β ∈ s, c β * ∏ l, allVars Z l ^ β l‖ := by
  classical
  set N : ℕ := ∑ β ∈ s, ∑ l, (β l).natAbs with hNdef
  have hN : ∀ β ∈ s, ∀ l, 0 ≤ β l + N := by
    intro β hβ l
    have h1 : (β l).natAbs ≤ ∑ l, (β l).natAbs :=
      Finset.single_le_sum (f := fun l => (β l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : ∑ l, (β l).natAbs ≤ N :=
      Finset.single_le_sum (f := fun β : Fin (Z.m + 1) → ℤ => ∑ l, (β l).natAbs) (fun _ _ => Nat.zero_le _) hβ
    have h3 : (-(β l) : ℤ) ≤ ((β l).natAbs : ℤ) := by omega
    have h4 : ((β l).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1.trans h2
    omega
  let D : (Fin (Z.m + 1) → ℤ) → (Fin (Z.m + 1) →₀ ℕ) :=
    fun β => Finsupp.equivFunOnFinite.symm (fun l => (β l + N).toNat)
  have hDl : ∀ β ∈ s, ∀ l, ((D β l : ℕ) : ℤ) = β l + N := fun β hβ l => by
    show (((β l + (N : ℤ)).toNat : ℕ) : ℤ) = β l + N
    exact Int.toNat_of_nonneg (hN β hβ l)
  have hDinj : ∀ β ∈ s, ∀ β' ∈ s, D β = D β' → β = β' := by
    intro β hβ β' hβ' hD
    funext l
    have e1 := hDl β hβ l
    have e2 := hDl β' hβ' l
    rw [hD] at e1
    omega
  set V : Ω := ∏ l, allVars Z l ^ N with hV
  have hterm : ∀ β ∈ s, c β * ∏ l, allVars Z l ^ (D β l) = c β * (∏ l, allVars Z l ^ β l) * V := by
    intro β hβ
    have e : ∏ l, allVars Z l ^ (D β l) = (∏ l, allVars Z l ^ β l) * V := by
      rw [hV, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      rw [← zpow_natCast, hDl β hβ l, zpow_add₀ (variables_ne_zero Z l), zpow_natCast]
    rw [e]
    ring
  let xa : (Fin (Z.m + 1) → ℤ) → K := fun β => if h : β ∈ s then ⟨c β, hc β h⟩ else 0
  have hxa : ∀ β ∈ s, ((xa β : K) : Ω) = c β := fun β hβ => by
    simp only [xa, dif_pos hβ]
  let P : MvPolynomial (Fin (Z.m + 1)) K := ∑ β ∈ s, MvPolynomial.monomial (D β) (xa β)
  have hev : MvPolynomial.eval₂ (K.val : K →+* Ω) (allVars Z) P = (∑ β ∈ s, c β * ∏ l, allVars Z l ^ β l) * V := by
    rw [← MvPolynomial.coe_eval₂Hom, map_sum, Finset.sum_mul]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    show ((xa β : K) : Ω) * _ = _
    rw [hxa β hβ]
    exact hterm β hβ
  intro β₀ hβ₀
  have hco : P.coeff (D β₀) = xa β₀ := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single β₀ (fun β hβ hne => if_neg (fun h => hne (hDinj β hβ β₀ hβ₀ h)))
      (fun h => absurd hβ₀ h), if_pos rfl]
  have hG := (isGaussTuple_variables Z).2 P (D β₀)
  rw [hco, hev] at hG
  have hlhs : (normValuation Ω) (K.val (xa β₀)) * ∏ i, (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ^ (D β₀ i) =
      ‖c β₀ * (∏ l, allVars Z l ^ β₀ l) * V‖₊ := by
    rw [← hterm β₀ hβ₀, nnnorm_mul, nnnorm_prod]
    simp_rw [nnnorm_pow, nnnorm_variables]
    rw [← hxa β₀ hβ₀]
    rfl
  rw [hlhs, normValuation_apply, nnnorm_mul, nnnorm_mul _ V] at hG
  have hV0 : ‖V‖₊ ≠ 0 :=
    nnnorm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 (fun l _ => pow_ne_zero _ (variables_ne_zero Z l)))
  have := le_of_mul_le_mul_right hG (pos_iff_ne_zero.2 hV0)
  exact_mod_cast this

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
