import Desingularization.SemistableReduction.StableCharts.LaurentMonomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem secondChart_monomialCoordinates_mem (j : Fin X.C₂.r) : X.C₂.x j ∈ K := mem_of_mem_localRing X.C₂ (X.C₂.x_mem j).1

theorem norm_coeff_le_norm_sum_laurentMonomial (Z : LaterGaussExtension Y) (s : Finset Ω) (hs : ∀ z ∈ s, ‖z‖ = 1 ∧ ∃ α β, z = laurentMonomial Z α β)
    (c : Ω → Ω) (hc : ∀ z ∈ s, c z ∈ K) : ∀ z ∈ s, ‖c z‖ ≤ ‖∑ z ∈ s, c z * z‖ := by
  classical
  choose! α β hαβ using fun z hz => (hs z hz).2
  set N : ℕ := ∑ z ∈ s, ∑ l, (β z l).natAbs with hNdef
  have hN : ∀ z ∈ s, ∀ l, 0 ≤ β z l + N := by
    intro z hz l
    have h1 : (β z l).natAbs ≤ ∑ l, (β z l).natAbs :=
      Finset.single_le_sum (f := fun l => (β z l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : ∑ l, (β z l).natAbs ≤ N :=
      Finset.single_le_sum (f := fun z => ∑ l, (β z l).natAbs) (fun _ _ => Nat.zero_le _) hz
    have h3 : (-(β z l) : ℤ) ≤ ((β z l).natAbs : ℤ) := by omega
    have h4 : ((β z l).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1.trans h2
    omega
  let D : Ω → (Fin (Z.m + 1) →₀ ℕ) := fun z => Finsupp.equivFunOnFinite.symm (fun l => (β z l + N).toNat)
  have hDl : ∀ z ∈ s, ∀ l, ((D z l : ℕ) : ℤ) = β z l + N := fun z hz l => by
    show (((β z l + (N : ℤ)).toNat : ℕ) : ℤ) = β z l + N
    exact Int.toNat_of_nonneg (hN z hz l)
  have hDinj : ∀ z ∈ s, ∀ z' ∈ s, D z = D z' → z = z' := by
    intro z hz z' hz' hD
    have hb : β z = β z' := funext fun l => by
      have e1 := hDl z hz l; have e2 := hDl z' hz' l
      rw [hD] at e1; omega
    have h1 : ‖laurentMonomial Z (α z) (β z)‖ = 1 := by rw [← hαβ z hz]; exact (hs z hz).1
    have h2 : ‖laurentMonomial Z (α z') (β z)‖ = 1 := by rw [hb, ← hαβ z' hz']; exact (hs z' hz').1
    rw [hαβ z hz, hαβ z' hz', eq_of_norm_laurentMonomial_eq_one Z h1 h2, hb]
  set V : Ω := ∏ l, parameterAndGaussVariables Z l ^ N with hV
  have hterm : ∀ z ∈ s, (c z * ∏ j, X.C₂.x j ^ α z j) * ∏ l, parameterAndGaussVariables Z l ^ (D z l) = c z * z * V := by
    intro z hz
    have e : ∏ l, parameterAndGaussVariables Z l ^ (D z l) = (∏ l, parameterAndGaussVariables Z l ^ β z l) * V := by
      rw [hV, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      rw [← zpow_natCast, hDl z hz l, zpow_add₀ (variables_ne_zero Z l), zpow_natCast]
    have hm : z = laurentMonomial Z (α z) (β z) := hαβ z hz
    have h2 : c z * z * V = c z * laurentMonomial Z (α z) (β z) * V := by rw [← hm]
    rw [e, h2, laurentMonomial]; ring
  let xa : Ω → K := fun z => if h : z ∈ s then ⟨c z * ∏ j, X.C₂.x j ^ α z j,
    mul_mem (hc z h) (prod_mem fun j _ => zpow_mem (secondChart_monomialCoordinates_mem j) _)⟩ else 0
  have hxa : ∀ z ∈ s, ((xa z : K) : Ω) = c z * ∏ j, X.C₂.x j ^ α z j := fun z hz => by
    simp only [xa, dif_pos hz]
  let P : MvPolynomial (Fin (Z.m + 1)) K := ∑ z ∈ s, MvPolynomial.monomial (D z) (xa z)
  have hev : MvPolynomial.eval₂ (K.val : K →+* Ω) (parameterAndGaussVariables Z) P = (∑ z ∈ s, c z * z) * V := by
    rw [← MvPolynomial.coe_eval₂Hom, map_sum, Finset.sum_mul]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    show ((xa z : K) : Ω) * _ = _
    rw [hxa z hz]; exact hterm z hz
  intro z₀ hz₀
  have hco : P.coeff (D z₀) = xa z₀ := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single z₀ (fun z hz hne => if_neg (fun h => hne (hDinj z hz z₀ hz₀ h)))
      (fun h => absurd hz₀ h), if_pos rfl]
  have hG := (isGaussTuple_variables Z).2 P (D z₀)
  rw [hco, hev] at hG
  have hlhs : (normValuation Ω) (K.val (xa z₀)) * ∏ i, (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ^ (D z₀ i) =
      ‖c z₀ * z₀ * V‖₊ := by
    rw [← hterm z₀ hz₀, nnnorm_mul, nnnorm_prod]
    simp_rw [nnnorm_pow, nnnorm_variables]
    rw [← hxa z₀ hz₀]; rfl
  rw [hlhs, normValuation_apply, nnnorm_mul, nnnorm_mul, nnnorm_mul] at hG
  have hz1 : ‖z₀‖₊ = 1 := NNReal.eq (by simpa using (hs z₀ hz₀).1)
  rw [hz1, mul_one] at hG
  have hV0 : ‖V‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.2 (fun l _ => pow_ne_zero _ (variables_ne_zero Z l)))
  have := le_of_mul_le_mul_right hG (pos_iff_ne_zero.2 hV0)
  exact_mod_cast this

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
