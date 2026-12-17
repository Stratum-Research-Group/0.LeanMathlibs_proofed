import Desingularization.SemistableReduction.LevelSubgroups.RootComponents
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [NormedField R]
  [CharP R p] {P : Type u} [CommRing P] [CharP P p]

theorem coeff_taylor_eq_hasseDeriv (O : Subalgebra R (MvPowerSeries σ R)) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ξ : O →+* P)
    (Θ : O →+* MvPowerSeries σ P) (hc : ∀ f, constantCoeff (Θ f) = ξ f)
    (hX : ∀ m (hm : (X m : MvPowerSeries σ R) ∈ O), Θ ⟨X m, hm⟩ = C (ξ ⟨X m, hm⟩) + X m)
    (hroot : ∀ x : R, ∃ y, y ^ p = x) (f : O) (L : σ →₀ ℕ) (hh : Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv L (f : MvPowerSeries σ R) ∈ O) :
    coeff L (Θ f) = ξ ⟨_, hh⟩ := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_lt_prime_pow (p := p) L
  have hq : p ^ N ≠ 0 := pow_ne_zero N (Fact.out : p.Prime).ne_zero
  choose root hroot' using forall_exists_pow_prime_pow_eq hroot N
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ R) := (hO _).1 f.2
  let G : (σ → Fin (p ^ N)) → O := fun J => ⟨rootComponent (p ^ N) root f J, (hO _).2 (isBoundedCoeff_rootComponent hq root hroot' hfb J)⟩
  let Mo : (σ →₀ ℕ) → O := fun J => ⟨monomial J 1, (hO _).2 (isBoundedCoeff_monomial J)⟩
  have hXO : ∀ m, (X m : MvPowerSeries σ R) ∈ O := fun m => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  let Xo : σ → O := fun m => ⟨X m, hXO m⟩
  have hMo : ∀ J, Mo J = ∏ i, Xo i ^ (J i) := fun J => Subtype.ext (by
    rw [SubmonoidClass.coe_finsetProd]
    simp only [Mo, Xo, SubmonoidClass.coe_pow]
    exact monomial_one_eq_prod_X_pow (R := R) J)
  have hf : f = ∑ J, Mo (residueExponent J) * G J ^ p ^ N := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Mo, G]
    exact eq_sum_monomial_mul_rootComponent_pow N root hroot' (f : MvPowerSeries σ R))
  have hL1 : coeff L (Θ f) = ∑ J, (if L ≤ residueExponent J then
      ∏ i, (ξ (Xo i) ^ (residueExponent J i - L i) * (((residueExponent J i).choose (L i) : ℕ) : P)) else 0) * ξ (G J) ^ p ^ N := by
    conv_lhs => rw [hf]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, coeff_mul_pow_prime_pow_of_lt (p := p) _ _ N L hN, hc, hMo, map_prod]
    simp_rw [map_pow]
    simp only [Xo, hX]
    rw [coeff_prod_C_add_X_pow]
  have hH : (⟨_, hh⟩ : O) = ∑ J, (if L ≤ residueExponent J then
      ((∏ s, (residueExponent J s).choose (L s) : ℕ) : O) * Mo (residueExponent J - L) * G J ^ p ^ N else 0) := by
    apply Subtype.ext
    show Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv L (f : MvPowerSeries σ R) = _
    refine (congrArg (Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv L) (eq_sum_monomial_mul_rootComponent_pow N root hroot' (f : MvPowerSeries σ R))).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum, hasseDeriv_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hasseDeriv_monomial_mul_pow_prime_pow N _ _ hN]
    split_ifs
    · have hcast : (((∏ s, (residueExponent J s).choose (L s) : ℕ) : O) : MvPowerSeries σ R) =
          C (∏ s, (((residueExponent J s).choose (L s) : ℕ) : R)) := by
        rw [← Nat.cast_prod, map_natCast]; rfl
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Mo, G]
      rw [hcast, ← mul_assoc]
    · rfl
  rw [hL1, hH, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs with hLJ
  · rw [map_mul, map_mul, map_natCast, hMo, map_prod, map_pow, Nat.cast_prod]
    simp_rw [map_pow]
    rw [Finset.prod_mul_distrib, mul_comm (∏ i, ξ (Xo i) ^ (residueExponent J i - L i))]
    congr 2
  · rw [zero_mul, map_zero]

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
