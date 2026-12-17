import Desingularization.OrthogonalPBasis.TruncatedTaylorMap
open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

noncomputable def taylorMapToFun (hu : IsOrthonormalPBasis p z) (x : E) : MvPowerSeries (Fin n) E :=
  fun I => coeff I (truncatedTaylorMap hu (∑ s, I s) x)

lemma coeffEqBelowPow_taylorMapToFun (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : CoeffEqBelowPow p N (taylorMapToFun hu x) (truncatedTaylorMap hu N x) := by
  intro I hI
  rw [coeff_apply]
  show coeff I (truncatedTaylorMap hu (∑ s, I s) x) = _
  have hI2 : ∀ s, I s < p ^ (∑ s, I s) := fun s => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun s => I s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    (Nat.lt_pow_self hp.out.one_lt)
  have hIM : ∀ s, I s < p ^ (min N (∑ s, I s)) := fun s => by
    rcases le_total N (∑ s, I s) with h | h
    · rw [min_eq_left h]; exact hI s
    · rw [min_eq_right h]; exact hI2 s
  rw [coeffEqBelowPow_truncatedTaylorMap_of_le hu (min_le_right _ _) x I hIM, coeffEqBelowPow_truncatedTaylorMap_of_le hu (min_le_left _ _) x I hIM]

noncomputable def taylorMap (hu : IsOrthonormalPBasis p z) : E →+* MvPowerSeries (Fin n) E where
  toFun := taylorMapToFun hu
  map_one' := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N 1).trans (by rw [truncatedTaylorMap_one]; exact CoeffEqBelowPow.refl _ _)
  map_mul' x y := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N (x * y)).trans ((coeffEqBelowPow_truncatedTaylorMap_mul hu N x y).trans
      ((coeffEqBelowPow_taylorMapToFun hu N x).mul (coeffEqBelowPow_taylorMapToFun hu N y)).symm)
  map_zero' := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N 0).trans (by rw [truncatedTaylorMap_apply_zero]; exact CoeffEqBelowPow.refl _ _)
  map_add' x y := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N (x + y)).trans (by
      rw [truncatedTaylorMap_add]; exact ((coeffEqBelowPow_taylorMapToFun hu N x).add (coeffEqBelowPow_taylorMapToFun hu N y)).symm)

lemma taylorMap_apply (hu : IsOrthonormalPBasis p z) (x : E) : taylorMap hu x = taylorMapToFun hu x := rfl

lemma constantCoeff_taylorMap (hu : IsOrthonormalPBasis p z) (x : E) : constantCoeff (taylorMap hu x) = x := by
  have := coeffEqBelowPow_zero_iff.mp (coeffEqBelowPow_taylorMapToFun hu 0 x)
  rw [taylorMap_apply, this, constantCoeff_truncatedTaylorMap]

lemma taylorMap_basis (hu : IsOrthonormalPBasis p z) (m : Fin n) : taylorMap hu (z m) = C (z m) + X m :=
  eq_of_coeffEqBelowPow hp.out.one_lt fun N => (coeffEqBelowPow_taylorMapToFun hu N (z m)).trans (coeffEqBelowPow_truncatedTaylorMap_basis hu N m)

lemma norm_coeff_taylorMap_le [IsUltrametricDist E] (hu : IsOrthonormalPBasis p z) (x : E) (I : Fin n →₀ ℕ) :
    ‖coeff I (taylorMap hu x)‖ ≤ ‖x‖ := by
  rw [taylorMap_apply, coeff_apply]
  exact isCoeffBounded_truncatedTaylorMap hu _ x I

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

namespace Desingularization.PowerSeriesHomomorphisms

theorem ringHom_mvPowerSeries_ext {n p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {R : Type*} [CommRing R]
    [CharP R p] (z : Fin n → K)
    (hz : ∀ x : K, ∃ a : (Fin n → Fin p) → K, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p)
    (T T' : K →+* MvPowerSeries (Fin n) R) (h0 : ∀ x, constantCoeff (T x) = constantCoeff (T' x))
    (h1 : ∀ s, T (z s) = T' (z s)) : T = T' :=
  Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.ringHom_mvPowerSeries_ext z hz T T' h0 h1

end Desingularization.PowerSeriesHomomorphisms
