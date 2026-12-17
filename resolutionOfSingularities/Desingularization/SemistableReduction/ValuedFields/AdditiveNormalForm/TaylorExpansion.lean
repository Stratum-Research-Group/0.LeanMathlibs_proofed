import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.IndexBound
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

noncomputable def taylorFunction (hu : IsOrthogonalBasis p z) (x : E) : MvPowerSeries (Fin n) E :=
  fun I => coeff I (truncatedSeries hu (∑ s, I s) x)

lemma agrees_taylor (hu : IsOrthogonalBasis p z) (N : ℕ) (x : E) : AgreesUpTo p N (taylorFunction hu x) (truncatedSeries hu N x) := by
  intro I hI
  rw [coeff_apply]
  show coeff I (truncatedSeries hu (∑ s, I s) x) = _
  have hI2 : ∀ s, I s < p ^ (∑ s, I s) := fun s => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun s => I s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    (Nat.lt_pow_self hp.out.one_lt)
  have hIM : ∀ s, I s < p ^ (min N (∑ s, I s)) := fun s => by
    rcases le_total N (∑ s, I s) with h | h
    · rw [min_eq_left h]; exact hI s
    · rw [min_eq_right h]; exact hI2 s
  rw [apply_le hu (min_le_right _ _) x I hIM, apply_le hu (min_le_left _ _) x I hIM]

noncomputable def taylor (hu : IsOrthogonalBasis p z) : E →+* MvPowerSeries (Fin n) E where
  toFun := taylorFunction hu
  map_one' := eq_of_agrees hp.out.one_lt fun N =>
    (agrees_taylor hu N 1).trans (by rw [apply_one]; exact AgreesUpTo.refl _ _)
  map_mul' x y := eq_of_agrees hp.out.one_lt fun N =>
    (agrees_taylor hu N (x * y)).trans ((apply_mul hu N x y).trans
      ((agrees_taylor hu N x).mul (agrees_taylor hu N y)).symm)
  map_zero' := eq_of_agrees hp.out.one_lt fun N =>
    (agrees_taylor hu N 0).trans (by rw [zero_apply]; exact AgreesUpTo.refl _ _)
  map_add' x y := eq_of_agrees hp.out.one_lt fun N =>
    (agrees_taylor hu N (x + y)).trans (by
      rw [apply_add]; exact ((agrees_taylor hu N x).add (agrees_taylor hu N y)).symm)

lemma taylor_apply (hu : IsOrthogonalBasis p z) (x : E) : taylor hu x = taylorFunction hu x := rfl

lemma constantCoeff_taylor (hu : IsOrthogonalBasis p z) (x : E) : constantCoeff (taylor hu x) = x := by
  have := agrees_zero_iff.mp (agrees_taylor hu 0 x)
  rw [taylor_apply, this, constantCoeff_tau]

lemma taylor_zero (hu : IsOrthogonalBasis p z) (m : Fin n) : taylor hu (z m) = C (z m) + X m :=
  eq_of_agrees hp.out.one_lt fun N => (agrees_taylor hu N (z m)).trans (apply_coord hu N m)

lemma taylor_bound [IsUltrametricDist E] (hu : IsOrthogonalBasis p z) (x : E) (I : Fin n →₀ ℕ) :
    ‖coeff I (taylor hu x)‖ ≤ ‖x‖ := by
  rw [taylor_apply, coeff_apply]
  exact apply_le_bound hu _ x I

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem taylor_unique {n p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {R : Type*} [CommRing R]
    [CharP R p] (z : Fin n → K)
    (hz : ∀ x : K, ∃ a : (Fin n → Fin p) → K, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p)
    (T T' : K →+* MvPowerSeries (Fin n) R) (h0 : ∀ x, constantCoeff (T x) = constantCoeff (T' x))
    (h1 : ∀ s, T (z s) = T' (z s)) : T = T' :=
  AgreementUpToOrder.unique z hz T T' h0 h1

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
