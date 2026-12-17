import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.AbhyankarInequality
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped NNReal
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

noncomputable def centerValuation (w : LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R) : Valuation R ℝ≥0 where
  toFun x := Real.toNNReal (w.v x)
  map_zero' := by show Real.toNNReal (w.v ((0 : R) : K)) = 0; simp [toFun_zero]
  map_one' := by show Real.toNNReal (w.v ((1 : R) : K)) = 1; simp [w.one]
  map_mul' x y := by
    show Real.toNNReal (w.v ((x * y : R) : K)) = Real.toNNReal (w.v x) * Real.toNNReal (w.v y)
    rw [← Real.toNNReal_mul (w.nonneg _)]
    exact congrArg _ (w.mul _ (hc.1 x.2) _ (hc.1 y.2))
  map_add_le_max' x y := by
    show Real.toNNReal (w.v ((x + y : R) : K)) ≤ max (Real.toNNReal (w.v x)) (Real.toNNReal (w.v y))
    rcases le_max_iff.1 (w.add _ (hc.1 x.2) _ (hc.1 y.2)) with h | h
    · exact le_max_of_le_left (Real.toNNReal_le_toNNReal h)
    · exact le_max_of_le_right (Real.toNNReal_le_toNNReal h)

theorem centerValuation_apply (w : LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R) (x : R) : (centerValuation w hc x : ℝ) = w.v x :=
  Real.coe_toNNReal _ (w.nonneg _)

theorem card_le_ringKrullDim_of_linearIndependent_log (w : LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R) [IsLocalRing R] [IsNoetherianRing R]
    {m : ℕ} (x : Fin m → K) (hxR : ∀ j, x j ∈ R) (hx0 : ∀ j, 0 < w.v (x j))
    (hli : LinearIndependent ℚ fun j => Real.log (w.v (x j))) : (m : WithBot ℕ∞) ≤ ringKrullDim R := by
  classical
  let v := centerValuation w hc
  let R' := R ⧸ v.supp
  let vq : Valuation R' ℝ≥0 := v.onQuot le_rfl
  have : IsDomain R' := Ideal.Quotient.isDomain _
  have : IsLocalRing R' := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hS : nonZeroDivisors R' ≤ vq.supp.primeCompl := by
    intro s hs hsupp
    have h0 : s ∈ (0 : Ideal R') := by rw [← Valuation.supp_quot_supp v]; exact hsupp
    exact nonZeroDivisors.ne_zero hs ((Submodule.mem_bot _).1 h0)
  let K' := FractionRing R'
  let V' : Valuation K' ℝ≥0 := vq.extendToLocalization hS K'
  have hV : ∀ f : R, V' (algebraMap R' K' (Ideal.Quotient.mk _ f)) = v f := fun f => by
    simp only [V']; rw [Valuation.extendToLocalization_apply_map_apply]; rfl
  have h1 : ∀ r : R', V' (algebraMap R' K' r) ≤ 1 := by
    intro r; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hV, ← NNReal.coe_le_coe, NNReal.coe_one]; exact (centerValuation_apply w hc f).trans_le (hc.2 f f.2).1
  have h2 : ∀ r ∈ IsLocalRing.maximalIdeal R', V' (algebraMap R' K' r) < 1 := by
    intro r hr; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hV, ← NNReal.coe_lt_coe, NNReal.coe_one]
    refine (centerValuation_apply w hc f).trans_lt <| ((hc.2 f f.2).2).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 hr ?_
    have : IsUnit f := IsUnit.of_mul_eq_one ⟨_, hu.2.2⟩ (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact this.map _
  have hne : ∀ j, algebraMap R' K' (Ideal.Quotient.mk _ ⟨x j, hxR j⟩) ≠ 0 := by
    intro j h
    have h' := congrArg (fun t => ((V' t : ℝ≥0) : ℝ)) h
    simp only [hV, map_zero, NNReal.coe_zero] at h'
    rw [centerValuation_apply] at h'
    linarith [hx0 j]
  let u : Fin m → K'ˣ := fun j => Units.mk0 _ (hne j)
  have hu : ∀ j, (V' (u j : K') : ℝ) = w.v (x j) := fun j => by
    simp only [u, Units.val_mk0]; rw [hV]; exact centerValuation_apply w hc _
  have e : (fun j => Real.log (V' (u j : K') : ℝ)) = fun j => Real.log (w.v (x j)) := funext fun j => by rw [hu]
  have := Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality.abhyankarInequality R' K' V' h1 h2 (Fin m) u (by rw [e]; exact hli)
  rw [Fintype.card_fin] at this
  exact this.trans (ringKrullDim_quotient_le _)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension
