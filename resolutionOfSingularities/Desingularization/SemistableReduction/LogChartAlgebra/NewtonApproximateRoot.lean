import Desingularization.SemistableReduction.LogChartAlgebra.TaylorSystem
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem ringHom_aeval_of_comp_algebraMap {k : Type u} [Field k] {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {ι : Type} (φ : A →+* B) (hφ : ∀ c, φ (algebraMap k A c) = algebraMap k B c) (g : ι → A)
    (p : MvPolynomial ι k) : φ (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => φ (g i)) p := by
  rw [MvPolynomial.map_aeval]
  have : φ.comp (algebraMap k A) = algebraMap k B := RingHom.ext hφ
  rw [this]; rfl

theorem isUnit_add_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] {x y : A} (hx : IsUnit x)
    (hy : y ∈ maximalIdeal A) : IsUnit (x + y) := by
  by_contra h
  have h1 : x + y ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : x ∈ maximalIdeal A := by
    have := Ideal.sub_mem _ h1 hy; rwa [add_sub_cancel_right] at this
  exact ((IsLocalRing.mem_maximalIdeal _).1 h2) hx

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K) [IsLocalRing Q.R]

theorem residueCoord_mem_subalgebra (j : Fin Q.L.d) : Q.L.W j ∈ Q.R := by
  have := Q.L.res.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
  simpa using this.1

def pointWithWCoords (l : Q.R) : Option (Fin Q.L.d) → Q.R := fun o => Option.elim o l (fun j => ⟨Q.L.W j, Q.residueCoord_mem_subalgebra j⟩)

theorem coe_aeval_pointWithWCoords (l : Q.R) (q : MvPolynomial (Option (Fin Q.L.d)) k) :
    ((MvPolynomial.aeval (Q.pointWithWCoords l) q : Q.R) : K) = MvPolynomial.aeval (fun o => Option.elim o (l : K) Q.L.W) q := by
  have := ringHom_aeval_of_comp_algebraMap (k := k) (Q.R.val : Q.R →+* K) (fun c => rfl) (Q.pointWithWCoords l) q
  rw [show ((MvPolynomial.aeval (Q.pointWithWCoords l) q : Q.R) : K) = (Q.R.val : Q.R →+* K) (MvPolynomial.aeval (Q.pointWithWCoords l) q) from rfl,
    this]
  congr 2
  funext o; rcases o with _ | j <;> rfl

theorem update_pointWithWCoords_add (l h : Q.R) : Function.update (Q.pointWithWCoords l) none (Q.pointWithWCoords l none + h) = Q.pointWithWCoords (l + h) := by
  funext o; rcases o with _ | j
  · simp [pointWithWCoords]
  · simp [pointWithWCoords]

theorem newton_exists_approxRoot (q : MvPolynomial (Option (Fin Q.L.d)) k) (u : Q.R)
    (h1 : MvPolynomial.aeval (Q.pointWithWCoords u) q ∈ maximalIdeal Q.R)
    (h2 : IsUnit (MvPolynomial.aeval (Q.pointWithWCoords u) (MvPolynomial.pderiv none q))) (n : ℕ) :
    ∃ l : Q.R, u - l ∈ maximalIdeal Q.R ∧ MvPolynomial.aeval (Q.pointWithWCoords l) q ∈ maximalIdeal Q.R ^ (n + 1) ∧
      IsUnit (MvPolynomial.aeval (Q.pointWithWCoords l) (MvPolynomial.pderiv none q)) := by
  induction n with
  | zero => exact ⟨u, by rw [sub_self]; exact Ideal.zero_mem _, by simpa using h1, h2⟩
  | succ n ih =>
    obtain ⟨l, hl, hq, hu⟩ := ih
    obtain ⟨v, hv⟩ := hu
    set h : Q.R := -(MvPolynomial.aeval (Q.pointWithWCoords l) q * ((v⁻¹ : Q.Rˣ) : Q.R)) with hh
    have hhm : h ∈ maximalIdeal Q.R ^ (n + 1) := by
      rw [hh]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hq)
    have hhm1 : h ∈ maximalIdeal Q.R := Ideal.pow_le_self (by omega) hhm
    obtain ⟨s, hs⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.exists_aeval_update_eq_add_pderiv_add_sq_mul q (Q.pointWithWCoords l) none h
    obtain ⟨s', hs'⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.exists_aeval_update_eq_add_pderiv_add_sq_mul (MvPolynomial.pderiv none q) (Q.pointWithWCoords l) none h
    rw [update_pointWithWCoords_add] at hs hs'
    refine ⟨l + h, ?_, ?_, ?_⟩
    · have := Ideal.sub_mem _ hl hhm1
      rwa [sub_sub] at this
    · rw [hs, ← hv]
      have : MvPolynomial.aeval (Q.pointWithWCoords l) q + h * (v : Q.R) = 0 := by
        rw [hh, neg_mul, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]
      rw [this, zero_add]
      have h3 : h ^ 2 ∈ maximalIdeal Q.R ^ (n + 1 + 1) := by
        have := Ideal.pow_mem_pow hhm 2
        rw [← pow_mul] at this
        exact Ideal.pow_le_pow_right (by omega) this
      exact Ideal.mul_mem_right _ _ h3
    · rw [hs', add_assoc]
      refine isUnit_add_of_mem_maximalIdeal ⟨v, hv⟩ ?_
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hhm1) (Ideal.mul_mem_right _ _ (by
        rw [pow_two]; exact Ideal.mul_mem_right _ _ hhm1))

end TaylorChartData
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorApproximation
