import Foliation.AllRanks.Resolution.ChartRingGenerators
namespace Foliation.AllRanks.Resolution.ChartBasis end Foliation.AllRanks.Resolution.ChartBasis

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.BlowupChartGenerators

open Resolution

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

theorem _root_.Foliation.AllRanks.Resolution.ChartBasis.coeffs_eq_sum_mul_dualCoeffs (hU : ∀ η : Fin r → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
    (cd : Fin r → (Fin ci.numContacts → M) × (Fin ci.complementRank → M))
    (hcd : ∀ i, (Pi.single i 1 : Fin r → M) = ∑ l, (cd i).1 l • ci.transversalField l + ∑ t, (cd i).2 t • ci.β t)
    (η : Fin r → M) (x : (Fin ci.numContacts → M) × (Fin ci.complementRank → M))
    (hx : η = ∑ l, x.1 l • ci.transversalField l + ∑ t, x.2 t • ci.β t) :
    x = (fun l => ∑ i, η i * (cd i).1 l, fun t => ∑ i, η i * (cd i).2 t) := by
  classical
  obtain ⟨x0, _, hu⟩ := hU η
  have hdec : η = ∑ l, (∑ i, η i * (cd i).1 l) • ci.transversalField l + ∑ t, (∑ i, η i * (cd i).2 t) • ci.β t := by
    funext j
    have hj : ∀ i, (Pi.single i (1 : M) : Fin r → M) j =
        ∑ l, (cd i).1 l * ci.transversalField l j + ∑ t, (cd i).2 t * ci.β t j := by
      intro i
      have := congrFun (hcd i) j
      simpa [Finset.sum_apply] using this
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc η j = ∑ i, η i * (Pi.single i (1 : M) : Fin r → M) j := by
          simp [Pi.single_apply]
      _ = ∑ i, η i * (∑ l, (cd i).1 l * ci.transversalField l j + ∑ t, (cd i).2 t * ci.β t j) :=
          Finset.sum_congr rfl (fun i _ => by rw [hj i])
      _ = _ := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1 <;> (rw [Finset.sum_comm]; simp only [mul_assoc])
  exact (hu x hx).trans (hu _ hdec).symm

theorem _root_.Foliation.AllRanks.Resolution.ChartBasis.eq_zero_of_sum_scaled_baseChange_eq_zero (hU : ∀ η : Fin r → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
    {B : Type*} [CommRing B] (κ : M →+* B) (e : Fin ci.numContacts → B) (he : ∀ l, IsUnit (e l))
    (a : Fin ci.numContacts → B) (b : Fin ci.complementRank → B)
    (h0 : ∀ i, ∑ l, a l * (e l * κ (ci.transversalField l i)) + ∑ t, b t * κ (ci.β t i) = 0) :
    (∀ l, a l = 0) ∧ ∀ t, b t = 0 := by
  classical
  choose cd hcd _ using fun i : Fin r => hU (Pi.single i 1)
  have hY : ∀ m, (Pi.single m 1 : Fin ci.numContacts → M) = (fun l => ∑ i, ci.transversalField m i * (cd i).1 l) ∧
      (0 : Fin ci.complementRank → M) = (fun t => ∑ i, ci.transversalField m i * (cd i).2 t) := by
    intro m
    have := ChartBasis.coeffs_eq_sum_mul_dualCoeffs ci hU cd hcd (ci.transversalField m) (Pi.single m 1, 0) (by simp [Pi.single_apply])
    exact Prod.mk.inj this
  have hβ : ∀ s, (0 : Fin ci.numContacts → M) = (fun l => ∑ i, ci.β s i * (cd i).1 l) ∧
      (Pi.single s 1 : Fin ci.complementRank → M) = (fun t => ∑ i, ci.β s i * (cd i).2 t) := by
    intro s
    have := ChartBasis.coeffs_eq_sum_mul_dualCoeffs ci hU cd hcd (ci.β s) (0, Pi.single s 1) (by simp [Pi.single_apply])
    exact Prod.mk.inj this

  have hsum : ∀ w : Fin r → B, (∀ i, ∑ l, a l * (e l * κ (ci.transversalField l i)) + ∑ t, b t * κ (ci.β t i) = 0) →
      ∑ i, (∑ l, a l * (e l * κ (ci.transversalField l i)) + ∑ t, b t * κ (ci.β t i)) * w i = 0 := by
    intro w hw
    exact Finset.sum_eq_zero (fun i _ => by rw [hw i, zero_mul])
  constructor
  · intro l
    have h1 := hsum (fun i => κ ((cd i).1 l)) h0
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] at h1
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i t => b t * κ (ci.β t i) * κ ((cd i).1 l))] at h1
    have e1 : ∀ m, ∑ i, a m * (e m * κ (ci.transversalField m i)) * κ ((cd i).1 l) =
        a m * e m * κ (∑ i, ci.transversalField m i * (cd i).1 l) := by
      intro m
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
    have e2 : ∀ t, ∑ i, b t * κ (ci.β t i) * κ ((cd i).1 l) = b t * κ (∑ i, ci.β t i * (cd i).1 l) := by
      intro t
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
    simp only [e1, e2] at h1
    simp only [← congrFun (hY _).1 l, ← congrFun (hβ _).1 l, Pi.single_apply, Pi.zero_apply,
      map_zero, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have h2 : a l * e l = 0 := by
      simpa [apply_ite κ, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite] using h1
    exact (he l).mul_left_eq_zero.mp h2
  · intro t
    have h1 := hsum (fun i => κ ((cd i).2 t)) h0
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul] at h1
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i s => b s * κ (ci.β s i) * κ ((cd i).2 t))] at h1
    have e1 : ∀ m, ∑ i, a m * (e m * κ (ci.transversalField m i)) * κ ((cd i).2 t) =
        a m * e m * κ (∑ i, ci.transversalField m i * (cd i).2 t) := by
      intro m
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
    have e2 : ∀ s, ∑ i, b s * κ (ci.β s i) * κ ((cd i).2 t) = b s * κ (∑ i, ci.β s i * (cd i).2 t) := by
      intro s
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
    simp only [e1, e2] at h1
    simp only [← congrFun (hY _).2 t, ← congrFun (hβ _).2 t, Pi.single_apply, Pi.zero_apply,
      map_zero, mul_zero, Finset.sum_const_zero, zero_add] at h1
    simpa [apply_ite κ, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite] using h1

end Foliation.AllRanks.Resolution.BlowupChartGenerators
