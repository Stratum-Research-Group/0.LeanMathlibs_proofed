import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.ChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.CoordinateSubmonoids
universe u

section

open Algebra

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid {M : Type u} [CommMonoid M] {n : ℕ} (r : Fin n → (M →* Multiplicative ℕ)) (X : Fin n → ℤ) :
    Submonoid (GrothendieckGroup M) where
  carrier := {g | ∀ i, X i = 0 → 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r i) g}
  one_mem' := fun i _ => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one]
  mul_mem' := fun {a b} ha hb i hi => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul]; exact add_nonneg (ha i hi) (hb i hi)

section
variable {M : Type u} [CommMonoid M] {n : ℕ} {e : Fin n → GrothendieckGroup M} {r : Fin n → (M →* Multiplicative ℕ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid_saturated (X : Fin n → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid r X) := by
  intro g N hN h i hi
  have h1 := h i hi
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow] at h1
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  by_contra hc
  push Not at hc
  nlinarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis.pairing_prod_of_injective (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) {m : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) (c : Fin m → ℕ)
    (j0 : Fin m) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r (f j0)) (∏ j, e (f j) ^ c j) = c j0 := by
  classical
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_prod]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, hU.2]
  rw [Finset.sum_eq_single j0]
  · simp
  · intro j _ hj
    have hne : f j ≠ f j0 := fun h => hj (hf h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j0) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid_free (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r) (X : Fin n → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid r X) := by
  classical
  let eqv := Fintype.equivFin {i : Fin n // X i = 0}
  let f : Fin (Fintype.card {i : Fin n // X i = 0}) → Fin n := fun j => (eqv.symm j).1
  have hf : Function.Injective f := fun a b h => eqv.symm.injective (Subtype.ext h)
  have hfX : ∀ j, X (f j) = 0 := fun j => (eqv.symm j).2
  have hsurj : ∀ i, X i = 0 → ∃ j, f j = i := fun i hi => ⟨eqv ⟨i, hi⟩, by simp [f]⟩
  refine ⟨Fintype.card {i : Fin n // X i = 0}, fun j => e (f j), ?_, ?_, ?_⟩
  · intro j i _
    rw [hU.2]
    split_ifs <;> norm_num
  · intro g hg
    refine ⟨fun j => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r (f j)) g).toNat, g * (∏ j, e (f j) ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r (f j)) g).toNat)⁻¹, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j0, rfl⟩ := hsurj i hi
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv, hU.pairing_prod_of_injective f hf, Int.toNat_of_nonneg (hg _ hi)]
      simp
    · intro i hi
      obtain ⟨j0, rfl⟩ := hsurj i hi
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv, hU.pairing_prod_of_injective f hf, Int.toNat_of_nonneg (hg _ hi)]
      simp
    · rw [inv_mul_cancel_right]
  · intro c c' ⟨w, hw, hw', heq⟩
    funext j0
    have h1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r (f j0))) heq
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, hU.pairing_prod_of_injective f hf, hU.pairing_prod_of_injective f hf] at h1
    have h2 := hw (f j0) (hfX j0)
    have h3 := hw' (f j0) (hfX j0)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_inv] at h3
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r (f j0)) w = 0 := by omega
    rw [h0, zero_add] at h1
    exact_mod_cast h1

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.CoordinateSubmonoids
