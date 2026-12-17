import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.FaceQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.UnitExponents
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_zero {r : ℕ} (e : Fin r → Kˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e 0 = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial, zpow_add, Finset.prod_mul_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_one (R : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 : K) :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.isUnitIn_mul_iff (R : Subalgebra k K) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x * y) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y := by
  constructor
  · rintro ⟨_, h0, hi⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    refine ⟨⟨hx, hx0, ?_⟩, ⟨hy, hy0, ?_⟩⟩
    · have h := R.mul_mem hy hi
      rwa [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one] at h
    · have h := R.mul_mem hx hi
      rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at h
  · rintro ⟨⟨_, hx0, hxi⟩, ⟨_, hy0, hyi⟩⟩
    exact ⟨R.mul_mem hx hy, mul_ne_zero hx0 hy0, by rw [mul_inv]; exact R.mul_mem hxi hyi⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.associated_iff_exists_unitIn_mul (R : Subalgebra k K) (x y : R) :
    Associated x y ↔ ∃ w : K, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ (x : K) = w * y := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := v.inv_mul
    have h1K : (((v⁻¹ : Rˣ) : R) : K) * ((v : R) : K) = 1 := by
      have h := congrArg (fun z : R => (z : K)) h1
      exact h
    refine ⟨(((v⁻¹ : Rˣ) : R) : K), ⟨((v⁻¹ : Rˣ) : R).2, left_ne_zero_of_mul_eq_one h1K, ?_⟩, ?_⟩
    · rw [inv_eq_of_mul_eq_one_right h1K]; exact (v : R).2
    · have hx : x = y * ((v⁻¹ : Rˣ) : R) := (Units.eq_mul_inv_iff_mul_eq v).2 hv
      rw [hx, mul_comm]; rfl
  · rintro ⟨w, ⟨hwR, hw0, hwi⟩, hxy⟩
    let W : Rˣ := ⟨⟨w, hwR⟩, ⟨w⁻¹, hwi⟩, Subtype.ext (mul_inv_cancel₀ hw0), Subtype.ext (inv_mul_cancel₀ hw0)⟩
    have h : Associated y x := ⟨W, Subtype.ext (by show (y : K) * w = x; rw [hxy, mul_comm])⟩
    exact h.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.associated_map_ringEquiv_iff {S T : Type*} [CommRing S] [CommRing T] (σ : S ≃+* T) (x y : S) :
    Associated (σ x) (σ y) ↔ Associated x y :=
  ⟨fun h => by simpa using h.map σ.symm, fun h => h.map σ⟩

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Set (Fin r → ℤ) :=
  {c | c ∈ Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c)}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.UnitExponents
