import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialAtClosedPoint
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Perfect
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates

open Polynomial

theorem exists_polynomial_eval_eq_zero_derivative_ne_zero {O F : Type u} [CommRing O] [IsDomain O] [CharZero O] [Field F] (gF : O →+* F)
    (hinj : Function.Injective gF) (hft : gF.FiniteType) (z : F) :
    ∃ P0 : O[X], P0.eval₂ gF z = 0 ∧ (derivative P0).eval₂ gF z ≠ 0 := by
  let _ : Algebra O F := gF.toAlgebra
  let L : FractionRing O →+* F := IsFractionRing.lift (K := FractionRing O) hinj
  let _ : Algebra (FractionRing O) F := L.toAlgebra
  have hL : ∀ x, algebraMap (FractionRing O) F (algebraMap O (FractionRing O) x) = gF x :=
    fun x => IsFractionRing.lift_algebraMap hinj x
  have : IsScalarTower O (FractionRing O) F := IsScalarTower.of_algebraMap_eq fun x => (hL x).symm
  have : Algebra.FiniteType O F := hft
  have : Algebra.FiniteType (FractionRing O) F := Algebra.FiniteType.of_restrictScalars_finiteType O _ F
  have : Module.Finite (FractionRing O) F := finite_of_finite_type_of_isJacobsonRing (FractionRing O) F
  have hint : IsIntegral (FractionRing O) z := Algebra.IsIntegral.isIntegral z
  have : CharZero (FractionRing O) :=
    (RingHom.charZero_iff (IsFractionRing.injective O (FractionRing O))).1 inferInstance
  have hsep : (minpoly (FractionRing O) z).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have h0 : aeval z (minpoly (FractionRing O) z) = 0 := minpoly.aeval _ z
  have h1 := hsep.aeval_derivative_ne_zero h0
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) (minpoly (FractionRing O) z)
  have key : ∀ P : O[X], P.eval₂ gF z = aeval z (P.map (algebraMap O (FractionRing O))) := by
    intro P
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext fun x => (hL x).symm
  have hb0 : gF b ≠ 0 := by
    rw [← map_zero gF]
    exact fun h => nonZeroDivisors.ne_zero hbM (hinj h)
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors O) (minpoly (FractionRing O) z), ?_, ?_⟩
  · rw [key, hb, ← algebraMap_smul (FractionRing O) b, map_smul, h0, smul_zero]
  · rw [key, ← derivative_map, hb, derivative_smul, ← algebraMap_smul (FractionRing O) b, map_smul,
      Algebra.smul_def, hL]
    exact mul_ne_zero hb0 h1

theorem injective_of_maximalIdeal_eq_span_natCast {O B : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing B] [IsDomain B]
    (p : ℕ) (hmax : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)}) (g : O →+* B) (hp : (p : B) ≠ 0) :
    Function.Injective g := by
  have hirr : Irreducible (p : O) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hirr
  rw [map_mul, map_pow, map_natCast] at hx
  rcases mul_eq_zero.1 hx with h | h
  · exact (u.isUnit.map g).ne_zero h
  · exact hp (pow_eq_zero_iff'.1 h).1

theorem exists_pow_sub_mul_mem {A : Type*} [CommRing A] (p : ℕ) {Q : Ideal A}
    (hQ : ∀ Q' : Ideal A, Q'.IsPrime → Q ≤ Q' → (p : A) ∉ Q' → Q' = Q) (r : A) (hr : r ∉ Q) :
    ∃ (k : ℕ) (b : A), (p : A) ^ k - r * b ∈ Q := by
  by_contra h
  push Not at h
  have hdis : Disjoint ((Q ⊔ Ideal.span {r} : Ideal A) : Set A) (Submonoid.powers (p : A)) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨k, rfl⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hxI
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have e : (p : A) ^ k - r * b = y := by simp only at hyz; rw [← hyz]; ring
    exact h k b (e ▸ hy)
  obtain ⟨P, hP, hIP, hPdis⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  have hpP : (p : A) ∉ P := fun hp => Set.disjoint_left.1 hPdis hp (Submonoid.mem_powers _)
  have hPQ := hQ P hP (le_sup_left.trans hIP) hpP
  exact hr (hPQ ▸ hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self r)))

theorem finiteType_algebraMap_fractionRing_of_dvd_pow {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0)
    (hdiv : ∀ r : R, r ≠ 0 → ∃ (k : ℕ) (b : R), a ^ k = r * b) :
    (algebraMap R (FractionRing R)).FiniteType := by
  rw [RingHom.finiteType_algebraMap]
  set u : FractionRing R := (algebraMap R (FractionRing R) a)⁻¹
  refine ⟨⟨{u}, eq_top_iff.2 fun y _ => ?_⟩⟩
  obtain ⟨x, r, hr, rfl⟩ := IsFractionRing.div_surjective (A := R) y
  obtain ⟨k, b, hk⟩ := hdiv r (nonZeroDivisors.ne_zero hr)
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hb : b ≠ 0 := by
    rintro rfl; rw [mul_zero] at hk; exact ha (pow_eq_zero_iff'.1 hk).1
  have hr' : algebraMap R (FractionRing R) r ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hr)
  have hb' : algebraMap R (FractionRing R) b ≠ 0 := (map_ne_zero_iff _ hinj).2 hb
  have hu : u ^ k = (algebraMap R (FractionRing R) r * algebraMap R (FractionRing R) b)⁻¹ := by
    rw [inv_pow, ← map_pow, hk, map_mul]
  have e : algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) r =
      algebraMap R (FractionRing R) (x * b) * u ^ k := by
    rw [hu, map_mul]; field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates
