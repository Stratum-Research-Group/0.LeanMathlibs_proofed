import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.LocalProperties.Reduced
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LaurentReducedness
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

section
variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_isReduced [IsReduced A] : IsReduced (AddMonoidAlgebra A ℤ) := by
  refine ⟨fun x hx => ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  ext j
  show x.coeff j = (0 : AddMonoidAlgebra A ℤ).coeff j
  rw [AddMonoidAlgebra.coeff_zero]
  apply IsNilpotent.eq_zero
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  have hn : IsNilpotent (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk J) x) := hx.map _
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitDomain_isDomain J
  have h0 := hn.eq_zero
  have := congrArg (fun y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain J => y.coeff j) h0
  simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_eq_zero_of_natCast_mul (n : ℕ) (h : ∀ x : A, (n : A) * x = 0 → x = 0) (x : AddMonoidAlgebra A ℤ)
    (hx : (n : AddMonoidAlgebra A ℤ) * x = 0) : x = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext j
  rw [AddMonoidAlgebra.coeff_zero]
  apply h
  have e : ((n : AddMonoidAlgebra A ℤ) * x).coeff j = (n : A) * x.coeff j := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]; rfl
  rw [← e, hx]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.localization_eq_zero_of_natCast_mul {L : Type u} [CommRing L] (b : L) (n : ℕ) (h : ∀ x : L, (n : L) * x = 0 → x = 0)
    (x : Localization.Away b) (hx : (n : Localization.Away b) * x = 0) : x = 0 := by
  obtain ⟨l, s, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) x
  rw [← map_natCast (algebraMap L (Localization.Away b)), ← IsLocalization.mk'_one (M := Submonoid.powers b),
    ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨c, h _ ?_⟩
  rw [← hc]; ring

end

section
variable {B R : Type u} [CommRing B] [CommRing R]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.inverseTCharacter (φ : AddMonoidAlgebra B ℤ →+* R) : Multiplicative ℤ →* R where
  toFun n := φ (AddMonoidAlgebra.single (-(Multiplicative.toAdd n)) 1)
  map_one' := by
    simp only [toAdd_one, neg_zero]
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' x y := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, toAdd_mul, neg_add, mul_one]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalInverseT (φ : AddMonoidAlgebra B ℤ →+* R) : AddMonoidAlgebra R ℤ →+* R :=
  (AddMonoidAlgebra.lift R R ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.inverseTCharacter φ)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalInverseT_single (φ : AddMonoidAlgebra B ℤ →+* R) (i : ℤ) (c : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalInverseT φ (AddMonoidAlgebra.single i c) = c * φ (AddMonoidAlgebra.single (-i) 1) := by
  show AddMonoidAlgebra.lift R R ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.inverseTCharacter φ) (AddMonoidAlgebra.single i c) = _
  rw [AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

end

section
variable {X : Scheme.{u}} {U : X.Opens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.eq_zero_of_natCast_mul_eq_zero [IsReduced X] (hU : IsAffineOpen U) (n : ℕ) (hn : ∀ x : X, ((n : ℕ) : X.presheaf.stalk x) ≠ 0)
    (x : Γ(X, U)) (hx : (n : Γ(X, U)) * x = 0) : x = 0 := by
  apply IsNilpotent.eq_zero
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  by_contra hxJ
  let P : Spec Γ(X, U) := (⟨J, hJ⟩ : PrimeSpectrum Γ(X, U))
  have hy : hU.fromSpec P ∈ U := by
    have : hU.fromSpec P ∈ Set.range hU.fromSpec := ⟨P, rfl⟩
    rwa [hU.range_fromSpec] at this
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hU.fromSpec P, hy⟩ : U)
  haveI hloc := hU.isLocalization_stalk' P hy
  have hu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec P)) x) :=
    @IsLocalization.map_units _ _ P.asIdeal.primeCompl _ _ _ hloc (⟨x, hxJ⟩ : P.asIdeal.primeCompl)
  apply hn (hU.fromSpec P)
  have h2 := congrArg (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec P))) hx
  rw [map_mul, map_natCast, map_zero] at h2
  exact (hu.mul_left_eq_zero).mp h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.natCast_stalk_ne_zero_of_nonZeroDivisor (hU : IsAffineOpen U) (n : ℕ) (hn : ∀ x : Γ(X, U), (n : Γ(X, U)) * x = 0 → x = 0)
    (z : X) (hz : z ∈ U) : ((n : ℕ) : X.presheaf.stalk z) ≠ 0 := by
  let P := hU.primeIdealOf ⟨z, hz⟩
  have hPz : hU.fromSpec P = z := hU.fromSpec_primeIdealOf ⟨z, hz⟩
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hU.fromSpec P, hPz ▸ hz⟩ : U)
  haveI hloc := hU.isLocalization_stalk' P (hPz ▸ hz)
  intro h0
  have h1 : algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec P)) (n : Γ(X, U)) = 0 := by
    rw [map_natCast]
    have : ∀ w (e : w = z), ((n : ℕ) : X.presheaf.stalk w) = 0 := by
      intro w e; subst e; exact h0
    exact this _ hPz
  obtain ⟨⟨s, hs⟩, hs0⟩ := (@IsLocalization.map_eq_zero_iff _ _ P.asIdeal.primeCompl _ _ _ hloc _).mp h1
  have : s = 0 := hn s (by rw [mul_comm]; exact hs0)
  exact hs (this ▸ P.asIdeal.zero_mem)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LaurentReducedness
