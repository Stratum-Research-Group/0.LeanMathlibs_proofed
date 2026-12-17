import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DegreeBound
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.IndependenceOfCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.NoetherianAndFlat
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.QuasiFiniteCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.RegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DimensionFormula
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.eq_zero_of_p_mul_eq_zero {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T : Type*}
    [CommRing T] [Algebra Λ T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) (p : ℕ) [hp : Fact p.Prime]
    (y : T) (hy : (p : T) * y = 0) : y = 0 := by
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.flat_coordinates M C hft
  have hreg : IsSMulRegular T (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin n) ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (by
      rw [ne_eq, MvPolynomial.C_eq_zero]; exact_mod_cast hp.out.ne_zero))
  apply hreg
  change C.τ (MvPolynomial.C (p : ℤ)) * y = C.τ (MvPolynomial.C (p : ℤ)) * 0
  rw [mul_zero, show (MvPolynomial.C (p : ℤ) : MvPolynomial (Fin n) ℤ) = (p : MvPolynomial (Fin n) ℤ) by simp,
    map_natCast, hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.equation_mem_of_p_mem_of_monomial_mem {n : ℕ} {T : Type*} [CommRing T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (p : ℕ) (r : Ideal T) (hpr : (p : T) ∈ r)
    (hx : (∏ i, C.coord i ^ C.α i) ∈ r) : C.equation p ∈ r :=
  r.sub_mem hpr (r.mul_mem_right _ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraMap_injective_of_p_ne_zero {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T D : Type*}
    [CommRing T] [CommRing D] [IsDomain D] [Algebra Λ T] [Algebra Λ D]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (p : ℕ) [hp : Fact p.Prime] (r : Ideal T) [r.IsPrime] (hpr : (p : T) ∈ r)
    (hx : (∏ i, C.coord i ^ C.α i) ∈ r) (γ : T →ₐ[Λ] D)
    (hker : ∀ y, γ y = 0 → ∃ m ∉ r, m * y ∈ Ideal.span {C.equation p}) (hpD : γ (p : T) ≠ 0) :
    Function.Injective (algebraMap Λ D) := by
  have hFr : Ideal.span {C.equation p} ≤ r := (Ideal.span_singleton_le_iff_mem r).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.equation_mem_of_p_mem_of_monomial_mem C p r hpr hx)
  have hzr : ∀ k : ℕ, (k : D) = 0 → (k : T) ∈ r := by
    intro k hk
    obtain ⟨m, hm, hmk⟩ := hker (k : T) (by rw [map_natCast]; exact hk)
    exact ((Ideal.IsPrime.mem_or_mem ‹_› (hFr hmk)).resolve_left hm)
  haveI : CharZero D := by
    obtain ⟨q, hq⟩ := CharP.exists D
    rcases CharP.char_is_prime_or_zero D q with hq' | rfl
    · exfalso
      have hqp : q ≠ p := by
        rintro rfl
        exact hpD (by rw [map_natCast]; exact CharP.cast_eq_zero D q)
      have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by
          rw [Int.gcd_natCast_natCast]; exact (Nat.coprime_primes hp.out hq').mpr hqp.symm)
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a * p + b * q : ℤ) : T) ∈ r := by
        push_cast
        exact r.add_mem (r.mul_mem_left _ hpr) (r.mul_mem_left _ (hzr q (CharP.cast_eq_zero D q)))
      rw [hab, Int.cast_one] at h1
      exact Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr h1)
    · exact CharP.charP_to_charZero D
  rw [injective_iff_map_eq_zero]
  intro x hx0
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  have h1 := IsLocalization.mk'_spec Λ a m
  have h2 : (a : D) = 0 := by
    have := congrArg (algebraMap Λ D) h1
    rw [map_mul, hx0, zero_mul, algebraMap_int_eq, eq_intCast, map_intCast] at this
    exact this.symm
  have ha : a = 0 := by exact_mod_cast h2
  show IsLocalization.mk' Λ a m = 0
  rw [ha, IsLocalization.mk'_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.trdeg_eq_dim_sub_one {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T D : Type*}
    [CommRing T] [CommRing D] [IsDomain D] [Algebra Λ T] [Algebra Λ D]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) (p : ℕ) [hp : Fact p.Prime]
    (r : Ideal T) [r.IsPrime] (hpr : (p : T) ∈ r) (hx : (∏ i, C.coord i ^ C.α i) ∈ r) (γ : T →ₐ[Λ] D)
    (hker : ∀ y, γ y = 0 ↔ ∃ m ∉ r, m * y ∈ Ideal.span {C.equation p}) (hunit : ∀ m ∉ r, γ m ≠ 0)
    (hfrac : ∀ b : D, ∃ y m : T, m ∉ r ∧ γ m * b = γ y) (hpD : γ (p : T) ≠ 0) :
    Algebra.trdeg Λ D = ((n - 1 : ℕ) : Cardinal) := by
  obtain ⟨l, hl1, hlr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_coord_mem_of_boundaryMonomial_mem C r hx
  have hinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraMap_injective_of_p_ne_zero M C p r hpr hx γ (fun y hy => (hker y).mp hy) hpD
  haveI : Nontrivial Λ := (algebraMap Λ D).domain_nontrivial
  have hind := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraicIndependent_coords_of_mem_prime M C hft p r hpr l hl1 hlr γ (fun y hy => (hker y).mp hy) hpD
  have hlow : ((n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Λ D := by
    have h := hind.lift_cardinalMk_le_trdeg
    have hc : Fintype.card {j : Fin n // j ≠ l} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Cardinal.mk_fintype, hc] at h
    simpa using h
  have h0M : (0 : ℤ) ∉ M := by
    intro h0
    have hu := (IsLocalization.map_units Λ (⟨0, h0⟩ : M)).map (algebraMap Λ D)
    simp at hu
  have hZ : Function.Injective (Int.castRingHom Λ) := by
    rw [← algebraMap_int_eq]
    exact IsLocalization.injective Λ (le_nonZeroDivisors_of_noZeroDivisors h0M)
  obtain ⟨c, hc0, m, hm, hcm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_nonzero_poly_mul_mem_span_equation M C hft p r hx
  have hup := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.trdeg_lt_of_poly_eq_zero hinj hZ C γ.toRingHom r hunit hfrac c hc0 ((hker _).mpr ⟨m, hm, hcm⟩)
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (hup.trans ((Cardinal.natCast_lt_aleph0 (n := n))))
  rw [hk] at hup hlow ⊢
  have h1 : k < n := by exact_mod_cast hup
  have h2 : n - 1 ≤ k := by exact_mod_cast hlow
  congr 1
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DimensionFormula
