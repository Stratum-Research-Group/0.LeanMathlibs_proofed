import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ZeroSection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem monomial_dvd_baseMonomialPow (hN : 1 ≤ N) : (∏ k, C.coord k ^ C.α k) ∣ baseMonomialPow p B N := by
  have h1 : (∏ i, CB.coord i ^ (N * CB.α i)) = (∏ i, CB.coord i ^ CB.α i) ^ N := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl (fun i _ => ?_); rw [mul_comm, pow_mul]
  show (∏ k, C.coord k ^ C.α k) ∣ B.L.Φ (∏ i, CB.coord i ^ (N * CB.α i))
  rw [h1, map_pow, B.L.hπ, mul_pow]
  exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _

theorem mk_monomial : (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k}) (∏ k, C.coord k ^ C.α k)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem mk_p : (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k}) (p : S)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem mk_definingEquation : (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ k, C.coord k ^ C.α k}) (C.definingEquation p)) = 0 := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, mk_monomial, mk_p, zero_mul, sub_zero]

noncomputable abbrev reducePoly : MvPolynomial (Fin nB) S →+* MvPolynomial (Fin nB) (QuotientPMonomial p C) :=
  MvPolynomial.map (Ideal.Quotient.mk _)

theorem reduction_eq_of_eval₂Hom_sub_mem (G : NaturalPolydiscAlgebra p B N S₁) (y y' : MvPolynomial (Fin nB) S)
    (h : MvPolynomial.eval₂Hom G.ι₁ G.bv y - MvPolynomial.eval₂Hom G.ι₁ G.bv y' ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ 1) :
    reducePoly (C := C) y = reducePoly (C := C) y' := by
  rw [pow_one, ← map_sub] at h
  have h1 := G.c3inj 1 (y - y') (by rwa [pow_one])
  rw [pow_one] at h1
  rw [← sub_eq_zero, ← map_sub]
  have hle : Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} ≤ RingHom.ker (reducePoly (C := C)) := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, ← map_natCast (MvPolynomial.C : S →+* MvPolynomial (Fin nB) S) p,
        MvPolynomial.map_C, mk_p, MvPolynomial.C_0]
    · rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.map_C, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, mk_monomial, MvPolynomial.C_0]
  exact hle h1

noncomputable def toReducedPoly (G : NaturalPolydiscAlgebra p B N S₁) (_hN : 1 ≤ N) : S₁ →+* MvPolynomial (Fin nB) (QuotientPMonomial p C) where
  toFun z := reducePoly (C := C) (Classical.choose (G.c3 1 z))
  map_one' := by
    have h0 := Classical.choose_spec (G.c3 1 1)
    rw [← reduction_eq_of_eval₂Hom_sub_mem G 1 _ (by simpa using h0), map_one]
  map_mul' := fun z w => by
    have hz := Classical.choose_spec (G.c3 1 z)
    have hw := Classical.choose_spec (G.c3 1 w)
    have hzw := Classical.choose_spec (G.c3 1 (z * w))
    rw [← map_mul]
    apply reduction_eq_of_eval₂Hom_sub_mem G
    have : MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 (z * w))) -
        MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 z) * Classical.choose (G.c3 1 w)) =
        (z - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 z))) * w +
          MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 z)) *
            (w - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 w))) -
          (z * w - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 (z * w)))) := by
      rw [map_mul]; ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hz) (Ideal.mul_mem_left _ _ hw)) hzw
  map_zero' := by
    have h0 := Classical.choose_spec (G.c3 1 0)
    rw [← reduction_eq_of_eval₂Hom_sub_mem G 0 _ (by simpa using h0), map_zero]
  map_add' := fun z w => by
    have hz := Classical.choose_spec (G.c3 1 z)
    have hw := Classical.choose_spec (G.c3 1 w)
    have hzw := Classical.choose_spec (G.c3 1 (z + w))
    rw [← map_add]
    apply reduction_eq_of_eval₂Hom_sub_mem G
    have : MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 (z + w))) -
        MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 z) + Classical.choose (G.c3 1 w)) =
        (z - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 z))) +
          (w - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 w))) -
          (z + w - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 1 (z + w)))) := by
      rw [map_add]; ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.add_mem _ hz hw) hzw

theorem toReducedPoly_eval₂Hom (G : NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (y : MvPolynomial (Fin nB) S) :
    toReducedPoly G hN (MvPolynomial.eval₂Hom G.ι₁ G.bv y) = reducePoly (C := C) y := by
  have h0 := Classical.choose_spec (G.c3 1 (MvPolynomial.eval₂Hom G.ι₁ G.bv y))
  exact (reduction_eq_of_eval₂Hom_sub_mem G y _ h0).symm

theorem toReducedPoly_chartMap (G : NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (s : S) :
    toReducedPoly G hN (G.ι₁ s) = MvPolynomial.C (Ideal.Quotient.mk _ s) := by
  simpa using toReducedPoly_eval₂Hom G hN (MvPolynomial.C s)

theorem φ_polydiscVar (G : NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) (i : Fin nB) : toReducedPoly G hN (G.bv i) = MvPolynomial.X i := by
  simpa using toReducedPoly_eval₂Hom G hN (MvPolynomial.X i)

theorem φ_naturalEquation (G : NaturalPolydiscAlgebra p B N S₁) (hN : 1 ≤ N) : toReducedPoly G hN G.FFn = 0 := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range (toReducedPoly G hN) _
    (fun i => by rw [map_mul, map_mul, toReducedPoly_chartMap, mk_monomial]; simp) G.hFFmod
  rw [map_sub, toReducedPoly_chartMap, mk_definingEquation, map_zero, sub_zero] at h
  exact h

noncomputable def zeroSectionAway (G : NaturalPolydiscAlgebra p B N S₁) (g : S₁) (hg : zeroSectionModMonomial G g = 1) :
    Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) →+* S ⧸ Ideal.span {C.definingEquation p} :=
  IsLocalization.Away.lift (S := Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g))
    (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) (g := zeroSectionQuotient G) (by rw [zeroSectionQuotient_mk, hg]; exact isUnit_one)

theorem zeroSectionAway_algebraMap_mk (G : NaturalPolydiscAlgebra p B N S₁) (g : S₁) (hg : zeroSectionModMonomial G g = 1) (z : S₁) :
    zeroSectionAway G g hg (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)) = zeroSectionModMonomial G z := by
  rw [zeroSectionAway, IsLocalization.Away.lift_eq, zeroSectionQuotient_mk]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection
