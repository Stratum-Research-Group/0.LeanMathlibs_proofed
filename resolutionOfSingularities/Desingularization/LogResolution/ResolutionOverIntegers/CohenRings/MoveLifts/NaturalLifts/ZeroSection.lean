import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem constantCoeff_mk_eq_of_eval₂Hom_sub_mem_pow (G : NaturalPolydiscAlgebra p B N S₁) (M : ℕ) (y y' : MvPolynomial (Fin nB) S)
    (h : MvPolynomial.eval₂Hom G.ι₁ G.bv y - MvPolynomial.eval₂Hom G.ι₁ G.bv y' ∈
      Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M) :
    Ideal.Quotient.mk (Ideal.span {(p : S), C.monomial} ^ M) (MvPolynomial.constantCoeff y) =
      Ideal.Quotient.mk (Ideal.span {(p : S), C.monomial} ^ M) (MvPolynomial.constantCoeff y') := by
  rw [← map_sub] at h
  have h1 := G.c3inj M (y - y') h
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.constantCoeff (R := S) (σ := Fin nB)) h1
  rw [Ideal.map_pow, Ideal.map_span] at h2
  have h3 : (MvPolynomial.constantCoeff (R := S) (σ := Fin nB)) ''
      ({(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} : Set _) = {(p : S), C.monomial} := by
    rw [Set.image_pair, map_natCast, MvPolynomial.constantCoeff_C]
  rw [h3, map_sub] at h2
  exact Ideal.Quotient.eq.mpr h2

noncomputable def zeroSectionModFun (G : NaturalPolydiscAlgebra p B N S₁) (M : ℕ) (z : S₁) : S ⧸ Ideal.span {(p : S), C.monomial} ^ M :=
  Ideal.Quotient.mk _ (MvPolynomial.constantCoeff (Classical.choose (G.c3 M z)))

theorem zeroSectionModFun_eq_of_sub_mem_pow (G : NaturalPolydiscAlgebra p B N S₁) (M : ℕ) (z : S₁) (y : MvPolynomial (Fin nB) S)
    (hy : z - MvPolynomial.eval₂Hom G.ι₁ G.bv y ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M) :
    zeroSectionModFun G M z = Ideal.Quotient.mk _ (MvPolynomial.constantCoeff y) := by
  apply constantCoeff_mk_eq_of_eval₂Hom_sub_mem_pow G M
  have h0 := Classical.choose_spec (G.c3 M z)
  have e : MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 M z)) - MvPolynomial.eval₂Hom G.ι₁ G.bv y =
      (z - MvPolynomial.eval₂Hom G.ι₁ G.bv y) - (z - MvPolynomial.eval₂Hom G.ι₁ G.bv (Classical.choose (G.c3 M z))) := by
    ring
  rw [e]
  exact Ideal.sub_mem _ hy h0

noncomputable def zeroSectionMod (G : NaturalPolydiscAlgebra p B N S₁) (M : ℕ) : S₁ →+* S ⧸ Ideal.span {(p : S), C.monomial} ^ M where
  toFun := zeroSectionModFun G M
  map_one' := by
    rw [zeroSectionModFun_eq_of_sub_mem_pow G M 1 1 (by simp), map_one, map_one]
  map_mul' := fun z w => by
    set yz := Classical.choose (G.c3 M z)
    set yw := Classical.choose (G.c3 M w)
    have hz : z - MvPolynomial.eval₂Hom G.ι₁ G.bv yz ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M :=
      Classical.choose_spec (G.c3 M z)
    have hw : w - MvPolynomial.eval₂Hom G.ι₁ G.bv yw ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M :=
      Classical.choose_spec (G.c3 M w)
    have hzw : z * w - MvPolynomial.eval₂Hom G.ι₁ G.bv (yz * yw) ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M := by
      have e : z * w - MvPolynomial.eval₂Hom G.ι₁ G.bv (yz * yw) =
          (z - MvPolynomial.eval₂Hom G.ι₁ G.bv yz) * w +
            MvPolynomial.eval₂Hom G.ι₁ G.bv yz * (w - MvPolynomial.eval₂Hom G.ι₁ G.bv yw) := by
        rw [map_mul]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hz) (Ideal.mul_mem_left _ _ hw)
    rw [zeroSectionModFun_eq_of_sub_mem_pow G M _ _ hzw, map_mul, map_mul]
    rfl
  map_zero' := by
    rw [zeroSectionModFun_eq_of_sub_mem_pow G M 0 0 (by simp), map_zero, map_zero]
  map_add' := fun z w => by
    set yz := Classical.choose (G.c3 M z)
    set yw := Classical.choose (G.c3 M w)
    have hz : z - MvPolynomial.eval₂Hom G.ι₁ G.bv yz ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M :=
      Classical.choose_spec (G.c3 M z)
    have hw : w - MvPolynomial.eval₂Hom G.ι₁ G.bv yw ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M :=
      Classical.choose_spec (G.c3 M w)
    have hzw : z + w - MvPolynomial.eval₂Hom G.ι₁ G.bv (yz + yw) ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M := by
      have e : z + w - MvPolynomial.eval₂Hom G.ι₁ G.bv (yz + yw) =
          (z - MvPolynomial.eval₂Hom G.ι₁ G.bv yz) + (w - MvPolynomial.eval₂Hom G.ι₁ G.bv yw) := by
        rw [map_add]; ring
      rw [e]
      exact Ideal.add_mem _ hz hw
    rw [zeroSectionModFun_eq_of_sub_mem_pow G M _ _ hzw, map_add, map_add]
    rfl

theorem zeroSectionMod_eq_of_sub_mem_pow (G : NaturalPolydiscAlgebra p B N S₁) (M : ℕ) (z : S₁) (y : MvPolynomial (Fin nB) S)
    (hy : z - MvPolynomial.eval₂Hom G.ι₁ G.bv y ∈ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ M) :
    zeroSectionMod G M z = Ideal.Quotient.mk _ (MvPolynomial.constantCoeff y) :=
  zeroSectionModFun_eq_of_sub_mem_pow G M z y hy

theorem factorPow_comp_zeroSectionMod (G : NaturalPolydiscAlgebra p B N S₁) {m M : ℕ} (hle : m ≤ M) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : S), C.monomial}) hle).comp (zeroSectionMod G M) = zeroSectionMod G m := by
  ext z
  have hz := Classical.choose_spec (G.c3 M z)
  rw [RingHom.comp_apply, zeroSectionMod_eq_of_sub_mem_pow G m z _ (Ideal.pow_le_pow_right hle hz)]
  rfl

noncomputable def zeroSection (G : NaturalPolydiscAlgebra p B N S₁) : S₁ →+* S :=
  haveI : IsAdicComplete (Ideal.span {(p : S), C.monomial}) S := C.complete
  IsAdicComplete.liftRingHom (Ideal.span {(p : S), C.monomial}) (zeroSectionMod G) (fun hle => factorPow_comp_zeroSectionMod G hle)

theorem mk_zeroSection (G : NaturalPolydiscAlgebra p B N S₁) (M : ℕ) (z : S₁) :
    Ideal.Quotient.mk (Ideal.span {(p : S), C.monomial} ^ M) (zeroSection G z) = zeroSectionMod G M z := by
  have : IsAdicComplete (Ideal.span {(p : S), C.monomial}) S := C.complete
  exact IsAdicComplete.mk_liftRingHom _ _ _ M z

theorem eq_of_forall_mk_pow_eq (a b : S)
    (h : ∀ M, Ideal.Quotient.mk (Ideal.span {(p : S), C.monomial} ^ M) a = Ideal.Quotient.mk (Ideal.span {(p : S), C.monomial} ^ M) b) :
    a = b := by
  have : IsAdicComplete (Ideal.span {(p : S), C.monomial}) S := C.complete
  have hf := IsHausdorff.funext' (R := Unit) (Ideal.span {(p : S), C.monomial}) (f := fun _ => a) (g := fun _ => b)
    (fun M _ => h M)
  exact congrFun hf ()

theorem zeroSection_eval₂Hom (G : NaturalPolydiscAlgebra p B N S₁) (y : MvPolynomial (Fin nB) S) :
    zeroSection G (MvPolynomial.eval₂Hom G.ι₁ G.bv y) = MvPolynomial.constantCoeff y := by
  refine eq_of_forall_mk_pow_eq (C := C) _ _ (fun M => ?_)
  rw [mk_zeroSection, zeroSectionMod_eq_of_sub_mem_pow G M _ y (by simp)]

theorem zeroSection_chartMap (G : NaturalPolydiscAlgebra p B N S₁) (s : S) : zeroSection G (G.ι₁ s) = s := by
  simpa using zeroSection_eval₂Hom G (MvPolynomial.C s)

theorem zeroSection_polydiscVar (G : NaturalPolydiscAlgebra p B N S₁) (i : Fin nB) : zeroSection G (G.bv i) = 0 := by
  simpa using zeroSection_eval₂Hom G (MvPolynomial.X i)

noncomputable def zeroSectionModMonomial (G : NaturalPolydiscAlgebra p B N S₁) : S₁ →+* S ⧸ Ideal.span {C.definingEquation p} :=
  (Ideal.Quotient.mk _).comp (zeroSection G)

theorem zeroSectionModMonomial_chartMap (G : NaturalPolydiscAlgebra p B N S₁) (s : S) : zeroSectionModMonomial G (G.ι₁ s) = Ideal.Quotient.mk _ s := by
  simp [zeroSectionModMonomial, zeroSection_chartMap]

theorem zeroSectionModMonomial_polydiscVar (G : NaturalPolydiscAlgebra p B N S₁) (i : Fin nB) : zeroSectionModMonomial G (G.bv i) = 0 := by
  simp [zeroSectionModMonomial, zeroSection_polydiscVar]

theorem zeroSectionModMonomial_naturalEquation (G : NaturalPolydiscAlgebra p B N S₁) : zeroSectionModMonomial G G.FFn = 0 := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range (zeroSectionModMonomial G) _ (fun i => by rw [map_mul, zeroSectionModMonomial_polydiscVar, mul_zero]) G.hFFmod
  rw [map_sub, zeroSectionModMonomial_chartMap, sub_eq_zero] at h
  rw [h, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

noncomputable def zeroSectionQuotient (G : NaturalPolydiscAlgebra p B N S₁) : S₁ ⧸ Ideal.span {G.FFn} →+* S ⧸ Ideal.span {C.definingEquation p} :=
  Ideal.Quotient.lift _ (zeroSectionModMonomial G) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, zeroSectionModMonomial_naturalEquation, mul_zero])

theorem zeroSectionQuotient_mk (G : NaturalPolydiscAlgebra p B N S₁) (z : S₁) : zeroSectionQuotient G (Ideal.Quotient.mk _ z) = zeroSectionModMonomial G z := rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection
