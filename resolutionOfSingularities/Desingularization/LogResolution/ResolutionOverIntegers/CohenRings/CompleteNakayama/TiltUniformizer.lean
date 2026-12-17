import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionOnPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltIntegralClosureOfNormBound
universe u

variable {p : ℕ} [hp : Fact p.Prime]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem quotient_mk_coord_ne_zero {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    [Nontrivial (S ⧸ Ideal.span {(p : S)})] (i : Fin n) :
    Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.coord i) ≠ 0 := by
  intro hti
  have hp1 : 1 < p := hp.out.one_lt
  obtain ⟨c, -, hu⟩ := C.fpair.2.2 0
  let ei : Fin n → Fin p := fun j => if j = i then ⟨1, hp1⟩ else ⟨0, hp.out.pos⟩
  let c1 : (Fin n → Fin p) → S ⧸ Ideal.span {(p : S)} := fun β => if β = ei then 1 else 0
  have hmono : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial
      (fun j => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.τ (MvPolynomial.X j))) ei = 0 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hei : ((ei i : Fin p) : ℕ) = 1 := by simp [ei]
    rw [hei, pow_one]
    exact hti
  have h1 : (0 : S ⧸ Ideal.span {(p : S)}) = ∑ β, c1 β ^ p * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial
      (fun j => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.τ (MvPolynomial.X j))) β := by
    rw [Finset.sum_eq_single ei]
    · simp [c1, hmono]
    · intro β _ hβ
      simp [c1, hβ, zero_pow hp.out.ne_zero]
    · intro h
      exact absurd (Finset.mem_univ ei) h
  have h0 : (0 : S ⧸ Ideal.span {(p : S)}) =
      ∑ β, (0 : (Fin n → Fin p) → S ⧸ Ideal.span {(p : S)}) β ^ p *
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial
        (fun j => Ideal.Quotient.mk (Ideal.span {(p : S)}) (C.τ (MvPolynomial.X j))) β := by
    simp [zero_pow hp.out.ne_zero]
  have e := (hu c1 h1).trans (hu 0 h0).symm
  have hce := congrFun e ei
  simp [c1] at hce

theorem tiltUniformizer_ne_zero (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) : ((D.πRb : D.Rb) : Kb) ≠ 0 := by
  intro h0
  have hπ : D.πRb = 0 := Subtype.ext h0
  have hx0 : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) D.C.monomial = 0 := by
    rw [← D.hπb, hπ, map_zero]
  have hinj : Function.Injective D.ιb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, hz⟩ := (D.modπb 1).2 x ⟨0, by rw [hx, mul_zero, map_zero]⟩
    rw [hz, hπ, zero_pow one_ne_zero, zero_mul]
  have hsurj : Function.Surjective D.ιb := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, yy, hx⟩ := (D.modπb 1).1 s
    refine ⟨x, ?_⟩
    rw [pow_one, map_mul, hx0, zero_mul, sub_eq_zero] at hx
    exact hx.symm
  have : IsDomain (D.S ⧸ Ideal.span {(p : D.S)}) :=
    (RingEquiv.ofBijective D.ιb ⟨hinj, hsurj⟩).symm.toMulEquiv.isDomain
  have hprod : ∏ i, (Ideal.Quotient.mk (Ideal.span {(p : D.S)}) (D.C.coord i)) ^ D.C.α i = 0 := by
    rw [← hx0]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial
    simp [map_prod, map_pow]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hprod
  exact quotient_mk_coord_ne_zero D.C i (by
    by_contra hne
    exact pow_ne_zero _ hne hi)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltIntegralClosureOfNormBound
