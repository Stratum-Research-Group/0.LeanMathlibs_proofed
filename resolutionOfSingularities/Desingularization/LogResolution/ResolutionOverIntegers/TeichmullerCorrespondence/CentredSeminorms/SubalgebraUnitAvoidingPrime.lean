import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.InvertibleMonomialPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent

universe u

theorem coe_ne_zero_of_isUnit {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh] {R : Subalgebra Λ Kh} {z : R}
    (hz : IsUnit z) : (z : Kh) ≠ 0 := by
  intro h
  obtain ⟨u, rfl⟩ := hz
  have := congrArg (fun z : R => (z : Kh)) u.mul_inv
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, h, zero_mul] at this
  exact zero_ne_one this

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent
