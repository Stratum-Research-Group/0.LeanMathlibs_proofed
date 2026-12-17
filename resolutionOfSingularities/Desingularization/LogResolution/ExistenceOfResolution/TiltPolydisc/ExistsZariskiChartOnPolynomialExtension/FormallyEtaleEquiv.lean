import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.FormallyEtaleEquiv
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ringEquiv_formallyEtale {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) : e.toRingHom.FormallyEtale := by
  letI := e.toRingHom.toAlgebra
  let e' : A ≃ₐ[A] B := { e with commutes' := fun _ => rfl }
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_equiv e'
  exact RingHom.formallyEtale_algebraMap.2 this

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.FormallyEtaleEquiv
