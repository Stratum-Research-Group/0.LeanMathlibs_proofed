import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogDerivation
universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

theorem exists_pow_monomial_smul_mem_of_subring (C : StrictLogChart p n S) {A : Type v} [CommRing A] {πI : Ideal A} (fch : ChartOfAffine C A πI)
    (N : Submodule (S ⧸ Ideal.span {C.definingEquation p}) (Fin n → S ⧸ Ideal.span {C.definingEquation p}))
    (hFF : derivVector (C.definingEquation p) (C.logDerivation Fact.out) (C.definingEquation p) ∈ N) (img : Subring A)
    (himg : ∀ z ∈ img, PowSmulDerivMem (D := C.logDerivation Fact.out) N (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial) 0 (fch.ι z))
    (ϖA : A) (hϖ : fch.ι ϖA = Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial) (gs : Finset A)
    (hgen : Subring.closure ((img : Set A) ∪ (gs : Set A)) = ⊤)
    (hloc : ∀ h ∈ gs, ∀ q : Ideal A, q.IsPrime → ϖA ∉ q → ∃ G' ∈ img, G' ∉ q ∧ G' * h ∈ img) :
    ∃ a' : ℕ, ∀ v : Fin n → S ⧸ Ideal.span {C.definingEquation p}, (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial) ^ a' • v ∈ N := by
  haveI := C.noeth
  obtain ⟨a1, ha1⟩ := exists_forall_powSmulDerivMem hFF fch.ι _ ϖA hϖ img himg gs hgen hloc
  refine ⟨a1 + 1, pow_succ_smul_mem_of_forall_powSmulDerivMem hFF C.monomial (mk_mem_jacobson_bot_of_isAdicComplete C.complete (monomial_mem_span_natCast_prod_coordMap_pow C) _) fch.ι a1 ha1 C.coord C.logFactor
    (fun k => (C.α k : S)) (fun k j => C.logDerivation_coord Fact.out k j) (exists_monomial_eq_logFactor_mul C) (logDerivation_monomial C Fact.out)
    (fun m s => (fch.modπ m).1 s)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound
