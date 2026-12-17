import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

def ExistsEtaleFrobeniusLift : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (IS : Ideal A) (d : ℕ) (t : Fin d → A)
    (e m : ℕ), IS.IsPrime → Algebra.Smooth k (A ⧸ IS) →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale →
    m ≤ p ^ e →
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra k A') (_ : IsScalarTower k A A'),
      Algebra.Etale A A' ∧
      Function.Bijective (Ideal.Quotient.lift IS
        ((Ideal.Quotient.mk (IS.map (algebraMap A A'))).comp (algebraMap A A'))
        (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ h))) ∧
      ∃ σ : powerSubalgebra k IS (p ^ e) →ₐ[k] A',
        ∀ x : A, σ ⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ - algebraMap A A' (x ^ (p ^ e)) ∈ (IS.map (algebraMap A A')) ^ m

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
