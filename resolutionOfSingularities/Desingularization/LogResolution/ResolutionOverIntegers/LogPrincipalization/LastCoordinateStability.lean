import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PulledCoordinateIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem mem_of_forall_mem_spec {A : Subalgebra k K} {x : K} (h : ∀ R ∈ spec A, x ∈ R) : x ∈ A := by
  let I : Ideal A :=
    { carrier := {a | (a : K) * x ∈ A}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] at ha hb ⊢
        exact A.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at ha ⊢
        exact A.mul_mem c.2 ha }
  by_cases h1 : (1 : A) ∈ I
  · have : ((1 : A) : K) * x ∈ A := h1
    simpa using this
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I ((Ideal.ne_top_iff_one I).2 h1)
    have hx := h (localizationAt A m) ⟨m, hm.isPrime, rfl⟩
    obtain ⟨a, b, hb, e⟩ := (MonomialHull.mem_localizationAt_iff hm.isPrime).1 hx
    have hb0 := MonomialHull.coe_ne_zero_of_not_mem hb
    exfalso
    apply hb (hIm _)
    show (b : K) * x ∈ A
    rw [e, mul_div_cancel₀ _ hb0]
    exact a.2
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
