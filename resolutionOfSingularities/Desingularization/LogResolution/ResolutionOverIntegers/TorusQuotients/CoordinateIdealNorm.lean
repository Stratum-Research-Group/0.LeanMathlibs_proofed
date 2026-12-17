import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
universe u

theorem mem_of_forall_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {x : K}
    (h : ∀ R ∈ spec A, x ∈ R) : x ∈ A := by
  let I : Ideal A :=
    { carrier := {b | (b : K) * x ∈ A}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : A) : K) * x ∈ A
        push_cast
        rw [add_mul]
        exact add_mem ha hb
      zero_mem' := by
        show ((0 : A) : K) * x ∈ A
        simp
      smul_mem' := fun c b hb => by
        show ((c * b : A) : K) * x ∈ A
        push_cast
        rw [mul_assoc]
        exact mul_mem c.2 hb }
  by_cases hI : I = ⊤
  · have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h1
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨a, b, hb, hx⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization.mem_localizationAt_iff hM.isPrime).1 (h _ ⟨M, hM.isPrime, rfl⟩)
    exfalso
    apply hb
    apply hIM
    show (b : K) * x ∈ A
    rw [hx, mul_div_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization.coe_ne_zero_of_not_mem hb)]
    exact a.2

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices
