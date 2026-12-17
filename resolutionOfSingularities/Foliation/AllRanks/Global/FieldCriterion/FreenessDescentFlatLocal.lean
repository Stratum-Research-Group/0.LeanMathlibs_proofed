import Mathlib

namespace Foliation.AllRanks.Global.FieldCriterion

open Module TensorProduct

theorem free_of_free_baseChange_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [Algebra R S] [Module.Flat R S] [IsLocalHom (algebraMap R S)] (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Free S (S ⊗[R] M)] :
    Module.Free R M ∧ finrank R M = finrank S (S ⊗[R] M) := by
  haveI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
  haveI : Module.Free R M := Module.free_of_flat_of_isLocalRing
  exact ⟨inferInstance, (Module.finrank_baseChange).symm⟩

theorem free_of_isBaseChange_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] [Algebra R S] [Module.Flat R S] [IsLocalHom (algebraMap R S)] {M N : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[R] N) (hf : IsBaseChange S f) [Module.Free S N] :
    Module.Free R M ∧ finrank R M = finrank S N := by
  haveI : Module.Free S (S ⊗[R] M) := Module.Free.of_equiv hf.equiv.symm
  obtain ⟨h1, h2⟩ := free_of_free_baseChange_of_isLocalHom (R := R) (S := S) M
  exact ⟨h1, h2.trans hf.equiv.finrank_eq⟩

end Foliation.AllRanks.Global.FieldCriterion
