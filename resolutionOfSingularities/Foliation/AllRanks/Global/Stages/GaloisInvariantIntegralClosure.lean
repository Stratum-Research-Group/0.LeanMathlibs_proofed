import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionExists

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {R K N : Type u} [CommRing R] [IsDomain R] [Field K] [Field N] [Algebra R K] [IsFractionRing R K]
  [IsIntegrallyClosed R] [Algebra K N] [Algebra R N] [IsScalarTower R K N]

instance instSMulCommClassGaloisGroup : SMulCommClass (N ≃ₐ[K] N) R N where
  smul_comm g r x := by
    show g (r • x) = r • g x
    rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]

theorem isInvariant_integralClosure_galois [IsGalois K N] [FiniteDimensional K N] :
    Algebra.IsInvariant R (integralClosure R N) (N ≃ₐ[K] N) := by
  refine ⟨fun x hx => ?_⟩
  have hfix : ∀ g : N ≃ₐ[K] N, g (x : N) = x := fun g => congrArg Subtype.val (hx g)
  obtain ⟨y, hy0⟩ := (IsGalois.mem_bot_iff_fixed (F := K) (E := N) (x : N)).2 hfix
  have hy : algebraMap K N y = x := hy0
  have hyi : IsIntegral R y := by
    have hx2 : IsIntegral R (algebraMap K N y) := by rw [hy]; exact x.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K N) (algebraMap K N).injective).1 hx2
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyi
  refine ⟨r, Subtype.ext ?_⟩
  show algebraMap R N r = x
  rw [IsScalarTower.algebraMap_apply R K N, hr, hy]

end Foliation.AllRanks.Global.Stages
