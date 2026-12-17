import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GermGluingNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem idealAdd_comm (I J : IdealSheaf Λ K) : idealAdd I J = idealAdd J I := by
  funext R
  unfold idealAdd
  rw [Set.union_comm]

theorem gluedSumIdeal_swap (B1 B2 α β : IdealSheaf Λ K) (M : ℕ) : IdealGluing.gluedSumIdeal B2 B1 β α M = IdealGluing.gluedSumIdeal B1 B2 α β M := by
  unfold IdealGluing.gluedSumIdeal
  rw [idealAdd_comm]

theorem gluingIdeal_comm {F : EquivariantBoundaryVariety Λ K 0} (α β : IdealSheaf Λ K) : IdealGluing.gluingIdeal F β α = IdealGluing.gluingIdeal F α β := by
  unfold IdealGluing.gluingIdeal
  rw [NormSphereGermAxioms.idealMul_comm β α, idealAdd_comm β (idealMul α F.π), idealAdd_comm (idealMul β F.π) α,
    NormSphereGermAxioms.idealMul_comm (idealAdd (idealMul α F.π) β)]

theorem isMutuallyBoundedAt_congr {F : EquivariantBoundaryVariety Λ K 0} {I I' : IdealSheaf Λ K} (e : I = I') (h : F.IsAdmissibleIdeal F.X I) (h' : F.IsAdmissibleIdeal F.X I')
    (s : StableModel F) (w : NormSphere F) (H : IdealGluing.IsMutuallyBoundedAt ⟨I, h⟩ s w) : IdealGluing.IsMutuallyBoundedAt ⟨I', h'⟩ s w := by
  subst e
  exact H

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
