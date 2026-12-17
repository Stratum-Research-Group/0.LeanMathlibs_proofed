import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem restrictToSubfield_injective (hb : Function.Bijective (algebraMap K K')) {w₁ w₂ : LocalSeminorm k K'}
    (h : restrictToSubfield (K := K) w₁ = restrictToSubfield (K := K) w₂) : w₁ = w₂ := by
  have hR : w₁.R = w₂.R := by
    ext x
    obtain ⟨f, rfl⟩ := hb.2 x
    have e := congrArg (fun w : LocalSeminorm k K => f ∈ w.R) h
    simp only [restrictToSubfield, comapBase, Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom'] at e
    exact Iff.of_eq e
  have hv : w₁.v = w₂.v := by
    funext x
    obtain ⟨f, rfl⟩ := hb.2 x
    exact congrArg (fun w : LocalSeminorm k K => w.v f) h
  cases w₁
  cases w₂
  simp only at hR hv
  subst hR
  subst hv
  rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase
