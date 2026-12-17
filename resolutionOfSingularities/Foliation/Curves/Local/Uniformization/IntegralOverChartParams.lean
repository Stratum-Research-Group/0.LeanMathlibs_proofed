import Foliation.Curves.Local.Uniformization.ChartGaloisRingIntegralClosureLocalization
import Foliation.Curves.Local.Uniformization.GaloisStableNormalModel

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem isIntegral_adjoin_chartParamSet_of_isIntegral {c : TowerChart F T} (hKK : chartFunctionField c ≤ (chartGaloisField c).restrictScalars k)
    {z : chartGaloisField c} (hz : IsIntegral (chartPolyRing c) (z : Ω)) :
    IsIntegral (Algebra.adjoin k (chartParamSet c)) z := by
  classical
  set B := Algebra.adjoin k (chartParamSet c)
  let valk : chartGaloisField c →ₐ[k] Ω := ((chartGaloisField c).val).restrictScalars k
  have hinj : Function.Injective valk := Subtype.val_injective
  have hmap : B.map valk = chartPolyRing c := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      have hvK : v ∈ chartGaloisField c := hKK (IntermediateField.subset_adjoin k _ hv)
      exact ⟨⟨v, hvK⟩, hv, rfl⟩
  let e : B ≃ₐ[k] chartPolyRing c := (Subalgebra.equivMapOfInjective B valk hinj).trans
    (Subalgebra.equivOfEq _ _ hmap)
  have he : ∀ b : B, ((e b : chartPolyRing c) : Ω) = ((b : chartGaloisField c) : Ω) := fun _ => rfl
  let _ : Algebra B Ω := ((valk : chartGaloisField c →+* Ω).comp (B.val : B →+* chartGaloisField c)).toAlgebra
  have hcomp : (algebraMap B Ω).comp (e.symm : chartPolyRing c →+* B) =
      (RingHom.id Ω).comp (algebraMap (chartPolyRing c) Ω) := by
    ext a
    show (((e.symm a : B) : chartGaloisField c) : Ω) = (a : Ω)
    rw [← he, AlgEquiv.apply_symm_apply]
  have h1 : IsIntegral B (z : Ω) := IsIntegral.map_of_comp_eq (e.symm : chartPolyRing c →+* B) (RingHom.id Ω) hcomp hz
  have _ : IsScalarTower B (chartGaloisField c) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : chartGaloisField c →ₐ[B] Ω := { valk.toRingHom with commutes' := fun _ => rfl }
  exact (isIntegral_algHom_iff f hinj).1 h1

end Foliation.Curves.Local.Uniformization
