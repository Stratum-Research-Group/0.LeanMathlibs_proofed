import Mathlib
import Foliation.AllRanks.Global.Stages.GaloisInvariantIntegralClosure

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem mem_nonunits_comap_ringEquiv {E : Type u} [Field E] (W : ValuationSubring E) (τ : E ≃+* E) (x : E) :
    x ∈ (W.comap τ.toRingHom).nonunits ↔ τ x ∈ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀, map_eq_zero_iff _ τ.injective]

theorem mem_valuationSubring_of_isIntegral {E : Type u} [Field E] (W : ValuationSubring E) {R : Type u} [CommRing R] [Algebra R E]
    (hR : ∀ r : R, algebraMap R E r ∈ W) {x : E} (hx : IsIntegral R x) : x ∈ W := by
  let f : R →+* W := (algebraMap R E).codRestrict W.toSubring hR
  letI : Algebra R W := f.toAlgebra
  have : IsScalarTower R W E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hx' : IsIntegral W x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx'
  rw [← hy]; exact y.2

end Foliation.AllRanks.Global.Stages
