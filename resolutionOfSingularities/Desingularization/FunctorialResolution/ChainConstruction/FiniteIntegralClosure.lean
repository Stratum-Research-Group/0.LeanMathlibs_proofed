import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.BlowupTowerSchemes.IntegralClosureFiniteness
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

theorem integralClosure_fg : IntegralClosureFiniteType.{u} := by
  intro k _ _ A K _ _ _ _ _ hA hred R hR
  haveI := hA
  haveI := hred
  let e : K ≃ₐ[A] FractionRing A := IsLocalization.algEquiv (nonZeroDivisors A) K (FractionRing A)
  let T : Subalgebra A (FractionRing A) := R.map e.toAlgHom
  have hT : T.FG := hR.map _
  have h := BlowupTowerSchemes.integralClosure_fg (A := A) k T hT
  have key : ∀ x : K, IsIntegral R x ↔ IsIntegral T (e x) := by
    intro x
    constructor
    · intro hx
      exact hx.map_of_comp_eq (e.subalgebraMap R).toRingHom (e : K →+* FractionRing A) (by ext; rfl)
    · intro hx
      have := hx.map_of_comp_eq (e.subalgebraMap R).symm.toRingHom (e.symm : FractionRing A →+* K) (by
        ext t
        obtain ⟨y, hy⟩ := t
        obtain ⟨r, hr, rfl⟩ := hy
        have h1 : (e.subalgebraMap R).symm ⟨e r, ⟨r, hr, rfl⟩⟩ = ⟨r, hr⟩ :=
          (e.subalgebraMap R).symm_apply_eq.mpr rfl
        change (((e.subalgebraMap R).symm ⟨e r, ⟨r, hr, rfl⟩⟩ : R) : K) = e.symm (e r)
        rw [h1, e.symm_apply_apply])
      simpa using this
  have heq : (integralClosure R K).restrictScalars A =
      ((integralClosure T (FractionRing A)).restrictScalars A).map e.symm.toAlgHom := by
    ext x
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, key]
    constructor
    · intro hx
      exact ⟨e x, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [mem_integralClosure_iff] using hy
  rw [heq]
  exact h.map _

end Desingularization.FunctorialResolution.ChainConstruction
