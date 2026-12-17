import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionNonunits

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem mem_nonunits_comap_ringHom {K E : Type u} [Field K] [Field E] (W : ValuationSubring E) (f : K →+* E) (x : K) :
    x ∈ (W.comap f).nonunits ↔ f x ∈ W.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
  simp only [ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff _ f.injective]

theorem isIntegral_of_isIntegral_toE {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (R : Subalgebra k K) [Algebra R E] (hRE : ∀ r : R, algebraMap R E r = ((r : K) : E)) {x : E}
    (hx : IsIntegral (Statement.mapToExtension K R) x) : IsIntegral R x := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  let f : R →+* Statement.mapToExtension K R := {
    toFun := fun r => ⟨((r : K) : E), ⟨(r : K), r.2, rfl⟩⟩
    map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hfs : Function.Surjective f := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have hl : p ∈ Polynomial.lifts f := (Polynomial.lifts_iff_coeff_lifts p).2 fun n => hfs _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap R E = (algebraMap (Statement.mapToExtension K R) E).comp f := RingHom.ext fun r => hRE r
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hpx

end Foliation.AllRanks.Global.Stages
