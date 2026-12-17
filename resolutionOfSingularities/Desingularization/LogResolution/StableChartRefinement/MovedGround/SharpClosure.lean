import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctions
open MvPolynomial
universe u
namespace Desingularization.LogResolution.PushedBall.PushedHenselization.SharpClosure
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization

variable {Ω : Type u} [NormedField Ω]

theorem sharpClosure_mono_left {κ κ' L : Subfield Ω} (h : κ ≤ κ') : sharpClosure κ L ⊆ sharpClosure κ' L := by
  rintro _ ⟨S, y, j, hS, rfl⟩
  let S' : PowerSeriesSystem κ' L :=
    { m := S.m, r := S.r, n := S.n, arg := S.arg, φ := fun l d => Subfield.inclusion h (S.φ l d), G := S.G }
  exact ⟨S', y, j, hS, rfl⟩

variable [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem apply_mem_sharpClosure {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ I f a₀) (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π)
    (κ' L : Subfield Ω) (hκ : ∀ c, π (algebraMap κ A c) ∈ κ') (hL : ∀ z, π z ∈ L) :
    f π ∈ sharpClosure κ' L := by
  classical
  set R : Subring Ω := π.range with hRdef
  let κ₀ : Subfield Ω := (π.comp (algebraMap κ A)).fieldRange
  have h0 : κ₀.toSubring ≤ R := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap κ A c, rfl⟩
  letI := algebraOfLE h0
  have hR : ∀ x ∈ R, ‖x‖ ≤ 1 := by
    rintro _ ⟨a, rfl⟩
    exact hπ.1 a
  have hRL : ∀ x ∈ R, x ∈ L := by
    rintro _ ⟨a, rfl⟩
    exact hL a
  let α : A →+* R := π.rangeRestrict
  let e : κ →+* κ₀ := (π.comp (algebraMap κ A)).rangeRestrictField
  have hc : ∀ c, α (algebraMap κ A c) = algebraMap κ₀ R (e c) := fun c => Subtype.ext rfl
  have hI : ∀ a ∈ I, α a ∈ normLtOneIdeal R := fun a ha => Ideal.subset_span (hπ.2 a ha)
  have hf' := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_comp (I' := normLtOneIdeal R) e α hc hI hf
  have hmem : f ((R.subtype).comp α) ∈ henselValues κ₀ R := ⟨h0, _, _, hf', rfl⟩
  have hcomp : (R.subtype).comp α = π := RingHom.ext fun _ => rfl
  rw [hcomp] at hmem
  refine sharpClosure_mono_left ?_ (Desingularization.LogResolution.ThickLocalUniformization.henselValues.henselValues_subset_sharpClosure hR L hRL hmem)
  rintro _ ⟨c, rfl⟩
  exact hκ c

end Desingularization.LogResolution.PushedBall.PushedHenselization.SharpClosure
