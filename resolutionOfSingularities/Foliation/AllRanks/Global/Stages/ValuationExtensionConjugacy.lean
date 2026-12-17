import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionGaloisTransitive

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Stages

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem valuationExtendsToIntegralClosure_holds : ValuationExtendsToIntegralClosure.{u} := by
  intro k E _ _ _ hk hE K hKE R _ hRic hRfr L hKL hfin M hM V hVR hVm
  classical
  haveI : IsScalarTower R K E := inferInstance
  have hRE : ∀ r : R, algebraMap R E r = ((r : K) : E) := fun _ => rfl
  haveI : IsAlgClosure K E := ⟨hE, hKE⟩
  haveI : Normal K E := IsAlgClosure.normal K E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set LK := IntermediateField.adjoin K (L : Set E) with hLK
  haveI : FiniteDimensional K LK := hfin
  haveI : Algebra.IsSeparable K LK := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨N, hLN, hGal, hFinN⟩ : ∃ N : IntermediateField K E, LK ≤ N ∧ IsGalois K N ∧ FiniteDimensional K N :=
    ⟨IntermediateField.normalClosure K LK E, IntermediateField.le_normalClosure LK, inferInstance, inferInstance⟩
  haveI : IsScalarTower R K N := inferInstance
  haveI : IsScalarTower R N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hxN : ∀ x ∈ integralClosureIn K R L, x ∈ N := fun x hx => hLN (IntermediateField.subset_adjoin K _ hx.2)
  have hxI : ∀ (x : E) (hx : x ∈ integralClosureIn K R L), IsIntegral R (⟨x, hxN x hx⟩ : N) := by
    intro x hx
    have h1 : IsIntegral R x := isIntegral_of_isIntegral_toE K R hRE hx.1
    exact (isIntegral_algHom_iff (N.val.restrictScalars R) Subtype.val_injective).1 h1
  let φ : integralClosureIn K R L →+* integralClosure R N :=
    { toFun := fun x => ⟨⟨x, hxN x x.2⟩, hxI x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφi : Function.Injective φ := fun x y h => Subtype.ext (congrArg (fun z : integralClosure R N => ((z : N) : E)) h)
  have hρ : ∀ r : R, algebraMap R E r ∈ integralClosureIn K R L := fun r =>
    ⟨by
      have e : algebraMap R E r = algebraMap (Statement.mapToExtension K R) E ⟨((r : K) : E), ⟨(r : K), r.2, rfl⟩⟩ := rfl
      rw [e]; exact isIntegral_algebraMap, hKL (r : K)⟩
  letI : Algebra R (integralClosureIn K R L) := ((algebraMap R E).codRestrict _ hρ).toAlgebra
  letI : Algebra (integralClosureIn K R L) (integralClosure R N) := φ.toAlgebra
  haveI : IsScalarTower R (integralClosureIn K R L) (integralClosure R N) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext (Subtype.ext rfl))
  haveI : Algebra.IsIntegral (integralClosureIn K R L) (integralClosure R N) :=
    ⟨fun y => (Algebra.IsIntegral.isIntegral (R := R) y).tower_top⟩
  obtain ⟨Mt, hMt, hMtc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure R N) M (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : x = 0 := hφi ((show φ x = 0 from hx).trans (map_zero φ).symm)
    rw [this]; exact M.zero_mem)
  haveI := hMt
  obtain ⟨W, hW1, hW2⟩ := exists_valuationSubring_extension_centred_at_maximal (R := R) (K := K) (N := N) (E := E) V (fun r => hVR _ r.2)
    (fun r hr => hVm r hr) Mt
  have hRW : ∀ r : R, algebraMap R E r ∈ W := fun r => by
    have h := hVR _ r.2
    rw [← hW1, ValuationSubring.mem_comap] at h; exact h
  refine ⟨W, hW1, fun x hx => mem_valuationSubring_of_isIntegral W hRW (isIntegral_of_isIntegral_toE K R hRE hx.1), fun x => ?_⟩
  rw [← hMtc, Ideal.mem_comap]
  exact hW2 (φ x)

end Foliation.AllRanks.Global.Stages
