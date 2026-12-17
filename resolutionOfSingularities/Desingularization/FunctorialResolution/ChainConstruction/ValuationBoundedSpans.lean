import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

theorem span_mono_ring {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {R R' : Subalgebra A K} (h : R ≤ R')
    (G : Set K) : (Submodule.span R G : Set K) ⊆ Submodule.span R' G := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have hr : (r : K) ∈ R' := h r.2
    have e : r • y = (⟨(r : K), hr⟩ : R') • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem mem_valuationBoundedSet_iff {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (R : Subalgebra A K) (z : K) :
    z ∈ valuationBoundedSet S Ach J d R ↔ ∃ hz : z ∈ R, (⟨z, hz⟩ : R) ∈ boundedValuationIdeal S Ach J d R := by
  exact Iff.rfl

theorem span_valuationBoundedSet_subset {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (R : Subalgebra A K) (G : Set K)
    (hG : G ⊆ valuationBoundedSet S Ach J d R) : (Submodule.span R G : Set K) ⊆ valuationBoundedSet S Ach J d R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hG hy
  | zero =>
    refine (mem_valuationBoundedSet_iff S Ach J d R 0).2 ⟨R.zero_mem, ?_⟩
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    obtain ⟨hyR, hyI⟩ := (mem_valuationBoundedSet_iff S Ach J d R y).1 hy
    obtain ⟨hzR, hzI⟩ := (mem_valuationBoundedSet_iff S Ach J d R z).1 hz
    refine (mem_valuationBoundedSet_iff S Ach J d R (y + z)).2 ⟨R.add_mem hyR hzR, ?_⟩
    exact Submodule.add_mem _ hyI hzI
  | smul r y _ hy =>
    obtain ⟨hyR, hyI⟩ := (mem_valuationBoundedSet_iff S Ach J d R y).1 hy
    have e : r • y = (r : K) * y := Subalgebra.smul_def r y
    rw [e]
    refine (mem_valuationBoundedSet_iff S Ach J d R ((r : K) * y)).2 ⟨R.mul_mem r.2 hyR, ?_⟩
    exact Ideal.mul_mem_left _ r hyI

end

end Desingularization.FunctorialResolution.ChainConstruction
