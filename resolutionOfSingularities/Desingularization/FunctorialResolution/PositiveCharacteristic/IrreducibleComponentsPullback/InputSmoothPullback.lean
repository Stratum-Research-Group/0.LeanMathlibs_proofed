import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.InputSmoothPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.isCompOf_closure_image {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober Y]
    (f : X → Y) (hf : Continuous f) (hg : GeneralizingMap f) (S : Set Y) (hS : IsClosed S) (Z : Set X) (η : X)
    (hη : closure {η} = Z) (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (f ⁻¹' S)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf (closure {f η}) S := by
  have hηZ : η ∈ Z := hη ▸ subset_closure rfl
  have hfη : f η ∈ S := hZ.1 hηZ
  refine ⟨hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hfη), isIrreducible_singleton.closure, ?_⟩
  intro Z' hZ' hsub hZ'S
  refine le_antisymm ?_ hsub
  have hζ : closure {hZ'.genericPoint} = closure Z' := hZ'.genericPoint_closure_eq
  have hZ'cl : closure Z' ⊆ S := hS.closure_subset_iff.mpr hZ'S
  have hsp : hZ'.genericPoint ⤳ f η := by
    rw [specializes_iff_mem_closure, hζ]
    exact subset_closure (hsub (subset_closure rfl))
  obtain ⟨η', hη', hfη'⟩ := hg hsp
  have h1 : closure {η'} ⊆ f ⁻¹' S := by
    refine (hS.preimage hf).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    show f η' ∈ S
    rw [hfη']
    exact hZ'cl (hζ ▸ subset_closure rfl)
  have h2 : Z ⊆ closure {η'} := by
    rw [← hη]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hη')) isClosed_closure
  have h3 : closure {η'} = Z := hZ.2.2 _ isIrreducible_singleton.closure h2 h1
  have hη'Z : η' ∈ closure {η} := by rw [hη, ← h3]; exact subset_closure rfl
  have h4 : hZ'.genericPoint ∈ closure {f η} := by
    rw [← hfη']
    exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hη'Z).map hf)
  calc Z' ⊆ closure Z' := subset_closure
    _ = closure {hZ'.genericPoint} := hζ.symm
    _ ⊆ closure {f η} := closure_minimal (Set.singleton_subset_iff.mpr h4) isClosed_closure

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.exists_genericPoint_of_isCompOf {X : Type u} [TopologicalSpace X] [QuasiSober X] (S Z : Set X) (hS : IsClosed S)
    (hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z S) : ∃ η, closure {η} = Z := by
  have hcl : closure Z = Z :=
    hZ.2.2 _ hZ.2.1.closure subset_closure (hS.closure_subset_iff.mpr hZ.1)
  exact ⟨hZ.2.1.genericPoint, hZ.2.1.genericPoint_closure_eq.trans hcl⟩

end

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.input_smooth_pullback (hG : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u} := by
  intro k _ _ p _ _ s V W f hf _ B I hin
  have : Smooth f := hf
  have hopen : IsOpenMap f := f.isOpenMap
  have hgen : GeneralizingMap f := Flat.generalizingMap f
  have hnd : ∀ T : Set V.X, IsNowhereDense T → IsNowhereDense (f ⁻¹' T) := by
    intro T hT
    rw [IsNowhereDense, ← hopen.preimage_closure_eq_closure_preimage f.continuous,
      ← hopen.preimage_interior_eq_interior_preimage f.continuous, hT, Set.preimage_empty]
  obtain ⟨⟨hcl, hfin, hcomp, hI⟩, hgood, hsupp⟩ := hin
  refine ⟨⟨fun n => ⟨(hcl n).1.preimage f.continuous, hnd _ (hcl n).2⟩, hfin.subset ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro n ⟨x, hx⟩
    exact ⟨f x, hx⟩
  · intro n m hnm Z hZn hZm
    obtain ⟨η, hη⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.exists_genericPoint_of_isCompOf _ Z ((hcl n).1.preimage f.continuous) hZn
    exact hcomp n m hnm _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.isCompOf_closure_image f f.continuous hgen _ (hcl n).1 Z η hη hZn)
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.isCompOf_closure_image f f.continuous hgen _ (hcl m).1 Z η hη hZm)
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact hnd _ hI
  · intro w
    have := (hG _ _ f hf B ⊤ w).mpr (hgood (f w))
    rwa [Scheme.IdealSheafData.comap_top] at this
  · intro w hw
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsupp hw)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.IrreducibleComponentsPullback.InputSmoothPullback
