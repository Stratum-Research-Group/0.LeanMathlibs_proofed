import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.GermsAndGeneralizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.exists_specialization_of_mem_closure_sdiff {X : Type*} [TopologicalSpace X] [QuasiSober X] [NoetherianSpace X]
    {Z F : Set X} (hZ : IsClosed Z) (hF : StableUnderSpecialization F) {y : X} (hy : y ∈ closure (Z \ F)) :
    ∃ s ∈ Z \ F, s ⤳ y := by
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := Z \ F))
  let S' := {T ∈ S | ∃ η, IsGenericPoint η T ∧ η ∉ F}
  have hA : Z \ F ⊆ ⋃₀ S' := by
    intro a ha
    have ha' : a ∈ ⋃₀ S := by rw [← hS]; exact subset_closure ha
    obtain ⟨T, hT, haT⟩ := ha'
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSi T hT) (hSc T hT)
    exact ⟨T, ⟨hT, η, hη, fun hηF => ha.2 (hF (hη.specializes haT) hηF)⟩, haT⟩
  have hcl : IsClosed (⋃₀ S') := by
    rw [Set.sUnion_eq_biUnion]
    exact (hSf.subset (Set.sep_subset _ _)).isClosed_biUnion fun T hT => hSc T hT.1
  obtain ⟨T, ⟨hT, η, hη, hηF⟩, hyT⟩ := closure_minimal hA hcl hy
  refine ⟨η, ⟨?_, hηF⟩, hη.specializes hyT⟩
  have hηc : η ∈ closure (Z \ F) := by rw [hS]; exact ⟨T, hT, hη.mem⟩
  exact closure_minimal Set.sdiff_subset hZ hηc

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.exists_generization_lift {X W : Scheme.{u}} (f : W ⟶ X) (w : W) [IsIso (f.stalkMap w)] (y : X) (hy : y ⤳ f w) :
    ∃ x : W, x ⤳ w ∧ f x = y := by
  have hr : y ∈ Set.range (X.fromSpecStalk (f w)) := by rw [Scheme.range_fromSpecStalk]; exact hy
  obtain ⟨q, rfl⟩ := hr
  obtain ⟨p, hp⟩ := (Spec.map (f.stalkMap w)).surjective q
  refine ⟨W.fromSpecStalk w p, ?_, ?_⟩
  · have hm : W.fromSpecStalk w p ∈ Set.range (W.fromSpecStalk w) := ⟨p, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hm
  · have e := Scheme.SpecMap_stalkMap_fromSpecStalk f (x := w)
    rw [← hp]
    exact (Scheme.Hom.comp_apply _ _ p).symm.trans
      ((congrArg (fun φ : Spec (W.presheaf.stalk w) ⟶ X => φ p) e).symm.trans (Scheme.Hom.comp_apply _ _ p))

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.mem_closure_sdiff_iff_of_isIso_stalkMap {X W : Scheme.{u}} [NoetherianSpace X] (φ : W ⟶ X)
    (hst : ∀ t, IsIso (φ.stalkMap t)) {Z F : Set X} (hZ : IsClosed Z) (hF : StableUnderSpecialization F) (x : W) :
    φ x ∈ closure (Z \ F) ↔ x ∈ closure (φ ⁻¹' (Z \ F)) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.exists_specialization_of_mem_closure_sdiff hZ hF hx
    have := hst x
    obtain ⟨t, htx, rfl⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.exists_generization_lift φ x s hsx
    exact closure_mono (Set.singleton_subset_iff.2 (show t ∈ φ ⁻¹' (Z \ F) from hs))
      (specializes_iff_mem_closure.1 htx)
  · intro hx
    exact map_mem_closure φ.continuous hx (fun t ht => ht)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.isNormalCrossingsAt_of_bijective_germ {X : Scheme.{u}} {ι ι' : Type} (B : ι → Set X) (B' : ι' → Set X) (I : X.IdealSheafData) (x : X)
    (hBc : ∀ n, IsClosed (B n)) (τ : {n // x ∈ B n} → {n // x ∈ B' n}) (hτ : Function.Bijective τ)
    (hB : ∀ n (x' : X), x' ⤳ x → (x' ∈ B' (τ n).1 ↔ x' ∈ B n.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B' I x := by
  rintro ⟨hreg, m, z, hz, hdim, ⟨σ, hσi, hσ⟩, hI, hU⟩
  let e := Equiv.ofBijective τ hτ
  refine ⟨hreg, m, z, hz, hdim, ⟨σ ∘ e.symm, hσi.comp e.symm.injective, fun n x' h => ?_⟩, hI,
    fun x' h hx' => ?_⟩
  · have h2 := hB (e.symm n) x' h
    have h3 : τ (e.symm n) = n := Equiv.ofBijective_apply_symm_apply τ hτ n
    rw [h3] at h2
    exact h2.trans (hσ (e.symm n) x' h)
  · obtain ⟨n, hn⟩ := hU x' h hx'
    have hxn : x ∈ B n := (hBc n).stableUnderSpecialization h hn
    exact ⟨(τ ⟨n, hxn⟩).1, (hB ⟨n, hxn⟩ x' h).2 hn⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsTransfer.GermsAndGeneralizations
