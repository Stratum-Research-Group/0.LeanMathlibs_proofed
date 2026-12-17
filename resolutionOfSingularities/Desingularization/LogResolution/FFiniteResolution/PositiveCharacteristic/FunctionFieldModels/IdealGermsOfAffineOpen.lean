import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.DominatedByBlowupModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.PrincipalSpanInDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace BlowupModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_image_eq_map_span (P : Subalgebra k K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Set A) :
    spanIn P ((fun a => (ρ a : K)) '' s) = (fun z : P => (z : K)) '' (Ideal.map ρ (Ideal.span s) : Set P) := by
  rw [Ideal.map_span]
  have e : (fun a => (ρ a : K)) '' s = (Algebra.linearMap P K) '' (ρ '' s) := by
    rw [Set.image_image]; rfl
  rw [spanIn, e, Submodule.span_image, Submodule.map_coe]
  rfl

theorem map_eq_span_singleton_of_spanIn_eq (P : Subalgebra k K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Ideal A) (j : P)
    (h : spanIn P ((fun a => (ρ a : K)) '' (s : Set A)) = spanIn P {(j : K)}) : Ideal.map ρ s = Ideal.span {j} := by
  have h1 := spanIn_image_eq_map_span P ρ (s : Set A)
  have h2 := spanIn_image_eq_map_span P (RingHom.id P) {j}
  rw [Ideal.span_eq] at h1
  rw [Set.image_singleton, Ideal.map_id] at h2
  have h3 : (fun z : P => (z : K)) '' (Ideal.map ρ s : Set P) =
      (fun z : P => (z : K)) '' (Ideal.span {j} : Set P) := by
    rw [← h1, ← h2, h]; rfl
  exact SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h3)
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def idealGermsOfAffineOpen (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) : Set K :=
  (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a))) '' (I.ideal U : Set Γ(S, (U : S.Opens)))

theorem idealGermsOfAffineOpen_subset (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) :
    idealGermsOfAffineOpen M I x U hx ⊆ M.stalkSubalgebra x := by
  rintro _ ⟨a, -, rfl⟩
  exact stalkToField_mem_stalkSubalgebra M x _

theorem idealGermsOfAffineOpen_subset_spanIn (I : S.IdealSheafData) (x : S) (U V : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (hxV : x ∈ (V : S.Opens)) : idealGermsOfAffineOpen M I x V hxV ⊆ spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨_, ⟨D, hD, rfl⟩, hxD, hDUV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((U : S.Opens) ⊓ (V : S.Opens) : S.Opens) from ⟨hx, hxV⟩) ((U : S.Opens) ⊓ (V : S.Opens)).isOpen
  let Da : S.affineOpens := ⟨D, hD⟩
  have hDU : Da ≤ U := fun y hy => (hDUV hy).1
  have hDV : Da ≤ V := fun y hy => (hDUV hy).2
  have hv' : (S.presheaf.map (homOfLE hDV).op).hom v ∈ I.ideal Da := by
    rw [← I.map_ideal hDV]; exact Ideal.mem_map_of_mem _ hv
  rw [← I.map_ideal hDU] at hv'
  have hres : ∀ (W1 W2 : S.Opens) (i : W1 ⟶ W2) (hx1 : x ∈ W1) (a : Γ(S, W2)),
      (S.presheaf.germ W1 x hx1).hom ((S.presheaf.map i.op).hom a) = (S.presheaf.germ W2 x (i.le hx1)).hom a :=
    fun W1 W2 i hx1 a => by rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
  let ρ : Γ(S, D) →+* M.stalkSubalgebra x := (VarietyCharts.stalkEquiv M x).toRingHom.comp (S.presheaf.germ D x hxD).hom
  have hm := Ideal.mem_map_of_mem ρ hv'
  rw [Ideal.map_map] at hm
  have hs := spanIn_image_eq_map_span (M.stalkSubalgebra x) (ρ.comp (S.presheaf.map (homOfLE hDU).op).hom) (SetLike.coe (I.ideal U))
  rw [Ideal.span_eq] at hs
  have e1 : (fun a => ((ρ.comp (S.presheaf.map (homOfLE hDU).op).hom) a : K)) =
      fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a)) := by
    funext a
    show VarietyCharts.stalkToField M x ((S.presheaf.germ D x hxD).hom ((S.presheaf.map (homOfLE hDU).op).hom a)) = _
    exact congrArg (VarietyCharts.stalkToField M x) (hres D U (homOfLE (show D ≤ (U : S.Opens) from hDU)) hxD a)
  rw [e1] at hs
  have e2 : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom v)) =
      (ρ ((S.presheaf.map (homOfLE hDV).op).hom v) : K) := by
    show _ = VarietyCharts.stalkToField M x ((S.presheaf.germ D x hxD).hom ((S.presheaf.map (homOfLE hDV).op).hom v))
    exact (congrArg (VarietyCharts.stalkToField M x) (hres D V (homOfLE (show D ≤ (V : S.Opens) from hDV)) hxD v)).symm
  show M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom v)) ∈ spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx)
  rw [e2, idealGermsOfAffineOpen, hs]
  exact ⟨_, hm, rfl⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (x : S) (U : S.affineOpens)
    (hx : x ∈ (U : S.Opens)) : M.idealOfSheaf I (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx) := by
  rw [NormalizedBlowupModels.idealOfSheaf_stalkSubalgebra_eq_spanIn M (fun a b h => NormalizedBlowupModels.eq_of_stalkSubalgebra_eq M hPL hDU h)]
  have h1 : NormalizedBlowupModels.idealGermsInField M I x ⊆ spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx) := by
    intro z hz
    simp only [NormalizedBlowupModels.idealGermsInField, Set.mem_iUnion] at hz
    obtain ⟨V, hxV, hz⟩ := hz
    exact idealGermsOfAffineOpen_subset_spanIn M I x U V hx hxV hz
  have h2 : idealGermsOfAffineOpen M I x U hx ⊆ NormalizedBlowupModels.idealGermsInField M I x := fun z hz =>
    Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hx, hz⟩⟩
  apply le_antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h1)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono h2)

theorem isLocalSubalgebra_stalkSubalgebra (hPL : ModelPointIsLocal k) (x : S) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra (M.stalkSubalgebra x) :=
  (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 (hPL K S M x)).1

theorem not_mem_support_of_one_mem_idealOfSheaf (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (x : S)
    (h1 : (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x)) : x ∉ I.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen M hDU hPL I x ⟨U, hU⟩ hxU] at h1
  intro hs
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU] at hs
  have hsub : idealGermsOfAffineOpen M I x ⟨U, hU⟩ hxU ⊆ nonUnitsIn (M.stalkSubalgebra x) := by
    rintro _ ⟨a, ha, rfl⟩
    refine stalkToField_mem_nonUnitsIn M (a := (S.presheaf.germ U x hxU).hom a) fun hu => ?_
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp hs a ha ((S.mem_basicOpen a x hxU).mpr hu)
  have h1' : (1 : K) ∈ nonUnitsIn (M.stalkSubalgebra x) := by
    rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self (isLocalSubalgebra_stalkSubalgebra M hPL x)]
    exact Submodule.span_mono hsub h1
  exact h1'.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
end
end BlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
