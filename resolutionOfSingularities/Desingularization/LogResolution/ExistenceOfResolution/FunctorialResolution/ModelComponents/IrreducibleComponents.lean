import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ComponentDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IrreducibleComponents
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.exists_maximal_irreducible_of_isDomain {Y : Scheme.{u}} (x : Y) (hdom : IsDomain (Y.presheaf.stalk x)) :
    ∃ G : Set Y, IsIrreducible G ∧ x ∈ G ∧ ∀ S : Set Y, IsIrreducible S → x ∈ S → S ⊆ G := by
  have := hdom
  have : IrreducibleSpace ↥(Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Y.presheaf.stalk x)))
  have hcont : Continuous ⇑(Y.fromSpecStalk x).base := (Y.fromSpecStalk x).continuous
  have hrange : Set.range ⇑(Y.fromSpecStalk x).base = {y : ↥Y | y ⤳ x} :=
    Scheme.range_fromSpecStalk (X := Y) (x := x)
  have hirr : IsIrreducible (Set.range ⇑(Y.fromSpecStalk x).base) := by
    have h1 : IsIrreducible (⇑(Y.fromSpecStalk x).base ''
        (Set.univ : Set ↥(Spec (Y.presheaf.stalk x)))) :=
      (IrreducibleSpace.isIrreducible_univ ↥(Spec (Y.presheaf.stalk x))).image _ hcont.continuousOn
    rwa [Set.image_univ] at h1
  refine ⟨closure (Set.range ⇑(Y.fromSpecStalk x).base), hirr.closure, ?_, ?_⟩
  · refine subset_closure ?_
    rw [hrange]
    exact specializes_rfl
  · intro S hS hxS
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hS.closure isClosed_closure
    have hξ' : closure ({ξ} : Set ↥Y) = closure S := hξ
    have hxcl : x ∈ closure ({ξ} : Set ↥Y) := by
      rw [hξ']
      exact subset_closure hxS
    have hξr : ξ ∈ Set.range ⇑(Y.fromSpecStalk x).base := by
      rw [hrange]
      exact specializes_iff_mem_closure.mpr hxcl
    have h2 : closure ({ξ} : Set ↥Y) ⊆ closure (Set.range ⇑(Y.fromSpecStalk x).base) :=
      closure_mono (Set.singleton_subset_iff.mpr hξr)
    intro z hz
    apply h2
    rw [hξ']
    exact subset_closure hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.exists_open_nhds_irreducible_joins {α : Type u} [TopologicalSpace α] [NoetherianSpace α] (a : α) :
    ∃ W : Set α, IsOpen W ∧ a ∈ W ∧ ∀ b ∈ W, ∃ C : Set α, IsIrreducible C ∧ a ∈ C ∧ b ∈ C := by
  have hfin : {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}.Finite :=
    Set.Finite.subset NoetherianSpace.finite_irreducibleComponents (fun C hC => hC.1)
  have hcl : IsClosed (⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C) :=
    hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)
  refine ⟨(⋃ C ∈ {C : Set α | C ∈ irreducibleComponents α ∧ a ∉ C}, C)ᶜ, hcl.isOpen_compl, ?_, ?_⟩
  · intro hmem
    obtain ⟨C, hC, haC⟩ := Set.mem_iUnion₂.mp hmem
    exact hC.2 haC
  · intro b hb
    refine ⟨irreducibleComponent b, isIrreducible_irreducibleComponent, ?_, mem_irreducibleComponent⟩
    by_contra hnot
    exact hb (Set.mem_iUnion₂.mpr ⟨irreducibleComponent b,
      ⟨irreducibleComponent_mem_irreducibleComponents b, hnot⟩, mem_irreducibleComponent⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isOpen_of_mem_irreducibleComponents {Y : Scheme.{u}} [IsLocallyNoetherian Y] (hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (T : Set ↥Y) (hT : T ∈ irreducibleComponents ↥Y) : IsOpen T := by
  rw [isOpen_iff_forall_mem_open]
  intro x hxT
  obtain ⟨G, hGirr, hxG, hGmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.exists_maximal_irreducible_of_isDomain x (hdom x)
  have hGT : G ⊆ T := hT.2 hGirr (hGmax T hT.1 hxT)
  obtain ⟨U, hxU⟩ : ∃ U : Y.affineOpens, x ∈ U.1 := by
    have hx' : x ∈ (⊤ : Y.Opens) := Set.mem_univ x
    rw [← iSup_affineOpens_eq_top Y] at hx'
    obtain ⟨U₀, hU₀⟩ := Opens.mem_iSup.mp hx'
    exact ⟨U₀, hU₀⟩
  have : IsNoetherianRing (Y.presheaf.obj (Opposite.op (U.1 : Y.Opens))) :=
    IsLocallyNoetherian.component_noetherian U
  have hns : NoetherianSpace (U.1 : Set ↥Y) := AlgebraicGeometry.noetherianSpace_of_isAffineOpen U.1 U.2
  have hxU' : x ∈ (U.1 : Set ↥Y) := hxU
  obtain ⟨W, hWopen, hxW, hWprop⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.exists_open_nhds_irreducible_joins (⟨x, hxU'⟩ : ↥(U.1 : Set ↥Y))
  have hUopen : IsOpen (U.1 : Set ↥Y) := U.1.2
  refine ⟨(Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' W, ?_,
    hUopen.isOpenMap_subtype_val W hWopen, ⟨⟨x, hxU'⟩, hxW, rfl⟩⟩
  rintro y ⟨y', hy', rfl⟩
  obtain ⟨C, hCirr, hxC, hyC⟩ := hWprop y' hy'
  have himg : IsIrreducible ((Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C) :=
    hCirr.image _ continuous_subtype_val.continuousOn
  have hxim : x ∈ (Subtype.val : ↥(U.1 : Set ↥Y) → ↥Y) '' C := ⟨⟨x, hxU'⟩, hxC, rfl⟩
  exact hGT (hGmax _ himg hxim ⟨y', hyC, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.exists_clopen_irreducible_nhds : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ClopenIrreducibleNeighborhoods.{u} := by
  intro Y _ hdom y
  refine ⟨⟨irreducibleComponent y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isOpen_of_mem_irreducibleComponents hdom _ (irreducibleComponent_mem_irreducibleComponents y)⟩,
    ⟨isClosed_irreducibleComponent, ?_⟩, mem_irreducibleComponent, isIrreducible_irreducibleComponent⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isOpen_of_mem_irreducibleComponents hdom _ (irreducibleComponent_mem_irreducibleComponents y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isPreirreducible_preimage_of_isIso_dense {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)]
    (hd : Dense ((f ⁻¹ᵁ V : X.Opens) : Set X)) {T : Set Y} (hT : IsOpen T) (hTi : IsPreirreducible T) :
    IsPreirreducible (f.base ⁻¹' T) := by
  let h := (f ∣_ V).homeomorph
  have h1 : IsPreirreducible ((Subtype.val : V → Y) ⁻¹' T) := hTi.preimage V.2.isOpenEmbedding_subtypeVal
  have h2 : IsPreirreducible (h ⁻¹' ((Subtype.val : V → Y) ⁻¹' T)) := by
    rw [← h.image_symm]; exact h1.image _ h.symm.continuous.continuousOn
  have h3 : IsPreirreducible ((Subtype.val : (f ⁻¹ᵁ V : X.Opens) → X) '' (h ⁻¹' ((Subtype.val : V → Y) ⁻¹' T))) :=
    h2.image _ continuous_subtype_val.continuousOn
  have heq : (Subtype.val : (f ⁻¹ᵁ V : X.Opens) → X) '' (h ⁻¹' ((Subtype.val : V → Y) ⁻¹' T)) =
      f.base ⁻¹' T ∩ ((f ⁻¹ᵁ V : X.Opens) : Set X) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, w.2⟩
      have : ((f ∣_ V) w).1 = f w.1 := morphismRestrict_base_coe f V w
      have hw' : ((f ∣_ V) w).1 ∈ T := hw
      rw [this] at hw'
      exact hw'
    · rintro ⟨hz, hzV⟩
      refine ⟨⟨z, hzV⟩, ?_, rfl⟩
      have : ((f ∣_ V) ⟨z, hzV⟩).1 = f z := morphismRestrict_base_coe f V _
      show ((f ∣_ V) ⟨z, hzV⟩).1 ∈ T
      rw [this]
      exact hz
  rw [heq] at h3
  have hsub : f.base ⁻¹' T ⊆ closure (f.base ⁻¹' T ∩ ((f ⁻¹ᵁ V : X.Opens) : Set X)) :=
    hd.open_subset_closure_inter (hT.preimage f.continuous)
  have hcl : closure (f.base ⁻¹' T) = closure (f.base ⁻¹' T ∩ ((f ⁻¹ᵁ V : X.Opens) : Set X)) :=
    le_antisymm (closure_minimal hsub isClosed_closure) (closure_mono Set.inter_subset_left)
  rw [← isPreirreducible_iff_closure, hcl, isPreirreducible_iff_closure]
  exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegral_of_isIrreducible {X : Scheme.{u}} [IsReduced X] (U : X.Opens) (h : IsIrreducible (U : Set X)) :
    IsIntegral U := by
  have : IrreducibleSpace U := Subtype.irreducibleSpace h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isReduced_of_isRegularLocalRing {X : Scheme.{u}} (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := h x; infer_instance
  exact isReduced_of_isReduced_stalk X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.dense_compl_of_isNowhereDense {α : Type*} [TopologicalSpace α] {s : Set α} (hc : IsClosed s) (h : IsNowhereDense s) :
    Dense sᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  have := h; unfold IsNowhereDense at this; rwa [hc.closure_eq] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IrreducibleComponents
