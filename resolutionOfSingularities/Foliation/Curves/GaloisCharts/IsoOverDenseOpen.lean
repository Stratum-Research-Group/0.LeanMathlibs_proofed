import Mathlib
import ResolutionCharZero.Coordinates.SmoothRegular

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Foliation.Curves.GaloisCharts

theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U T : Y.Opens} (hT : T ≤ U)
    (h : IsIso (f ∣_ U)) : IsIso (f ∣_ T) := by
  have h1 : MorphismProperty.isomorphisms Scheme ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ T)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) h _
  have h2 := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ T))).mp h1
  have hUT : U.ι ''ᵁ (U.ι ⁻¹ᵁ T) = T := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hT
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictEq f hUT)).mp h2

section
variable {X Y : Scheme.{u}} (π : Y ⟶ X) (S : X.Opens)

theorem exists_preimage_of_mem_of_isIso_restrict (hS : IsIso (π ∣_ S)) {x : X} (hx : x ∈ S) : ∃ y, π y = x := by
  obtain ⟨y, hy⟩ := (π ∣_ S).homeomorph.surjective ⟨x, hx⟩
  refine ⟨y.1, ?_⟩
  rw [← morphismRestrict_base_coe π S y]
  exact congrArg Subtype.val hy

theorem eq_of_map_eq_of_isIso_restrict (hS : IsIso (π ∣_ S)) {y y' : Y} (hy : π y ∈ S) (h : π y = π y') : y = y' := by
  have hy1 : y ∈ π ⁻¹ᵁ S := hy
  have hy1' : y' ∈ π ⁻¹ᵁ S := show π y' ∈ S from h ▸ hy
  have : (π ∣_ S) ⟨y, hy1⟩ = (π ∣_ S) ⟨y', hy1'⟩ :=
    Subtype.ext ((morphismRestrict_base_coe π S ⟨y, hy1⟩).trans
      (h.trans (morphismRestrict_base_coe π S ⟨y', hy1'⟩).symm))
  exact congrArg Subtype.val ((π ∣_ S).homeomorph.injective this)

theorem irreducibleSpace_of_isIso_restrict_of_dense [IrreducibleSpace X] (hS : IsIso (π ∣_ S)) (hne : (S : Set X).Nonempty)
    (hd : Dense ((⇑π) ⁻¹' (S : Set X))) : IrreducibleSpace Y := by
  have hSirr : IsIrreducible (S : Set X) :=
    ⟨hne, (PreirreducibleSpace.isPreirreducible_univ (X := X)).open_subset S.isOpen (Set.subset_univ _)⟩
  have : IrreducibleSpace S := isIrreducible_iff_irreducibleSpace.mp hSirr
  let h := (π ∣_ S).homeomorph
  have hc : Continuous (fun s : S => (h.symm s).1) :=
    continuous_subtype_val.comp h.symm.continuous
  have himg := (IrreducibleSpace.isIrreducible_univ S).image _ hc.continuousOn
  have hrange : (fun s : S => (h.symm s).1) '' Set.univ = (⇑π) ⁻¹' (S : Set X) := by
    ext y
    simp only [Set.image_univ, Set.mem_range, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨s, rfl⟩
      exact (h.symm s).2
    · intro hy
      refine ⟨h ⟨y, ?_⟩, ?_⟩
      · exact hy
      · exact congrArg Subtype.val (h.symm_apply_apply _)
  have himg' : IsIrreducible ((⇑π) ⁻¹' (S : Set X)) := by
    convert himg using 1
    exact hrange.symm
  have := himg'.closure
  rw [hd.closure_eq] at this
  exact (irreducibleSpace_def Y).mpr this

theorem isIntegral_of_isIso_restrict_of_dense [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] (hS : IsIso (π ∣_ S))
    (hne : (S : Set X).Nonempty) (hd : Dense ((⇑π) ⁻¹' (S : Set X))) : AlgebraicGeometry.IsIntegral Y := by
  have := irreducibleSpace_of_isIso_restrict_of_dense π S hS hne hd
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem genericPoint_mem_preimage_of_isIso_restrict [IrreducibleSpace X] [IrreducibleSpace Y] (hne : (S : Set X).Nonempty)
    (hS : IsIso (π ∣_ S)) : genericPoint Y ∈ (π ⁻¹ᵁ S : Y.Opens) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := exists_preimage_of_mem_of_isIso_restrict π S hS hx
  show genericPoint Y ∈ ((π ⁻¹ᵁ S : Y.Opens) : Set Y)
  rw [(genericPoint_spec Y).mem_open_set_iff (π ⁻¹ᵁ S).isOpen]
  exact ⟨y, trivial, show π y ∈ S from hy ▸ hx⟩

theorem map_genericPoint_of_isIso_restrict [IrreducibleSpace X] [IrreducibleSpace Y] (hne : (S : Set X).Nonempty)
    (hS : IsIso (π ∣_ S)) : π (genericPoint Y) = genericPoint X := by
  have h1 := (genericPoint_spec Y).image π.continuous
  have hcl : closure ((⇑π) '' Set.univ) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (S.isOpen.dense hne).closure_eq]
    apply closure_mono
    intro x hx
    obtain ⟨y, hy⟩ := exists_preimage_of_mem_of_isIso_restrict π S hS hx
    exact ⟨y, trivial, hy⟩
  rw [hcl] at h1
  exact ((genericPoint_spec X).eq h1).symm

end

end Foliation.Curves.GaloisCharts
