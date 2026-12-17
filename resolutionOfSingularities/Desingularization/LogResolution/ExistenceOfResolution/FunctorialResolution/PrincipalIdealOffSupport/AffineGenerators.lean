import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.AffineGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.exists_affine_generator_of_not_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (hx : x ∉ (I.support : Set X)) :
    ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
      x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f} := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  have hnot : x ∉ X.zeroLocus (U := U'.1) (I.ideal U') := fun h =>
    hx ((I.mem_support_iff_of_mem (U := U') hxU).mpr h)
  simp only [Scheme.mem_zeroLocus_iff, not_forall, not_not] at hnot
  obtain ⟨g, hg, hxg⟩ := hnot
  refine ⟨X.affineBasicOpen g, 1, hxg, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one, ← I.map_ideal_basicOpen U' g]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg)
    (X.toRingedSpace.isUnit_res_basicOpen g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.isIso_restrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (hVU : V ≤ U)
    (h : IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  have hres : MorphismProperty.isomorphisms Scheme ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) h _
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    simpa [Scheme.Hom.image_preimage_eq_opensRange_inf] using hVU
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f e)).mp hres

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.AffineGenerators
