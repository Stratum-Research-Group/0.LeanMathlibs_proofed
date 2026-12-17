import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.exists_specializes_not_mem_of_isNowhereDense {X : Scheme.{u}} [IsLocallyNoetherian X] {Z : Set X} (hZc : IsClosed Z)
    (hZ : IsNowhereDense Z) (z : X) : ∃ g : X, g ⤳ z ∧ g ∉ Z := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have hQS : QuasiSober U := U.2.isOpenEmbedding_subtypeVal.quasiSober
  obtain ⟨g, hgz, hgc⟩ := @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.exists_generization_mem_irreducibleComponents U _ hQS ⟨z, hzU⟩
  have hd : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp (hZc.isNowhereDense_iff.mp hZ)
  have hD : IsOpen ((Subtype.val : U → X) ⁻¹' Zᶜ) :=
    hZc.isOpen_compl.preimage continuous_subtype_val
  have hDd : Dense ((Subtype.val : U → X) ⁻¹' Zᶜ) := hd.preimage U.2.isOpenMap_subtype_val
  exact ⟨g.1, hgz.map continuous_subtype_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.mem_of_dense_of_generic hgc hD hDd⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.isNowhereDense_preimage_of_generalizingMap {A B : Scheme.{u}} (f : A ⟶ B) (hf : GeneralizingMap f.base)
    [IsLocallyNoetherian B] {Z : Set B} (hZc : IsClosed Z) (hZ : IsNowhereDense Z) :
    IsNowhereDense (f.base ⁻¹' Z) := by
  rw [(hZc.preimage f.continuous).isNowhereDense_iff]
  by_contra h
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨g, hgz, hgZ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.exists_specializes_not_mem_of_isNowhereDense hZc hZ (f.base u)
  obtain ⟨u', hu'u, hfu'⟩ := hf hgz
  have hmem : u' ∈ interior (f.base ⁻¹' Z) := hu'u.mem_open isOpen_interior hu
  have h2 : u' ∈ f.base ⁻¹' Z := interior_subset hmem
  simp only [Set.mem_preimage] at h2
  rw [hfu'] at h2
  exact hgZ h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.centersOverNonRegular_of_flat_of_isPreimmersion : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularOfFlatPreimmersion.{u} := by
  intro X X' ι _ _ s' s hpb hnoeth hc hnd
  obtain ⟨r, e, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := hpb
  constructor
  · intro i hi x hx
    rw [hr7 i hi, Scheme.IdealSheafData.support_comap] at hx
    have hx' : (pullback.snd ι (s.projectionToBase (r i))).base ((e i hi.le).hom.base x) ∈
        (s.center (r i)).support := by
      exact hx
    have h1 := hc (r i) (hr1 i hi) _ hx'
    have hcond : ι (pullback.fst ι (s.projectionToBase (r i)) ((e i hi.le).hom x)) =
        s.projectionToBase (r i) (pullback.snd ι (s.projectionToBase (r i)) ((e i hi.le).hom x)) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [← hr5 i hi.le]
    intro hreg
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hreg
    apply h1
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion ι
      (pullback.fst ι (s.projectionToBase (r i)) ((e i hi.le).hom.base x))
    rw [← hcond]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isRegularLocalRing_stalk_iff_of_isIso ι _).mpr hreg
  · intro i hi
    rw [hr7 i hi, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    have := hnoeth (r i) (hr1 i hi).le
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.isNowhereDense_preimage_of_generalizingMap _ (Flat.generalizingMap _) (s.center (r i)).support.isClosed
      (hnd (r i) (hr1 i hi))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularLocus
