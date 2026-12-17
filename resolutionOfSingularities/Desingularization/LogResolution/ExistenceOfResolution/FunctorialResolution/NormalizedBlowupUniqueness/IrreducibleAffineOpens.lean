import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.NormalizationUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IrreducibleAffineOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.basicOpen_eq_bot_of_generic_not_mem {X : Scheme.{u}} {U : X.Opens} {x : X} (s : Γ(X, U)) (hx : x ∉ X.basicOpen s)
    (hgen : ∀ z ∈ U, x ⤳ z) : X.basicOpen s = ⊥ :=
  eq_bot_iff.2 fun z hz => (hx ((hgen z (X.basicOpen_le s hz)).mem_open (X.basicOpen s).isOpen hz)).elim

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.germ_injective_of_generic {X : Scheme.{u}} [IsReduced X] {U : X.Opens} {x : X} (hx : x ∈ U)
    (hgen : ∀ z ∈ U, x ⤳ z) : Function.Injective (X.presheaf.germ U x hx) := by
  rw [injective_iff_map_eq_zero (X.presheaf.germ U x hx).hom]
  intro s hs
  have hx' : x ∉ X.basicOpen s := by
    rw [Scheme.mem_basicOpen X s x hx, hs]; exact not_isUnit_zero
  exact eq_zero_of_basicOpen_eq_bot s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.basicOpen_eq_bot_of_generic_not_mem s hx' hgen)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_irreducible_affineOpen_of_domain_stalk {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X)
    (hd : IsDomain (X.presheaf.stalk x)) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ IsIrreducible ((U : X.Opens) : Set X) := by
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hxU0, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := IsLocallyNoetherian.component_noetherian ⟨U0, hU0⟩
  have : NoetherianSpace U0 := noetherianSpace_of_isAffineOpen U0 hU0
  have hS : IsIrreducible {y : X | y ⤳ x} := by
    rw [← Scheme.range_fromSpecStalk]
    have : IrreducibleSpace (Spec (X.presheaf.stalk x)) :=
      inferInstanceAs (IrreducibleSpace (PrimeSpectrum (X.presheaf.stalk x)))
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  let x' : U0 := ⟨x, hxU0⟩
  set S' : Set U0 := Subtype.val ⁻¹' {y : X | y ⤳ x} with hS'def
  have hS' : IsIrreducible S' :=
    ⟨⟨x', specializes_rfl⟩, hS.2.preimage U0.isOpenEmbedding'⟩
  have hcomp : ∀ Z ∈ irreducibleComponents U0, x' ∈ Z → Z = closure S' := by
    intro Z hZ hxZ
    obtain ⟨ζ, hζ⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have h1 : ζ ∈ S' := (hζ.specializes hxZ).map continuous_subtype_val
    have h2 : Z ⊆ closure S' := by
      rw [← hζ.def]; exact closure_mono (Set.singleton_subset_iff.2 h1)
    exact le_antisymm h2 (hZ.2 hS'.closure h2)
  set O : Set U0 := (⋃₀ (irreducibleComponents U0 \ {closure S'}))ᶜ with hOdef
  have hOo : IsOpen O := by
    rw [hOdef, Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hxO : x' ∈ O := by
    rintro ⟨Z, ⟨hZ, hne⟩, hxZ⟩
    exact hne (hcomp Z hZ hxZ)
  have hOsub : O ⊆ closure S' := by
    intro y hy
    by_contra hyn
    apply hy
    refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩,
      mem_irreducibleComponent⟩
    intro he
    rw [Set.mem_singleton_iff] at he
    exact hyn (he ▸ mem_irreducibleComponent)
  have hOi : IsIrreducible O := ⟨⟨x', hxO⟩, hS'.closure.2.open_subset hOo hOsub⟩
  have hO'o : IsOpen (Subtype.val '' O : Set X) := U0.isOpenEmbedding'.isOpenMap _ hOo
  have hO'i : IsIrreducible (Subtype.val '' O : Set X) :=
    hOi.image _ continuous_subtype_val.continuousOn
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (⟨x', hxO, rfl⟩ : x ∈ Subtype.val '' O) hO'o
  exact ⟨⟨V, hV⟩, hxV, ⟨⟨x, hxV⟩, hO'i.2.open_subset V.isOpen hVO⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IrreducibleAffineOpens
