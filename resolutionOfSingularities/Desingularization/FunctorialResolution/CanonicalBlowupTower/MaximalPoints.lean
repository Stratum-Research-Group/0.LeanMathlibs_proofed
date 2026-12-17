import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.FunctorialResolution.LocalBaseChange.DensityUnderFlatMaps
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.ReducedBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution.Ingredients

def IsMaximalPoint {X : Scheme.{u}} (x : X) : Prop := ∀ y : X, y ⤳ x → y = x

theorem isMaximalPoint_map_of_generalizingMap {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap f) {x : X}
    (hx : IsMaximalPoint x) : IsMaximalPoint (f x) := by
  intro y hy
  obtain ⟨x', hx', rfl⟩ := hf hy
  rw [hx x' hx']

theorem isMaximalPoint_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)] {x : X}
    (hx : f x ∈ V) (hmax : IsMaximalPoint x) : IsMaximalPoint (f x) := by
  have hg : IsOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f) := by
    rw [← morphismRestrict_ι]; infer_instance
  have ha : IsMaximalPoint (X := (f ⁻¹ᵁ V).toScheme) ⟨x, hx⟩ := by
    intro y hy
    have h1 := hmax _ (hy.map (f ⁻¹ᵁ V).ι.continuous)
    apply Subtype.ext
    exact h1
  have h2 := isMaximalPoint_map_of_generalizingMap ((f ⁻¹ᵁ V).ι ≫ f)
    ((f ⁻¹ᵁ V).ι ≫ f).isOpenEmbedding.generalizingMap ha
  exact h2

theorem isMaximalPoint_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] {x : X} (hx : IsMaximalPoint x) : IsMaximalPoint (f x) := by
  exact isMaximalPoint_map_of_generalizingMap f (Flat.generalizingMap f) hx

theorem isLocallyNoetherian_of_isNormalizedBlowup {S X : Scheme.{u}} [IsLocallyNoetherian S] {f : X ⟶ S}
    {I : S.IdealSheafData} (h : IsNormalizedBlowup f I) : IsLocallyNoetherian X := by
  have := NormalizedBlowupComposition.isProper_of_isNormalizedBlowup h
  exact LocallyOfFiniteType.isLocallyNoetherian f

theorem isMaximalPoint_of_isNormalizedBlowup {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] {f : X ⟶ S}
    {I : S.IdealSheafData} (h : IsNormalizedBlowup f I) {x : X} (hx : IsMaximalPoint x) : IsMaximalPoint (f x) := by
  have := isLocallyNoetherian_of_isNormalizedBlowup h
  have hd := Composition.dense_compl_support_of_isEffectiveCartier
    (Composition.isEffectiveCartier_comap_of_isNormalizedBlowup h)
  have hx1 : x ∈ ((I.comap f).support : Set X)ᶜ :=
    LocalBaseChange.mem_of_dense_open_of_generic hx (I.comap f).support.isClosed.isOpen_compl hd
  obtain ⟨B, b, ν, hb, hνb, -, -, U, -, hU, hUd⟩ := h
  have hx2 : x ∈ ν ⁻¹ᵁ U :=
    LocalBaseChange.mem_of_dense_open_of_generic hx (ν ⁻¹ᵁ U).isOpen hUd
  have := hU
  have h1 : IsMaximalPoint (ν x) := isMaximalPoint_of_isIso_restrict ν U hx2 hx
  have hfx : f x = b (ν x) := by rw [← hνb]; rfl
  have hx3 : b (ν x) ∉ I.support := by
    rw [← hfx, ← Scheme.IdealSheafData.mem_support_comap]; exact hx1
  let V : S.Opens := ⟨(I.support : Set S)ᶜ, I.support.isClosed.isOpen_compl⟩
  have := TowerAppend.isIso_restrict_of_disjoint_support hb V (fun y hy => hy)
  rw [hfx]
  exact isMaximalPoint_of_isIso_restrict b V hx3 h1

theorem mem_nonZeroDivisors_stalk_of_isMaximalPoint {Z U : Scheme.{u}} [IsAffine U] [IsReduced U] [IsLocallyNoetherian U] (u : Z ⟶ U)
    (hmax : ∀ z : Z, IsMaximalPoint z → IsMaximalPoint (u z)) (z : Z) [IsDomain (Z.presheaf.stalk z)] (t : Γ(U, ⊤))
    (ht : t ∈ nonZeroDivisors Γ(U, ⊤)) :
    (u.appTop ≫ Z.presheaf.germ ⊤ z trivial).hom t ∈ nonZeroDivisors (Z.presheaf.stalk z) := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro h0
  obtain ⟨η, hηz, hηc⟩ := GenericPoints.exists_generic_point_specializes z
  have hηmax : IsMaximalPoint η := fun y hy => GenericPoints.eq_of_specializes_generic hηc hy
  have huη := hmax η hηmax
  have hdense : Dense ((U.basicOpen t : U.Opens) : Set U) := by
    rw [dense_iff_inter_open]
    rintro W hW ⟨w, hw⟩
    by_contra hne
    let W' : U.Opens := ⟨W, hW⟩
    have hbot : U.basicOpen (U.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op t) = ⊥ := by
      rw [Scheme.basicOpen_res]
      ext y
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
        TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyW hyt
      exact hne ⟨y, hyW, hyt⟩
    rw [basicOpen_eq_bot_iff] at hbot
    have hg := Composition.germ_ne_zero_of_mem_nonZeroDivisors ⟨⊤, isAffineOpen_top U⟩ ht w trivial
    apply hg
    have := congrArg (U.presheaf.germ W' w hw) hbot
    rw [map_zero, TopCat.Presheaf.germ_res_apply] at this
    exact this
  have hmem : u η ∈ U.basicOpen t :=
    LocalBaseChange.mem_of_dense_open_of_generic huη (U.basicOpen t).isOpen hdense
  have hη' : η ∈ Z.basicOpen (u.app ⊤ t) := by
    rw [← Scheme.preimage_basicOpen]; exact hmem
  have hunit : IsUnit (Z.presheaf.germ ⊤ η (show η ∈ (⊤ : Z.Opens) from trivial) (u.app ⊤ t)) :=
    (Z.mem_basicOpen _ η _).1 hη'
  have key : Z.presheaf.germ ⊤ η (show η ∈ (⊤ : Z.Opens) from trivial) (u.app ⊤ t) =
      Z.presheaf.stalkSpecializes hηz (Z.presheaf.germ ⊤ z (show z ∈ (⊤ : Z.Opens) from trivial) (u.app ⊤ t)) := by
    rw [← TopCat.Presheaf.germ_stalkSpecializes Z.presheaf (show z ∈ (⊤ : Z.Opens) from trivial) hηz]
    rfl
  have h0' : Z.presheaf.germ ⊤ z (show z ∈ (⊤ : Z.Opens) from trivial) (u.app ⊤ t) = 0 := h0
  rw [key, h0', map_zero] at hunit
  exact not_isUnit_zero hunit

end Desingularization.FunctorialResolution.CanonicalBlowupTower
