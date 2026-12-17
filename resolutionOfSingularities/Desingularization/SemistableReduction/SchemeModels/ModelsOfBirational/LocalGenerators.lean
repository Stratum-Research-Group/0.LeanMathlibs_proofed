import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.ClosedPointLifts
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace ModelsOfBirational

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_image_eq_image_ideal_map (P : Subalgebra k K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Set A) :
    _root_.Desingularization.LogRegularModels.spanIn P ((fun a => (ρ a : K)) '' s) = (fun z : P => (z : K)) '' (Ideal.map ρ (Ideal.span s) : Set P) := by
  rw [Ideal.map_span, _root_.Desingularization.LogRegularModels.spanIn.eq_1]
  have h1 : ((fun a => (ρ a : K)) '' s) = (Algebra.linearMap P K) '' (ρ '' s) := by
    rw [Set.image_image]
    rfl
  rw [h1, ← Submodule.map_span, Submodule.map_coe]
  rfl

theorem ideal_map_eq_span_singleton_of_spanIn_eq (P : Subalgebra k K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Ideal A) (j : P)
    (h : _root_.Desingularization.LogRegularModels.spanIn P ((fun a => (ρ a : K)) '' (s : Set A)) = _root_.Desingularization.LogRegularModels.spanIn P {(j : K)}) : Ideal.map ρ s = Ideal.span {j} := by
  have h1 := spanIn_image_eq_image_ideal_map P ρ (s : Set A)
  have h2 := spanIn_image_eq_image_ideal_map P (RingHom.id P) {j}
  rw [Ideal.span_eq] at h1
  simp only [Ideal.map_id, Set.image_singleton, RingHom.id_apply] at h2
  rw [h1, h2] at h
  exact SetLike.coe_injective (Set.image_injective.mpr Subtype.coe_injective h)
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

noncomputable def localGenerators (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) : Set K :=
  (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a))) '' (I.ideal U : Set Γ(S, (U : S.Opens)))

theorem localGenerators_subset (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) :
    Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.localGenerators M I x U hx ⊆ M.stalkSubalgebra x := by
  rintro _ ⟨a, -, rfl⟩
  exact Algebra.subset_adjoin (Set.mem_range_self _)

private theorem germ_comp_res_hom {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE h).op).hom =
      (X.presheaf.germ V x (h hx)).hom := by
  rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_res]

theorem localGenerators_subset_spanIn (I : S.IdealSheafData) (x : S) (U V : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (hxV : x ∈ (V : S.Opens)) : Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.localGenerators M I x V hxV ⊆ _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.localGenerators M I x U hx) := by
  obtain ⟨W, hW, hxW, hWle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens S))
    (show x ∈ (U : S.Opens) ⊓ (V : S.Opens) from ⟨hx, hxV⟩)
  have hWU' : W ≤ (U : S.Opens) := hWle.trans inf_le_left
  have hWV' : W ≤ (V : S.Opens) := hWle.trans inf_le_right
  have hWU : (⟨W, hW⟩ : S.affineOpens) ≤ U := hWU'
  have hWV : (⟨W, hW⟩ : S.affineOpens) ≤ V := hWV'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S.presheaf.stalk x →+* M.stalkSubalgebra x,
      ∀ t, (ψ t : K) = AffineCharts.stalkToField M x t :=
    ⟨(AffineCharts.stalkToField M x).codRestrict (M.stalkSubalgebra x)
      (stalkToField_mem_stalkSubalgebra M x), fun _ => rfl⟩
  rintro _ ⟨a, ha, rfl⟩
  have h1 : (S.presheaf.map (homOfLE hWV').op).hom a ∈
      Ideal.map (S.presheaf.map (homOfLE hWU').op).hom (I.ideal U) := by
    have e : Ideal.map (S.presheaf.map (homOfLE hWU').op).hom (I.ideal U) =
        Ideal.map (S.presheaf.map (homOfLE hWV').op).hom (I.ideal V) :=
      (I.map_ideal hWU).trans (I.map_ideal hWV).symm
    rw [e]
    exact Ideal.mem_map_of_mem _ ha
  have h2 := Ideal.mem_map_of_mem (ψ.comp (S.presheaf.germ W x hxW).hom) h1
  rw [Ideal.map_map, RingHom.comp_assoc, germ_comp_res_hom hWU' x hxW] at h2
  have key := spanIn_image_eq_image_ideal_map (M.stalkSubalgebra x)
    (ψ.comp (S.presheaf.germ (U : S.Opens) x hx).hom) (I.ideal U : Set Γ(S, (U : S.Opens)))
  rw [Ideal.span_eq] at key
  have hgen : (fun b => ((ψ.comp (S.presheaf.germ (U : S.Opens) x hx).hom) b : K)) ''
      (I.ideal U : Set Γ(S, (U : S.Opens))) = localGenerators M I x U hx := by
    unfold localGenerators
    congr 1
    funext b
    simp only [RingHom.comp_apply, hψ]
    rfl
  rw [← hgen, key]
  refine ⟨_, h2, ?_⟩
  have e := DFunLike.congr_fun (germ_comp_res_hom hWV' x hxW) a
  simp only [RingHom.comp_apply] at e ⊢
  rw [e, hψ]
  rfl
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem idealOfIdealSheaf_stalkSubalgebra_eq_spanIn (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (x : S) (U : S.affineOpens)
    (hx : x ∈ (U : S.Opens)) : M.idealOfIdealSheaf I (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.localGenerators M I x U hx) := by
  have hinj : ∀ y z : S, M.stalkSubalgebra y = M.stalkSubalgebra z → y = z := by
    intro y z hyz
    refine hDU K S M (M.stalkSubalgebra z) y z (hPL K S M z) ?_ (Domination.dominates_refl _)
    rw [hyz]
    exact Domination.dominates_refl _
  rw [Domination.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_germGenerators M hinj I x,
    Domination.germGenerators.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1,
    _root_.Desingularization.LogRegularModels.spanIn.eq_1]
  apply le_antisymm
  · apply SetLike.coe_subset_coe.mpr
    rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨V, hxV, hz⟩ := hz
    exact localGenerators_subset_spanIn M I x U V hx hxV hz
  · apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_mono
    intro z hz
    exact Set.mem_iUnion₂.mpr ⟨U, hx, hz⟩

theorem isLocalSubalgebra_stalkSubalgebra (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (x : S) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (M.stalkSubalgebra x) := by
  exact (BirationalAlgebra.Localizations.mem_spec_iff.mp (hPL K S M x)).1

theorem not_mem_support_of_one_mem (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (x : S)
    (h1 : (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x)) : x ∉ I.support := by
  obtain ⟨W, hW, hxW, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens S))
    (show x ∈ (⊤ : S.Opens) from trivial)
  have hx : x ∈ ((⟨W, hW⟩ : S.affineOpens) : S.Opens) := hxW
  rw [idealOfIdealSheaf_stalkSubalgebra_eq_spanIn M hDU hPL I x ⟨W, hW⟩ hx] at h1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S.presheaf.stalk x →+* M.stalkSubalgebra x,
      ∀ t, (ψ t : K) = AffineCharts.stalkToField M x t :=
    ⟨(AffineCharts.stalkToField M x).codRestrict (M.stalkSubalgebra x)
      (stalkToField_mem_stalkSubalgebra M x), fun _ => rfl⟩
  have key := spanIn_image_eq_image_ideal_map (M.stalkSubalgebra x)
    (ψ.comp (S.presheaf.germ W x hxW).hom) (I.ideal ⟨W, hW⟩ : Set Γ(S, W))
  rw [Ideal.span_eq] at key
  have hgen : (fun b => ((ψ.comp (S.presheaf.germ W x hxW).hom) b : K)) ''
      (I.ideal ⟨W, hW⟩ : Set Γ(S, W)) = localGenerators M I x ⟨W, hW⟩ hx := by
    unfold localGenerators
    congr 1
    funext b
    simp only [RingHom.comp_apply, hψ]
    rfl
  rw [← hgen, key] at h1
  obtain ⟨p, hp, hp1⟩ := h1
  have hp1' : p = 1 := Subtype.ext hp1
  have htop : Ideal.map (ψ.comp (S.presheaf.germ W x hxW).hom) (I.ideal ⟨W, hW⟩) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (hp1' ▸ hp)
  have hψinj : Function.Injective ψ := fun a b hab => by
    apply AffineCharts.stalkToField_injective M x
    rw [← hψ, ← hψ, hab]
  have hψsurj : Function.Surjective ψ := by
    intro q
    have hq : (q : K) ∈ AffineCharts.stalkImage M x := by
      rw [← AffineCharts.stalkSubalgebra_eq_stalkImage]
      exact q.2
    obtain ⟨t, ht⟩ : ∃ t, AffineCharts.stalkToField M x t = q := by
      rw [AffineCharts.stalkImage.eq_1] at hq
      exact hq
    exact ⟨t, Subtype.ext ((hψ t).trans ht)⟩
  have hstalk : Ideal.map (S.presheaf.germ W x hxW).hom (I.ideal ⟨W, hW⟩) = ⊤ := by
    have h3 : Ideal.map ψ (Ideal.map (S.presheaf.germ W x hxW).hom (I.ideal ⟨W, hW⟩)) = ⊤ := by
      rw [Ideal.map_map]
      exact htop
    have h4 := Ideal.comap_map_of_surjective ψ hψsurj
      (Ideal.map (S.presheaf.germ W x hxW).hom (I.ideal ⟨W, hW⟩))
    have hker : Ideal.comap ψ ⊥ = ⊥ := (RingHom.injective_iff_ker_eq_bot ψ).mp hψinj
    rw [h3, Ideal.comap_top, hker, sup_bot_eq] at h4
    exact h4.symm
  intro hsupp
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff] at hsupp
  have hle : Ideal.map (S.presheaf.germ W x hxW).hom (I.ideal ⟨W, hW⟩) ≤
      IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have hnot := hsupp f hf
    rw [Scheme.mem_basicOpen S f x hxW] at hnot
    exact (IsLocalRing.mem_maximalIdeal _).mpr hnot
  rw [hstalk] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp hle)
end
end ModelsOfBirational
end Desingularization.SemistableReduction.SchemeModels
