import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.DominationAndCompatibility
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K)
  (f : S' ⟶ S)

private theorem exists_affine_nbhd_aux {X : Scheme.{u}} {x : X} {U : X.Opens} (hx : x ∈ U) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ U := by
  obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)) hx
  exact ⟨⟨V, hV⟩, hxV, hVU⟩

private theorem stalkToField_mem_stalkSubalgebra_aux {T : Scheme.{u}} [IsIntegral T]
    (N : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel T k K) (x : T)
    (s : T.presheaf.stalk x) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField N x s ∈ N.stalkSubalgebra x :=
  Algebra.subset_adjoin (Set.mem_range_self s)

theorem stalkToField_germ_mem_span_of_mem_map (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f) (I : S.IdealSheafData) (y' : S') {V : S.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hyW : y' ∈ W) {b : Γ(S', W)}
    (hb : b ∈ (I.ideal ⟨V, hV⟩).map (f.appLE V W hWV).hom) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom b) ∈ Submodule.span (M'.stalkSubalgebra y') (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M I (f.base y')) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    apply Submodule.subset_span
    rw [germ_appLE_apply f hWV hyW a, stalkToField_stalkMap_of_isCompatible M M' f hC]
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, Set.mem_iUnion.mpr ⟨_, ⟨a, ha, rfl⟩⟩⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have hc := stalkToField_mem_stalkSubalgebra_aux M' y' ((S'.presheaf.germ W y' hyW).hom c)
    have := Submodule.smul_mem _ (⟨_, hc⟩ : M'.stalkSubalgebra y') hx
    simpa [Subalgebra.smul_def] using this

theorem spanIn_germGenerators_comap (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f) (I : S.IdealSheafData) (y' : S') :
    _root_.Desingularization.LogRegularModels.spanIn (M'.stalkSubalgebra y') (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M' (I.comap f) y') = _root_.Desingularization.LogRegularModels.spanIn (M'.stalkSubalgebra y') (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M I (f.base y')) := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro t ht
    simp only [germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe] at ht
    obtain ⟨U, hyU, a, ha, rfl⟩ := ht
    obtain ⟨V, hyV, -⟩ := exists_affine_nbhd_aux (show f.base y' ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨W, hyW, hWle⟩ := exists_affine_nbhd_aux
      (show y' ∈ (U : S'.Opens) ⊓ f ⁻¹ᵁ (V : S.Opens) from ⟨hyU, hyV⟩)
    have hWU : W ≤ U := show (W : S'.Opens) ≤ U from le_trans hWle inf_le_left
    have hWV : (W : S'.Opens) ≤ f ⁻¹ᵁ (V : S.Opens) := le_trans hWle inf_le_right
    have hres : (S'.presheaf.map (homOfLE hWU).op).hom a ∈ (I.comap f).ideal W := by
      rw [← (I.comap f).map_ideal hWU]
      exact Ideal.mem_map_of_mem _ ha
    rw [I.comap_ideal_eq_map_appLE f V W hWV] at hres
    have key := stalkToField_germ_mem_span_of_mem_map M M' f hC I y' V.2 hWV hyW hres
    have e : (S'.presheaf.germ W y' hyW).hom ((S'.presheaf.map (homOfLE hWU).op).hom a) =
        (S'.presheaf.germ U y' hyU).hom a := by
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [e] at key
    exact key
  · rw [Submodule.span_le]
    intro t ht
    simp only [germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe] at ht
    obtain ⟨V, hyV, a, ha, rfl⟩ := ht
    obtain ⟨W, hyW, hWV⟩ := exists_affine_nbhd_aux (show y' ∈ f ⁻¹ᵁ (V : S.Opens) from hyV)
    apply Submodule.subset_span
    simp only [germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
    refine ⟨W, hyW, _, I.appLE_mem_comap_ideal f V W hWV ha, ?_⟩
    rw [germ_appLE_apply f hWV hyW a]
    exact stalkToField_stalkMap_of_isCompatible M M' f hC y' _

theorem mem_stalkSubalgebra_genericPoint {T : Scheme.{u}} [IsIntegral T] (N : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel T k K) (r : K) : r ∈ N.stalkSubalgebra (genericPoint T) := by
  obtain ⟨s, rfl⟩ := N.bij.2 r
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq T.presheaf s
  refine Algebra.subset_adjoin ⟨(T.presheaf.germ U (genericPoint T) hU).hom a, ?_⟩
  exact congrArg N.φ (stalkToFunctionField_germ (genericPoint T) U hU a)

theorem dominates_genericPoint : _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra (genericPoint S')) (M.stalkSubalgebra (genericPoint S)) := by
  refine ⟨fun r _ => mem_stalkSubalgebra_genericPoint M' r, fun r hr =>
    ⟨mem_stalkSubalgebra_genericPoint M' r, fun hu => hr.2
      ⟨mem_stalkSubalgebra_genericPoint M r, hu.2.1, mem_stalkSubalgebra_genericPoint M _⟩⟩⟩

end SectionSubalgebras

theorem existsIdealSheafOfPullback (k : Type u) [Field k] : Desingularization.SemistableReduction.SchemeModels.ExistsIdealSheafOfPullback k := by
  intro K _ _ S S' _ _ M M' f I hI hC
  have hgen : genericPoint S = f.base (genericPoint S') :=
    SectionSubalgebras.eq_base_of_dominates M M' f _ _ hC (SectionSubalgebras.dominates_genericPoint M M')
  refine ⟨I.comap f, ?_, ?_⟩
  · intro hbot
    apply hI
    let ι := {U : S.affineOpens // genericPoint S ∈ (U : S.Opens)}
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i : ι => i.1) ?_ ?_
    · refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨V, hxV, -⟩ := SectionSubalgebras.exists_affine_nbhd_aux (show x ∈ (⊤ : S.Opens) from trivial)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, SectionSubalgebras.genericPoint_mem hxV⟩, hxV⟩
    · rintro ⟨U, hgU⟩
      rw [Scheme.IdealSheafData.ideal_bot]
      refine le_antisymm (fun a ha => ?_) bot_le
      rw [Pi.bot_apply, Ideal.mem_bot]
      have hmem : SectionSubalgebras.stalkToField M (genericPoint S) ((S.presheaf.germ U (genericPoint S) hgU).hom a) ∈
          LogRegularModels.spanIn (M'.stalkSubalgebra (genericPoint S'))
            (SectionSubalgebras.germGenerators M I (f.base (genericPoint S'))) := by
        apply Submodule.subset_span
        rw [← hgen]
        simp only [SectionSubalgebras.germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
        exact ⟨U, hgU, a, ha, rfl⟩
      rw [← SectionSubalgebras.spanIn_germGenerators_comap M M' f hC I, hbot] at hmem
      have hsub : SectionSubalgebras.germGenerators M' ⊥ (genericPoint S') ⊆ ({0} : Set K) := by
        intro g hg
        simp only [SectionSubalgebras.germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe,
          Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at hg
        obtain ⟨_, _, _, rfl, rfl⟩ := hg
        simp
      have h0 := Submodule.span_mono (R := M'.stalkSubalgebra (genericPoint S')) hsub hmem
      rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at h0
      have h1 : (S.presheaf.germ U (genericPoint S) hgU).hom a = 0 :=
        SectionSubalgebras.stalkToField_injective M _ (by rw [h0, map_zero])
      exact germ_injective_of_isIntegral S (genericPoint S) hgU (by rw [map_zero]; exact h1)
  · intro x'
    ext t
    constructor
    · rintro ⟨x, hx, ht⟩
      obtain rfl := stalkSubalgebra_injective M' hx
      change t ∈ LogRegularModels.spanIn _ (SectionSubalgebras.germGenerators M' (I.comap f) x) at ht
      rw [SectionSubalgebras.spanIn_germGenerators_comap M M' f hC I x] at ht
      refine Submodule.span_mono ?_ ht
      intro g hg
      exact ⟨M.stalkSubalgebra (f.base x), ⟨f.base x, rfl⟩,
        SectionSubalgebras.dominates_of_isCompatible M M' f hC x, f.base x, rfl, Submodule.subset_span hg⟩
    · intro ht
      refine ⟨x', rfl, ?_⟩
      change t ∈ LogRegularModels.spanIn _ (SectionSubalgebras.germGenerators M' (I.comap f) x')
      rw [SectionSubalgebras.spanIn_germGenerators_comap M M' f hC I x']
      refine (Submodule.span_le.mpr ?_) ht
      rintro s ⟨R, ⟨y, rfl⟩, hdom, x, hx, hs⟩
      obtain rfl := stalkSubalgebra_injective M hx
      obtain rfl := SectionSubalgebras.eq_base_of_dominates M M' f x x' hC hdom
      exact SectionSubalgebras.spanIn_subset_of_le hdom.1 hs

end Desingularization.SemistableReduction.SchemeModels
