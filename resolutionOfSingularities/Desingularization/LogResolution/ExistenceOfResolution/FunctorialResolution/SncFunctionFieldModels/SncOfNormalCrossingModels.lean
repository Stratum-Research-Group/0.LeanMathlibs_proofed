import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.GoodPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.OpenImmersionStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelIdealSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncOfNormalCrossingModels
open AlgebraicGeometry CategoryTheory

universe u

section

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isNoetherianRing_intLocalizationAtPrime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.goodLoc_empty_of_isRegularLocalRing {X : Scheme.{u}} (x : X) (hr : IsRegularLocalRing (X.presheaf.stalk x)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt X (fun _ : Empty => (∅ : Set X)) x := by
  have := hr
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal (X.presheaf.stalk x))).exists_span_finset_card_eq_spanFinrank
  refine ⟨hr, s.card, fun i => (s.equivFin.symm i : X.presheaf.stalk x), ?_, ?_,
    fun n => n.1.elim, fun a => a.1.elim, fun n => n.1.elim⟩
  · have e : Set.range (fun i => (s.equivFin.symm i : X.presheaf.stalk x)) = (s : Set (X.presheaf.stalk x)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hy
        exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
    rw [e]
    exact hspan
  · rw [hs]
    exact (IsRegularLocalRing.spanFinrank_maximalIdeal).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.function_field_models_snc_of_snc_of_normal_crossings {p : ℕ} [Fact p.Prime]
    (hS : @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncOfPrincipalBoundary.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isNoetherianRing_intLocalizationAtPrime p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.FunctionFieldModelsAreSnc.{u} p := by
  intro Y πY ι BY hreg hcl hun hgood S _ j _ Kf _ _ _ M x
  have hsupp : ∀ x' : S, x' ∈ ((πY.comap j).support : Set S) ↔ j.base x' ∈ (πY.support : Set Y) := by
    intro x'
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  by_cases hz : j.base x ∈ (πY.support : Set Y)
  · obtain ⟨hr0, m, z, hspan, hdim, hσ, ⟨U₀, f₀, hxU₀, hnzd, hU₀⟩, -⟩ := hgood _ hz
    have hGL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt S (fun n => j.base ⁻¹' BY n) x :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.isGoodAtPoint_of_isOpenImmersion j BY x ⟨hr0, m, z, hspan, hdim, hσ⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUle⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (j ⁻¹ᵁ (U₀ : Y.Opens) : S.Opens) from hxU₀) (j ⁻¹ᵁ (U₀ : Y.Opens)).isOpen
    let Ua : S.affineOpens := ⟨U, hU⟩
    have e' : (Ua : S.Opens) ≤ j ⁻¹ᵁ (U₀ : Y.Opens) := fun y hy => hUle hy
    set f := (j.appLE (U₀ : Y.Opens) (Ua : S.Opens) e').hom f₀ with hfdef
    have hf : (πY.comap j).ideal Ua = Ideal.span {f} := by
      rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image πY j U₀ Ua e' {f₀} hU₀, Set.image_singleton]
    have hπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.modelIdeal_eq_spanIn_germ M (πY.comap j) x Ua hxU f hf
    have hgerm : (S.presheaf.germ (Ua : S.Opens) x hxU).hom f =
        (j.stalkMap x).hom ((Y.presheaf.germ (U₀ : Y.Opens) (j.base x) hxU₀).hom f₀) := by
      rw [hfdef, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
        TopCat.Presheaf.germ_res_apply]
    have hfne : f ≠ 0 := by
      intro h0
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.germ_ne_zero_of_mem_nonZeroDivisors U₀ hxU₀ hnzd
      rw [h0, map_zero] at hgerm
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion j x).injective (by rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion_apply]; exact hgerm.symm)
    have hnz : f ∈ nonZeroDivisors Γ(S, (Ua : S.Opens)) := by
      have : Nonempty (Ua : S.Opens) := ⟨⟨x, hxU⟩⟩
      exact mem_nonZeroDivisors_of_ne_zero hfne
    have hunit : ∀ (x' : S) (h : x' ⤳ x),
        (¬ IsUnit (S.presheaf.stalkSpecializes h (S.presheaf.germ Ua.1 x hxU f)) ↔
          ∃ n, x ∈ j.base ⁻¹' BY n ∧ x' ∈ j.base ⁻¹' BY n) := by
      intro x' h
      have hx' : x' ∈ (Ua : S.Opens) := h.mem_open (Ua : S.Opens).isOpen hxU
      rw [show (S.presheaf.stalkSpecializes h).hom ((S.presheaf.germ Ua.1 x hxU).hom f) =
          (S.presheaf.germ Ua.1 x' hx').hom f by
        rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]]
      rw [← Scheme.mem_basicOpen _ _ _ hx']
      have h1 : x' ∉ S.basicOpen f ↔ x' ∈ ((πY.comap j).support : Set S) := by
        change _ ↔ x' ∈ (πY.comap j).support
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := Ua) hx', hf, Scheme.zeroLocus_span,
          Scheme.zeroLocus_singleton]
        rfl
      rw [h1, hsupp, ← hun, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (j.base.hom.map_specializes h).mem_closed (hcl n) hn, hn⟩
      · rintro ⟨n, -, hn⟩
        exact ⟨n, hn⟩
    exact hS Kf S M (fun n => j.base ⁻¹' BY n) x hGL Ua f hxU hnz hunit _ hπ
  · have hx : x ∉ (πY.comap j).support := fun h => hz ((hsupp x).1 h)
    have := hreg (j.base x)
    have hr : IsRegularLocalRing (S.presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion j x)
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let Ua : S.affineOpens := ⟨U, hU⟩
    refine hS Kf S M (fun _ : Empty => (∅ : Set S)) x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.goodLoc_empty_of_isRegularLocalRing x hr) Ua 1 hxU (one_mem _) ?_ _ ?_
    · intro x' h
      simp only [map_one, isUnit_one, not_true_eq_false, false_iff, not_exists]
      intro n
      exact n.elim
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.modelIdeal_eq_spanIn_one_of_notMem_support M _ x hx, map_one, map_one, map_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncOfNormalCrossingModels
