import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.LocalGenerators
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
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
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem dominates_modelOfBirational (x' : S') : _root_.Desingularization.LogRegularModels.Dominates ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  have hrefl : _root_.Desingularization.LogRegularModels.Dominates
      ((modelOfBirational M f U0 hU0).stalkSubalgebra x') ((modelOfBirational M f U0 hU0).stalkSubalgebra x') :=
    ⟨le_rfl, subset_rfl⟩
  have := isLocalHom_stalkToSubalgebra (modelOfBirational M f U0 hU0) hrefl
  refine dominates_stalkSubalgebra_of_isLocalHom M
    ((stalkToSubalgebra (modelOfBirational M f U0 hU0) x' _ hrefl.1).comp (f.stalkMap x').hom) ?_
  intro a
  exact compat_modelOfBirational M f U0 hU0 x' a

theorem germ_appLE_apply (V : S.Opens) (W : S'.Opens) (e : W ≤ f ⁻¹ᵁ V) (x' : S') (hx : x' ∈ W) (a : Γ(S, V)) :
    (S'.presheaf.germ W x' hx).hom ((f.appLE V W e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx)).hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  exact S'.presheaf.germ_res_apply (homOfLE e) x' hx _

omit [IsIntegral S'] in
theorem germ_presheaf_map_apply {X : Scheme.{u}} (W1 W2 : X.Opens) (i : W1 ⟶ W2) (x : X) (hx1 : x ∈ W1) (a : Γ(X, W2)) :
    (X.presheaf.germ W1 x hx1).hom ((X.presheaf.map i.op).hom a) = (X.presheaf.germ W2 x (i.le hx1)).hom a := by
  exact X.presheaf.germ_res_apply i x hx1 a

private theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R T) = _root_.Desingularization.LogRegularModels.spanIn R' T := by
  show (↑(Submodule.span R' (↑(Submodule.span R T) : Set K)) : Set K) = ↑(Submodule.span R' T)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span hw
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
        have hr : r • a = (⟨(r : K), h r.2⟩ : R') • a := rfl
        rw [hr]
        exact Submodule.smul_mem _ _ ha
  · exact Submodule.span_mono Submodule.subset_span

private theorem exists_mem_spanIn_eq_singleton {P : Subalgebra k K}
    (hP : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra P) {J : Set K} {τ : K} (hτ : τ ≠ 0)
    (h : _root_.Desingularization.LogRegularModels.spanIn P J = _root_.Desingularization.LogRegularModels.spanIn P {τ}) :
    ∃ t ∈ J, t ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn P J = _root_.Desingularization.LogRegularModels.spanIn P {t} := by
  classical
  have hunit : ∀ a : P, _root_.Desingularization.LogRegularModels.IsUnitIn P (a : K) → IsUnit a := by
    rintro a ⟨-, ha0, hainv⟩
    have hmul : a * ⟨(a : K)⁻¹, hainv⟩ = 1 := by
      apply Subtype.ext
      show (a : K) * (a : K)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    exact ⟨⟨a, ⟨(a : K)⁻¹, hainv⟩, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
  letI : IsLocalRing P := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hP a a.2 with h1 | h1
    · exact Or.inl (hunit a h1)
    · exact Or.inr (hunit (1 - a) h1)
  by_contra hcon
  push Not at hcon
  let N : Submodule P K := Submodule.map (LinearMap.toSpanSingleton P K τ) (IsLocalRing.maximalIdeal P)
  have hJN : J ⊆ N := by
    intro t ht
    have htτ : t ∈ Submodule.span P {τ} := by
      have h2 : t ∈ _root_.Desingularization.LogRegularModels.spanIn P J := Submodule.subset_span ht
      rw [h] at h2
      exact h2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp htτ
    refine ⟨a, ?_, rfl⟩
    show a ∈ IsLocalRing.maximalIdeal P
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hcon (a • τ) ht
    · exact fun h0 => hτ ((hu.smul_eq_zero).mp h0)
    · rw [h]
      show (↑(Submodule.span P {τ}) : Set K) = ↑(Submodule.span P {a • τ})
      rw [Submodule.span_singleton_smul_eq hu]
  have hτN : τ ∈ N := by
    have h2 : τ ∈ _root_.Desingularization.LogRegularModels.spanIn P {τ} := Submodule.subset_span rfl
    rw [← h] at h2
    exact (Submodule.span_le.mpr hJN) h2
  obtain ⟨m, hm, hmτ⟩ := hτN
  rw [LinearMap.toSpanSingleton_apply, Subalgebra.smul_def] at hmτ
  have hm1 : (m : K) = 1 := mul_right_cancel₀ hτ (hmτ.trans (one_mul τ).symm)
  have hm1' : m = 1 := Subtype.ext hm1
  exact (IsLocalRing.maximalIdeal.isMaximal P).ne_top ((Ideal.eq_top_iff_one _).mpr (hm1' ▸ hm))

theorem exists_generator_modelOfBirational (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x' : S') : ∃ t ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')), t ≠ 0 ∧
      _root_.Desingularization.LogRegularModels.spanIn ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).stalkSubalgebra x') (M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) = _root_.Desingularization.LogRegularModels.spanIn ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).stalkSubalgebra x') {t} := by
  classical
  obtain ⟨U', g, hxU', hg, hU'⟩ := hf.1 x'
  obtain ⟨V0, hV0, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show f.base x' ∈ (⊤ : S.Opens) from trivial)
  let V : S.affineOpens := ⟨V0, hV0⟩
  have hxV' : f.base x' ∈ (V : S.Opens) := hxV
  obtain ⟨r, hrle, hxr⟩ := U'.2.exists_basicOpen_le (V := f ⁻¹ᵁ V0) ⟨x', hxV⟩ hxU'
  let W : S'.affineOpens := S'.affineBasicOpen r
  have hWU' : (W : S'.Opens) ≤ (U' : S'.Opens) := S'.basicOpen_le r
  have hWV : (W : S'.Opens) ≤ f ⁻¹ᵁ (V : S.Opens) := hrle
  have hxW : x' ∈ (W : S'.Opens) := hxr
  set gW := (S'.presheaf.map (homOfLE hWU').op).hom g with hgW
  have hWideal : (I.comap f).ideal W = Ideal.span {gW} := by
    rw [← (I.comap f).map_ideal_basicOpen U' r, hU', Ideal.map_span, Set.image_singleton]
    rfl
  have hmap : Ideal.map (f.appLE (V : S.Opens) (W : S'.Opens) hWV).hom (I.ideal V) = Ideal.span {gW} := by
    rw [← Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f V W hWV, hWideal]
  let R' := (modelOfBirational M f U0 hU0).stalkSubalgebra x'
  let ρ' : Γ(S', (W : S'.Opens)) →+* R' :=
    (stalkToSubalgebra (modelOfBirational M f U0 hU0) x' R' le_rfl).comp (S'.presheaf.germ (W : S'.Opens) x' hxW).hom
  have hloc : localGenerators M I (f.base x') V hxV' =
      (fun a => ((ρ'.comp (f.appLE (V : S.Opens) (W : S'.Opens) hWV).hom) a : K)) '' (I.ideal V : Set _) := by
    rw [localGenerators.eq_1]
    apply Set.image_congr
    intro a _
    show _ = (modelOfBirational M f U0 hU0).φ ((stalkToFunctionField x').hom
      ((S'.presheaf.germ (W : S'.Opens) x' hxW).hom ((f.appLE (V : S.Opens) (W : S'.Opens) hWV).hom a)))
    rw [germ_appLE_apply f (V : S.Opens) (W : S'.Opens) hWV x' hxW a]
    exact (compat_modelOfBirational M f U0 hU0 x' _).symm
  have hRR' : M.stalkSubalgebra (f.base x') ≤ R' := (dominates_modelOfBirational M f U0 hU0 x').1
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R' (M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) =
      _root_.Desingularization.LogRegularModels.spanIn R' {((ρ' gW : R') : K)} := by
    rw [idealOfIdealSheaf_stalkSubalgebra_eq_spanIn M hDU hPL I (f.base x') V hxV', spanIn_spanIn_of_le hRR', hloc,
      spanIn_image_eq_image_ideal_map, Ideal.span_eq, ← Ideal.map_map, hmap,
      show ({((ρ' gW : R') : K)} : Set K) = (fun a => (ρ' a : K)) '' {gW} by rw [Set.image_singleton],
      spanIn_image_eq_image_ideal_map]
  have hτ : ((ρ' gW : R') : K) ≠ 0 := by
    have hg0 : g ≠ 0 := by
      haveI : Nonempty (U' : S'.Opens) := ⟨⟨x', hxU'⟩⟩
      exact nonZeroDivisors.ne_zero hg
    show (modelOfBirational M f U0 hU0).φ ((stalkToFunctionField x').hom
      ((S'.presheaf.germ (W : S'.Opens) x' hxW).hom gW)) ≠ 0
    rw [hgW, germ_presheaf_map_apply (W : S'.Opens) (U' : S'.Opens) (homOfLE hWU') x' hxW g]
    intro h0
    apply hg0
    have h1 := (modelOfBirational M f U0 hU0).bij.1 (h0.trans (map_zero _).symm)
    unfold stalkToFunctionField at h1
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply] at h1
    exact germ_injective_of_isIntegral S' _ _ (h1.trans (map_zero _).symm)
  obtain ⟨t, htJ, ht0, htsp⟩ := exists_mem_spanIn_eq_singleton
    (isLocalSubalgebra_stalkSubalgebra (modelOfBirational M f U0 hU0) hPL x') hτ hspan
  exact ⟨t, htJ, ht0, htsp⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

private theorem spanIn_subset_of_subset_subalgebra {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R T ⊆ R := by
  intro z hz
  change z ∈ Submodule.span R T at hz
  induction hz using Submodule.span_induction with
  | mem w hw => exact hT hw
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha =>
      rw [Subalgebra.smul_def]
      exact R.mul_mem r.2 ha

theorem idealOfIdealSheaf_subset_stalkSubalgebra (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (x : S) :
    M.idealOfIdealSheaf I (M.stalkSubalgebra x) ⊆ M.stalkSubalgebra x := by
  intro z hz
  obtain ⟨y, hy, hz⟩ := hz
  refine spanIn_subset_of_subset_subalgebra ?_ hz
  intro w hw
  simp only [Set.mem_iUnion, Set.mem_image] at hw
  obtain ⟨U, hU, a, -, rfl⟩ := hw
  rw [← hy]
  exact Algebra.subset_adjoin ⟨_, rfl⟩

omit [IsIntegral S] in
theorem spanIn_eq_singleton_of_subset_of_mem {L : Subalgebra k K} {J : Set K} {t : K} (hJ : J ⊆ _root_.Desingularization.LogRegularModels.spanIn L {t}) (ht : t ∈ J) :
    _root_.Desingularization.LogRegularModels.spanIn L J = _root_.Desingularization.LogRegularModels.spanIn L {t} := by
  show (↑(Submodule.span L J) : Set K) = ↑(Submodule.span L {t})
  congr 1
  exact le_antisymm (Submodule.span_le.mpr hJ) (Submodule.span_mono (Set.singleton_subset_iff.mpr ht))

omit [IsIntegral S] in
theorem subset_spanIn_singleton_of_adjoin_div_le {L : Subalgebra k K} {R : Set K} {J : Set K} {t : K} (ht0 : t ≠ 0)
    (hT : Algebra.adjoin k (R ∪ (fun f => f / t) '' J) ≤ L) : J ⊆ _root_.Desingularization.LogRegularModels.spanIn L {t} := by
  intro f hf
  have hmem : f / t ∈ L := hT (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  show f ∈ Submodule.span L {t}
  rw [Submodule.mem_span_singleton]
  refine ⟨⟨f / t, hmem⟩, ?_⟩
  rw [Subalgebra.smul_def]
  show f / t * t = f
  exact div_mul_cancel₀ f ht0

theorem exists_dominated_of_spanIn_eq_singleton (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : _root_.Desingularization.LogRegularModels.Dominates L (M.stalkSubalgebra x)) (t : K) (ht : t ∈ L) (ht0 : t ≠ 0)
    (hsp : _root_.Desingularization.LogRegularModels.spanIn L (M.idealOfIdealSheaf I (M.stalkSubalgebra x)) = _root_.Desingularization.LogRegularModels.spanIn L {t}) :
    ∃ y' : S', f.base y' = x ∧ _root_.Desingularization.LogRegularModels.Dominates L ((Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).stalkSubalgebra y') := by
  classical
  obtain ⟨V0, hV0, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show x ∈ (⊤ : S.Opens) from trivial)
  let V : S.affineOpens := ⟨V0, hV0⟩
  have hxV' : x ∈ (V : S.Opens) := hxV
  let ρ : Γ(S, (V : S.Opens)) →+* L := (stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hxV').hom
  have himg : (fun a => (ρ a : K)) '' (I.ideal V : Set _) = localGenerators M I x V hxV' := by
    rw [localGenerators.eq_1]
    rfl
  have h1 : _root_.Desingularization.LogRegularModels.spanIn L ((fun a => (ρ a : K)) '' (I.ideal V : Set _)) = _root_.Desingularization.LogRegularModels.spanIn L {((⟨t, ht⟩ : L) : K)} := by
    rw [himg, ← spanIn_spanIn_of_le hd.1, ← idealOfIdealSheaf_stalkSubalgebra_eq_spanIn M hDU hPL I x V hxV']
    exact hsp
  exact exists_dominated_of_ideal_map_eq_span_singleton M f U0 hU0 I hf x L hd V hxV' ⟨t, ht⟩ ht0
    (ideal_map_eq_span_singleton_of_spanIn_eq L ρ (I.ideal V) ⟨t, ht⟩ h1)
end
end ModelsOfBirational
end Desingularization.SemistableReduction.SchemeModels
