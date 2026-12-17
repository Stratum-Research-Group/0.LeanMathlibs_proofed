import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

noncomputable def germGenerators (I : S.IdealSheafData) (x : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem germGenerators_subset (I : S.IdealSheafData) (x : S) : Desingularization.SemistableReduction.SchemeModels.Domination.germGenerators M I x ⊆ M.stalkSubalgebra x := by
  intro f hf
  simp only [germGenerators, Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, h, a, -, rfl⟩ := hf
  exact Algebra.subset_adjoin (Set.mem_range_self _)

theorem stalkSubalgebra_injective (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) {x y : S} (h : M.stalkSubalgebra x = M.stalkSubalgebra y) : x = y := by
  have hd : _root_.Desingularization.LogRegularModels.Dominates (M.stalkSubalgebra x) (M.stalkSubalgebra x) :=
    ⟨le_rfl, subset_rfl⟩
  have hd' : _root_.Desingularization.LogRegularModels.Dominates (M.stalkSubalgebra x) (M.stalkSubalgebra y) := by
    rw [← h]; exact hd
  exact hDU K S M _ x y (hPL K S M x) hd hd'

theorem idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_germGenerators (hinj : ∀ x y : S, M.stalkSubalgebra x = M.stalkSubalgebra y → x = y) (I : S.IdealSheafData) (x : S) :
    M.idealOfIdealSheaf I (M.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.SchemeModels.Domination.germGenerators M I x) := by
  ext f
  simp only [FunctionFieldModel.idealOfIdealSheaf, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := hinj y x hy
    exact hf
  · intro hf
    exact ⟨x, rfl, hf⟩

theorem one_mem_idealOfIdealSheaf_of_not_mem_support {I : S.IdealSheafData} {x : S} (hx : x ∉ I.support) :
    (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff] at hx
  push Not at hx
  obtain ⟨U, hU⟩ := hx
  rw [AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hU
  push Not at hU
  obtain ⟨a, ha, hxa⟩ := hU
  have hxU : x ∈ (U : S.Opens) := S.basicOpen_le a hxa
  have hunit : IsUnit ((S.presheaf.germ (U : S.Opens) x hxU).hom a) := (S.mem_basicOpen a x hxU).mp hxa
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have hvmem : M.φ ((stalkToFunctionField x).hom v) ∈ M.stalkSubalgebra x :=
    Algebra.subset_adjoin (Set.mem_range_self _)
  have hgen : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hxU).hom a)) ∈
      germGenerators M I x := by
    simp only [germGenerators, Set.mem_iUnion, Set.mem_image]
    exact ⟨U, hxU, a, ha, rfl⟩
  have hmem : (⟨_, hvmem⟩ : M.stalkSubalgebra x) •
      M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hxU).hom a)) ∈
      Submodule.span (M.stalkSubalgebra x) (germGenerators M I x) :=
    Submodule.smul_mem _ _ (Submodule.subset_span hgen)
  have hone : (⟨_, hvmem⟩ : M.stalkSubalgebra x) •
      M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hxU).hom a)) = 1 := by
    show M.φ ((stalkToFunctionField x).hom v) *
      M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hxU).hom a)) = 1
    rw [← map_mul, ← map_mul, mul_comm, hv, map_one, map_one]
  rw [hone] at hmem
  simp only [FunctionFieldModel.idealOfIdealSheaf, Set.mem_ofPred_eq]
  exact ⟨x, rfl, hmem⟩

theorem pullback_eq_spanIn_of_dominates (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) {O : Subalgebra k K} (hO : O ∈ _root_.Desingularization.LogRegularModels.spec O) {x : S}
    (hd : _root_.Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x)) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J O = _root_.Desingularization.LogRegularModels.spanIn O (J (M.stalkSubalgebra x)) := by
  simp only [_root_.Desingularization.LogRegularModels.pullback]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, ⟨y, rfl⟩, hy, hf⟩
    obtain rfl := hDU K S M O y x hO hy hd
    exact hf
  · intro hf
    exact ⟨_, Set.mem_range_self x, hd, hf⟩

private theorem span_subalgebra_mono {R₁ R₂ : Subalgebra k K} (hle : R₁ ≤ R₂) {s : Set K} {f : K}
    (hf : f ∈ Submodule.span R₁ s) : f ∈ Submodule.span R₂ s := by
  induction hf using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : (a • y : K) = ((⟨a, hle a.2⟩ : R₂) • y : K) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem isPrincipalAt_of_dominates (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) {S₁ S₂ : Scheme.{u}} [IsIntegral S₁]
    [IsIntegral S₂] (M₁ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S₁ k K) (M₂ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S₂ k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {x : S} {x₁ : S₁} {x₂ : S₂}
    (h1 : _root_.Desingularization.LogRegularModels.Dominates (M₁.stalkSubalgebra x₁) (M.stalkSubalgebra x)) (h2 : _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra x₂) (M₁.stalkSubalgebra x₁))
    (hp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J) (M₁.stalkSubalgebra x₁)) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J) (M₂.stalkSubalgebra x₂) := by
  have h1' := h1
  have h2' := h2
  obtain ⟨h1le, h1nu⟩ := h1'
  obtain ⟨h2le, h2nu⟩ := h2'
  have hd2 : _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra x₂) (M.stalkSubalgebra x) :=
    ⟨h1le.trans h2le, h1nu.trans h2nu⟩
  obtain ⟨g, hg⟩ := hp
  refine ⟨g, ?_⟩
  rw [pullback_eq_spanIn_of_dominates M hDU (hPL K S₁ M₁ x₁) h1] at hg
  rw [pullback_eq_spanIn_of_dominates M hDU (hPL K S₂ M₂ x₂) hd2]
  simp only [_root_.Desingularization.LogRegularModels.spanIn] at hg ⊢
  rw [SetLike.coe_set_eq] at hg ⊢
  apply le_antisymm
  · rw [Submodule.span_le]
    intro f hf
    have hf1 : f ∈ Submodule.span (M₁.stalkSubalgebra x₁) {g} := by
      rw [← hg]; exact Submodule.subset_span hf
    exact span_subalgebra_mono h2le hf1
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hg1 : g ∈ Submodule.span (M₁.stalkSubalgebra x₁) (J (M.stalkSubalgebra x)) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    exact span_subalgebra_mono h2le hg1

private theorem span_subset_ideal {R₂ T : Subalgebra k K} (hT : T ≤ R₂) (p : Ideal R₂) {s : Set K}
    (hs : ∀ f ∈ s, ∃ h : f ∈ R₂, (⟨f, h⟩ : R₂) ∈ p) {f : K} (hf : f ∈ Submodule.span T s) :
    ∃ h : f ∈ R₂, (⟨f, h⟩ : R₂) ∈ p := by
  induction hf using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => exact ⟨R₂.zero_mem, p.zero_mem⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨hz1, hz2⟩ := hz
    exact ⟨R₂.add_mem hy1 hz1, p.add_mem hy2 hz2⟩
  | smul a y _ hy =>
    obtain ⟨hy1, hy2⟩ := hy
    have hm : (a : K) * y ∈ R₂ := R₂.mul_mem (hT a.2) hy1
    refine ⟨hm, ?_⟩
    have e : (⟨(a : K) * y, hm⟩ : R₂) = ⟨a, hT a.2⟩ * ⟨y, hy1⟩ := rfl
    show (⟨(a : K) * y, hm⟩ : R₂) ∈ p
    rw [e]
    exact p.mul_mem_left _ hy2

theorem one_mem_idealOfIdealSheaf_of_one_mem_pullback (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) {S₂ : Scheme.{u}} [IsIntegral S₂]
    (M₂ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S₂ k K) (I : S.IdealSheafData) {x : S} {x₂ : S₂} (hd : _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra x₂) (M.stalkSubalgebra x))
    (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M₂.stalkSubalgebra x₂)) : (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x) := by
  have hinj : ∀ a b : S, M.stalkSubalgebra a = M.stalkSubalgebra b → a = b :=
    fun a b h => stalkSubalgebra_injective M hPL hDU h
  rw [idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_germGenerators M hinj]
  rw [pullback_eq_spanIn_of_dominates M hDU (hPL K S₂ M₂ x₂) hd,
    idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_germGenerators M hinj] at h1
  have hd' := hd
  obtain ⟨hdle, hdnu⟩ := hd'
  by_contra hne
  obtain ⟨p, hp, hpeq⟩ := hPL K S₂ M₂ x₂
  have hgen : ∀ f ∈ germGenerators M I x,
      ∃ h : f ∈ M₂.stalkSubalgebra x₂, (⟨f, h⟩ : M₂.stalkSubalgebra x₂) ∈ p := by
    intro f hf
    have hfR : f ∈ M.stalkSubalgebra x := germGenerators_subset M I x hf
    have hnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) f := by
      rintro ⟨-, hf0, hfinv⟩
      apply hne
      have hmem : (⟨f⁻¹, hfinv⟩ : M.stalkSubalgebra x) • f ∈
          Submodule.span (M.stalkSubalgebra x) (germGenerators M I x) :=
        Submodule.smul_mem _ _ (Submodule.subset_span hf)
      have hone : (⟨f⁻¹, hfinv⟩ : M.stalkSubalgebra x) • f = 1 := inv_mul_cancel₀ hf0
      rw [hone] at hmem
      exact hmem
    have hfnu : f ∈ _root_.Desingularization.LogRegularModels.nonUnits (M.stalkSubalgebra x) :=
      show f ∈ M.stalkSubalgebra x ∧ _ from ⟨hfR, hnu⟩
    obtain ⟨hf2, hnu2⟩ := hdnu hfnu
    refine ⟨hf2, ?_⟩
    by_contra hnp
    apply hnu2
    have hf0 : f ≠ 0 := by
      rintro rfl
      have h0 : (⟨0, hf2⟩ : M₂.stalkSubalgebra x₂) = 0 := rfl
      rw [h0] at hnp
      exact hnp p.zero_mem
    have hloc : f⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt (M₂.stalkSubalgebra x₂) p :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨⟨f, hf2⟩, hnp, rfl⟩)
    exact ⟨hf2, hf0, (SetLike.ext_iff.mp hpeq _).mpr hloc⟩
  obtain ⟨h1m, h1p⟩ := span_subset_ideal (le_refl _) p
    (fun f hf => span_subset_ideal hdle p hgen hf) h1
  have h1eq : (⟨1, h1m⟩ : M₂.stalkSubalgebra x₂) = 1 := rfl
  rw [h1eq] at h1p
  exact hp.ne_top ((Ideal.eq_top_iff_one p).2 h1p)

theorem one_mem_pullback_of_one_mem {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S₂ k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {x : S} {x₂ : S₂}
    (hd : _root_.Desingularization.LogRegularModels.Dominates (M₂.stalkSubalgebra x₂) (M.stalkSubalgebra x)) (h1 : (1 : K) ∈ J (M.stalkSubalgebra x)) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J (M₂.stalkSubalgebra x₂) := by
  exact Submodule.subset_span ⟨M.stalkSubalgebra x, Set.mem_range_self x, hd, h1⟩

end Domination
end Desingularization.SemistableReduction.SchemeModels
