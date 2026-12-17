import Desingularization.WeakFactorization.QuotientsAsBlowups.BlowupChartPredicates
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

namespace MaximalIdealExtension

noncomputable def maximalIdealSpan (R : Subalgebra k K) : Submodule k K := (Submodule.span R (_root_.Desingularization.LogRegularModels.nonUnits R)).restrictScalars k

private lemma mem_nonUnits_iff' {R : Subalgebra k K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x := Iff.rfl

private lemma zero_mem_nonUnits' (R : Subalgebra k K) : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  refine mem_nonUnits_iff'.mpr ⟨R.zero_mem, ?_⟩
  intro h
  obtain ⟨_, h0, _⟩ := h
  exact h0 rfl

private lemma mul_mem_nonUnits' {R : Subalgebra k K} {x r : K} (hx : x ∈ R)
    (hr : r ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : x * r ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨hrR, hru⟩ := mem_nonUnits_iff'.mp hr
  refine mem_nonUnits_iff'.mpr ⟨R.mul_mem hx hrR, ?_⟩
  intro hxr
  obtain ⟨_, hxr0, hxrinv⟩ := hxr
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxr0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hxr0
  apply hru
  refine ⟨hrR, hr0, ?_⟩
  have hrinv : r⁻¹ = x * (x * r)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  rw [hrinv]
  exact R.mul_mem hx hxrinv

private lemma add_mem_nonUnits' {R : Subalgebra k K}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : K}
    (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨haR, hau⟩ := mem_nonUnits_iff'.mp ha
  obtain ⟨hbR, hbu⟩ := mem_nonUnits_iff'.mp hb
  refine mem_nonUnits_iff'.mpr ⟨R.add_mem haR hbR, ?_⟩
  intro hs
  obtain ⟨_, hs0, hsinv⟩ := hs
  have huR : a * (a + b)⁻¹ ∈ R := R.mul_mem haR hsinv
  rcases hR _ huR with hu | hu
  · exact hau (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left hu haR hsinv)
  · have h1 : (a + b) * (a + b)⁻¹ = 1 := mul_inv_cancel₀ hs0
    have hv : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by linear_combination -h1
    rw [hv] at hu
    exact hbu (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left hu hbR hsinv)

theorem mem_maximalIdealSpan_iff {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x : K} : x ∈ maximalIdealSpan R ↔ x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [maximalIdealSpan, Submodule.restrictScalars_mem]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact zero_mem_nonUnits' R
    | add y z _ _ hy hz => exact add_mem_nonUnits' hR hy hz
    | smul a y _ hy =>
      rw [Subalgebra.smul_def]
      exact mul_mem_nonUnits' a.2 hy
  · intro hx
    exact Submodule.subset_span hx

noncomputable def maximalIdealExtension (F : GradedExtension k K L) (R : Subalgebra k K) : Submodule k L :=
  (maximalIdealSpan R).map F.embedding.toLinearMap ⊔ ⨆ (l : Fin 1 → ℤ) (_ : l ≠ 0), F.grading.pc l

theorem map_mem_component_zero (F : GradedExtension k K L) (x : K) : F.embedding x ∈ F.grading.pc 0 := by
  have h := (F.mem_grading_iff 0 (F.embedding x)).mpr ⟨x, by simp⟩
  exact h

theorem one_not_mem_maximalIdealExtension (F : GradedExtension k K L) {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) : (1 : L) ∉ maximalIdealExtension F R := by
  intro h
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
  have hwn := (mem_maximalIdealSpan_iff hR).mp hw
  have hw0 : F.embedding w ∈ F.grading.pc 0 := map_mem_component_zero F w
  have hzeq : z = 1 - F.embedding w := by
    rw [← hyz, AlgHom.toLinearMap_apply]
    ring
  have hz0 : z ∈ F.grading.pc 0 := by
    rw [hzeq]
    exact Submodule.sub_mem _ F.grading.one hw0
  have hzz : z = 0 := Submodule.disjoint_def.mp (F.grading.indep 0) z hz0 hz
  have hw1 : w = 1 := by
    apply F.embedding.toRingHom.injective
    rw [hzz, add_zero, AlgHom.toLinearMap_apply] at hyz
    simpa using hyz
  subst hw1
  exact (mem_nonUnits_iff'.mp hwn).2 (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one R)

theorem mul_map_mem_maximalIdealExtension (F : GradedExtension k K L) {C : Subalgebra k L} {R : Subalgebra k K} (hC : F.grading.IsInvariant C)
    (h0 : ∀ c ∈ C, c ∈ F.homogeneousPart 0 → ∃ x ∈ R, F.embedding x = c) {c : L} (hc : c ∈ C) {r : K} (hr : r ∈ _root_.Desingularization.LogRegularModels.nonUnits R) :
    c * F.embedding r ∈ maximalIdealExtension F R := by
  have hcC : c ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule C := hC hc
  refine Submodule.iSup_induction (fun l => F.grading.pc l ⊓ Subalgebra.toSubmodule C)
    (motive := fun y => y * F.embedding r ∈ maximalIdealExtension F R) hcC ?_ ?_ ?_
  · intro l y hy
    obtain ⟨hyl, hyC⟩ := Submodule.mem_inf.mp hy
    by_cases hl : l = 0
    · subst hl
      obtain ⟨x, hxR, hxy⟩ := h0 y hyC hyl
      rw [← hxy, ← map_mul]
      apply Submodule.mem_sup_left
      refine Submodule.mem_map.mpr ⟨x * r, ?_, by simp⟩
      rw [maximalIdealSpan, Submodule.restrictScalars_mem]
      exact Submodule.subset_span (mul_mem_nonUnits' hxR hr)
    · apply Submodule.mem_sup_right
      have hm : y * F.embedding r ∈ F.grading.pc l := by
        have h' := F.grading.mul l 0 y (F.embedding r) hyl (map_mem_component_zero F r)
        simpa using h'
      exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hl hm)
  · show 0 * F.embedding r ∈ maximalIdealExtension F R
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x y hx hy
    show (x + y) * F.embedding r ∈ maximalIdealExtension F R
    rw [add_mul]
    exact Submodule.add_mem _ hx hy

theorem mul_mem_maximalIdealExtension_of_mem_span (F : GradedExtension k K L) {C : Subalgebra k L} {R : Subalgebra k K} (hC : F.grading.IsInvariant C)
    (h0 : ∀ c ∈ C, c ∈ F.homogeneousPart 0 → ∃ x ∈ R, F.embedding x = c) {b : C}
    (hb : b ∈ Ideal.span {b : C | ∃ r ∈ _root_.Desingularization.LogRegularModels.nonUnits R, (b : L) = F.embedding r}) : ∀ c ∈ C, c * (b : L) ∈ maximalIdealExtension F R := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    intro c hc
    obtain ⟨r, hr, hxr⟩ := hx
    rw [hxr]
    exact mul_map_mem_maximalIdealExtension F hC h0 hc hr
  | zero =>
    intro c _
    simp
  | add x y _ _ hx hy =>
    intro c hc
    rw [Subalgebra.coe_add, mul_add]
    exact Submodule.add_mem _ (hx c hc) (hy c hc)
  | smul a x _ hx =>
    intro c hc
    rw [smul_eq_mul, Subalgebra.coe_mul, ← mul_assoc]
    exact hx _ (C.mul_mem hc a.2)

end MaximalIdealExtension

theorem exists_dominating_localRing (F : GradedExtension k K L) : ExistsDominatingLocalRing F := by
  intro C R'' hC hR hemb h0
  let I : Ideal C := Ideal.span {b : C | ∃ r ∈ _root_.Desingularization.LogRegularModels.nonUnits R'', (b : L) = F.embedding r}
  have hIne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : C) ∈ I := by
      rw [htop]
      exact Submodule.mem_top
    have h2 := MaximalIdealExtension.mul_mem_maximalIdealExtension_of_mem_span F hC h0 h1 1 C.one_mem
    rw [OneMemClass.coe_one, mul_one] at h2
    exact MaximalIdealExtension.one_not_mem_maximalIdealExtension F hR h2
  obtain ⟨p, hpmax, hIp⟩ := Ideal.exists_le_maximal I hIne
  have hp : p.IsPrime := hpmax.isPrime
  have hCS : C ≤ _root_.Desingularization.LogRegularModels.localizationAt C p := by
    intro x hx
    rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1]
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hle : R'' ≤ F.degreeZero (_root_.Desingularization.LogRegularModels.localizationAt C p) := by
    intro x hx
    show F.embedding x ∈ _root_.Desingularization.LogRegularModels.localizationAt C p
    exact hCS (hemb x hx)
  refine ⟨_root_.Desingularization.LogRegularModels.localizationAt C p,
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp, hCS, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.Dominates
  refine ⟨hle, ?_⟩
  intro r hr
  obtain ⟨hrR, _⟩ := MaximalIdealExtension.mem_nonUnits_iff'.mp hr
  refine MaximalIdealExtension.mem_nonUnits_iff'.mpr ⟨hle hrR, ?_⟩
  intro hu
  obtain ⟨_, hr0, hrinv⟩ := hu
  let b : C := ⟨F.embedding r, hemb r hrR⟩
  have hbI : b ∈ I := Ideal.subset_span ⟨r, hr, rfl⟩
  have hnu := (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hp b).mp (hIp hbI)
  apply hnu
  refine ⟨hCS b.2, (map_ne_zero F.embedding).mpr hr0, ?_⟩
  show (F.embedding r)⁻¹ ∈ _
  rw [← map_inv₀]
  exact hrinv

end Desingularization.WeakFactorization.QuotientsAsBlowups
