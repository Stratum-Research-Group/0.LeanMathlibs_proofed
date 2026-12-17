import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.ProductIsVariety
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem spanIn_mono_ring {R₀ R₁ : Subalgebra k L} (h : R₀ ≤ R₁) {S : Set L} : _root_.Desingularization.LogRegularModels.spanIn R₀ S ⊆ _root_.Desingularization.LogRegularModels.spanIn R₁ S := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have hr : r • a = (⟨(r : L), h r.2⟩ : R₁) • a := rfl
    rw [hr]
    exact Submodule.smul_mem _ _ ha

theorem liesOver_of_dominates (i : K →ₐ[k] L) {R' R₀ : Subalgebra k L} {R : Subalgebra k K} (h : _root_.Desingularization.LogRegularModels.Dominates R' R₀)
    (ho : LiesOver i R₀ R) : LiesOver i R' R := by
  unfold BirationalCobordism.LiesOver at ho ⊢
  unfold _root_.Desingularization.LogRegularModels.Dominates at h ho ⊢
  exact ⟨ho.1.trans h.1, ho.2.trans h.2⟩

theorem inv_mem_of_one_mem_spanIn_singleton {R : Subalgebra k L} {t : L} (h : (1 : L) ∈ _root_.Desingularization.LogRegularModels.spanIn R {t}) : t⁻¹ ∈ R := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  have hr' : (r : L) * t = 1 := hr
  rw [← eq_inv_of_mul_eq_one_left hr']
  exact r.2

theorem mem_normalizedBlowup_spec {W : _root_.Desingularization.LogRegularModels.Model k L} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k L} {R' : Subalgebra k L} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ R₀ ∈ W, ∃ j ∈ J R₀, j ≠ 0 ∧ (∀ x ∈ J R₀, x / j ∈ R') ∧ _root_.Desingularization.LogRegularModels.Dominates R' R₀ := by
  obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hR'A, hdom⟩ := h
  have hle : A ≤ R' := AwaySubalgebras.le_of_mem_spec hR'A
  refine ⟨(Localizations.mem_spec_iff.mp hR'A).1, R₀, hR₀, j, hj, hj0, ?_, hdom⟩
  intro x hx
  apply hle
  rw [hA]
  have hmem : x / j ∈ Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) '' J R₀) :=
    Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  apply Algebra.subset_adjoin
  show IsIntegral _ (algebraMap _ L (⟨x / j, hmem⟩ : Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) '' J R₀)))
  exact isIntegral_algebraMap

theorem isLocalSubalgebra_of_mem_productWithLine (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) {R₀ : Subalgebra k L} (h : R₀ ∈ productWithProjectiveLine i z Y) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀ := by
  obtain ⟨R, -, hspec, -⟩ := h
  rcases hspec with hs | hs <;> exact (Localizations.mem_spec_iff.mp hs).1

theorem exists_liesOver_of_mem_productWithLine (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) {R₀ : Subalgebra k L} (h : R₀ ∈ productWithProjectiveLine i z Y) :
    ∃ R ∈ Y, LiesOver i R₀ R ∧ (z ∈ R₀ ∨ z⁻¹ ∈ R₀) := by
  obtain ⟨R, hR, hspec, hlo⟩ := h
  refine ⟨R, hR, hlo, ?_⟩
  rcases hspec with hs | hs
  · exact Or.inl (AwaySubalgebras.le_of_mem_spec hs (Algebra.subset_adjoin (Set.mem_union_right _ rfl)))
  · exact Or.inr (AwaySubalgebras.le_of_mem_spec hs (Algebra.subset_adjoin (Set.mem_union_right _ rfl)))

variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

private theorem dominates_comap_of_liesOver (i : K →ₐ[k] L) {O : Subalgebra k L} {R : Subalgebra k K}
    (h : BirationalCobordism.LiesOver i O R) : _root_.Desingularization.LogRegularModels.Dominates (Subalgebra.comap i O) R := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => h1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hxR, hxu⟩
  have hix : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (Subalgebra.map i R) := by
    refine ⟨Subalgebra.mem_map.mpr ⟨x, hxR, rfl⟩, ?_⟩
    rintro ⟨-, hne, hinv⟩
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp hinv
    apply hxu
    refine ⟨hxR, fun hx0 => hne (by rw [hx0, map_zero]), ?_⟩
    have hyx' : y = x⁻¹ := i.toRingHom.injective (by
      show i y = i x⁻¹
      rw [hyx, map_inv₀])
    rw [← hyx']
    exact hy
  obtain ⟨hO, hOu⟩ := h2 hix
  refine ⟨hO, ?_⟩
  rintro ⟨-, hne, hinv⟩
  refine hOu ⟨hO, (map_ne_zero i).mpr hne, ?_⟩
  rw [Subalgebra.mem_comap, map_inv₀] at hinv
  exact hinv

private theorem eq_of_liesOver_of_liesOver (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R₀ : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀)
    {R RY : Subalgebra k K} (hR : R ∈ Y) (hRY : RY ∈ Y)
    (h1 : BirationalCobordism.LiesOver i R₀ R) (h2 : BirationalCobordism.LiesOver i R₀ RY) : R = RY := by
  obtain ⟨O, hO, hdom⟩ := Localizations.exists_isValuationSubalgebra_dominates k hl
  refine hY.2 R hR RY hRY (Subalgebra.comap i O) (fun x => ?_)
    (dominates_comap_of_liesOver i (liesOver_of_dominates i hdom h1))
    (dominates_comap_of_liesOver i (liesOver_of_dominates i hdom h2))
  rcases hO (i x) with hx | hx
  · exact Or.inl hx
  · refine Or.inr ?_
    rw [Subalgebra.mem_comap, map_inv₀]
    exact hx

theorem gradedCenter_subset_spanIn (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R₀ : Subalgebra k L} {RY : Subalgebra k K} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀) (hRY : RY ∈ Y)
    (ho : LiesOver F.embedding R₀ RY) (hz : F.gradingElement ∈ R₀) :
    gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ ⊆ _root_.Desingularization.LogRegularModels.spanIn R₀ ({F.gradingElement} ∪ F.embedding '' I RY) := by
  intro f hf
  simp only [BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq] at hf
  rcases hf with ⟨-, hf⟩ | ⟨hz', -⟩
  swap
  · exact absurd hz hz'
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf ⊢
  refine (Submodule.span_le.mpr ?_) hf
  rintro x ⟨a, -, R, hR, hlo, g, hg, rfl⟩
  by_cases ha : a = 0
  · subst ha
    have hg' : g ∈ I R := by simpa [BirationalCobordism.cobordismIdeals] using hg
    obtain rfl := eq_of_liesOver_of_liesOver F.embedding hY hl hR hRY hlo ho
    apply Submodule.subset_span
    refine Or.inr ⟨g, hg', ?_⟩
    simp
  · have hg' : g ∈ R := by
      simpa [BirationalCobordism.cobordismIdeals, ha, Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal] using hg
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := Nat.exists_eq_succ_of_ne_zero ha
    have hig : F.embedding g ∈ R₀ := hlo.1 (Subalgebra.mem_map.mpr ⟨g, hg', rfl⟩)
    have heq : F.embedding g * F.gradingElement ^ ((1 : ℤ) * ((b + 1 : ℕ) : ℤ)) =
        (⟨F.embedding g * F.gradingElement ^ b, R₀.mul_mem hig (R₀.pow_mem hz b)⟩ : R₀) • F.gradingElement := by
      show _ = (F.embedding g * F.gradingElement ^ b) * F.gradingElement
      rw [one_mul, zpow_natCast, pow_succ, mul_assoc]
    rw [SetLike.mem_coe, heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))

theorem coordinate_mem_gradedCenter {R₀ : Subalgebra k L} {RY : Subalgebra k K} (hRY : RY ∈ Y) (ho : LiesOver F.embedding R₀ RY)
    (hz : F.gradingElement ∈ R₀) : F.gradingElement ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
  simp only [BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq]
  refine Or.inl ⟨hz, ?_⟩
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  apply Submodule.subset_span
  refine ⟨1, Set.mem_univ _, RY, hRY, ho, 1, ?_, ?_⟩
  · simp only [BirationalCobordism.cobordismIdeals, one_ne_zero, if_false,
      Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal]
    exact RY.one_mem
  · simp

theorem map_mem_gradedCenter {R₀ : Subalgebra k L} {RY : Subalgebra k K} (hRY : RY ∈ Y) (ho : LiesOver F.embedding R₀ RY)
    (hz : F.gradingElement ∈ R₀) {g : K} (hg : g ∈ I RY) : F.embedding g ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
  simp only [BirationalCobordism.gradedIdeal, Set.mem_ofPred_eq]
  refine Or.inl ⟨hz, ?_⟩
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  apply Submodule.subset_span
  refine ⟨0, Set.mem_univ _, RY, hRY, ho, g, ?_, ?_⟩
  · simpa [BirationalCobordism.cobordismIdeals] using hg
  · simp

private theorem not_isUnitIn_add {R : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x y : L}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hy : y ∈ _root_.Desingularization.LogRegularModels.nonUnits R) :
    x + y ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨hxR, hxu⟩ := hx
  obtain ⟨hyR, hyu⟩ := hy
  refine ⟨R.add_mem hxR hyR, ?_⟩
  rintro ⟨-, hne, hinv⟩
  have hxu' : x * (x + y)⁻¹ ∈ R := R.mul_mem hxR hinv
  have hone : 1 - x * (x + y)⁻¹ = y * (x + y)⁻¹ := by
    field_simp
    ring
  rcases hl _ hxu' with ⟨-, hne', hinv'⟩ | ⟨-, hne', hinv'⟩
  · apply hxu
    refine ⟨hxR, fun h0 => hne' (by rw [h0, zero_mul]), ?_⟩
    have : x⁻¹ = (x + y)⁻¹ * (x * (x + y)⁻¹)⁻¹ := by
      field_simp
    rw [this]
    exact R.mul_mem hinv hinv'
  · rw [hone] at hne' hinv'
    apply hyu
    refine ⟨hyR, fun h0 => hne' (by rw [h0, zero_mul]), ?_⟩
    have : y⁻¹ = (x + y)⁻¹ * (y * (x + y)⁻¹)⁻¹ := by
      field_simp
    rw [this]
    exact R.mul_mem hinv hinv'

private theorem exists_isUnitIn_div_of_mem_spanIn {R' R₀ : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hle : R₀ ≤ R')
    {j : L} (hj0 : j ≠ 0) {S : Set L} (hS : ∀ s ∈ S, s / j ∈ R')
    (hj : j ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ S) : ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R' (s / j) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ x ∈ Submodule.span R₀ S, x / j ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨hS y hy, hcon y hy⟩
    | zero =>
      rw [zero_div]
      exact ⟨R'.zero_mem, fun h => h.2.1 rfl⟩
    | add a b _ _ ha hb =>
      rw [add_div]
      exact not_isUnitIn_add hl ha hb
    | smul r a _ ha =>
      obtain ⟨haR, hau⟩ := ha
      have hr : (r • a) / j = (r : L) * (a / j) := by
        show (r : L) * a / j = _
        rw [mul_div_assoc]
      rw [hr]
      refine ⟨R'.mul_mem (hle r.2) haR, ?_⟩
      rintro ⟨-, hne, hinv⟩
      apply hau
      refine ⟨haR, fun h0 => hne (by rw [h0, mul_zero]), ?_⟩
      have : (a / j)⁻¹ = (r : L) * ((r : L) * (a / j))⁻¹ := by
        have hr0 : (r : L) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
        have ha0 : a / j ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
        field_simp
      rw [this]
      exact R'.mul_mem (hle r.2) hinv
  have h1 := key j hj
  rw [div_self hj0] at h1
  exact h1.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩

theorem mem_cobordismBlowup_cases (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R' : Subalgebra k L} (h : R' ∈ blowupOfProduct F.embedding F.gradingElement Y I) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ RY ∈ Y, LiesOver F.embedding R' RY ∧ (F.gradingElement⁻¹ ∈ R' ∨ (F.gradingElement ∈ R' ∧ ∀ g ∈ I RY, F.embedding g / F.gradingElement ∈ R') ∨
      ∃ t ∈ I RY, t ≠ 0 ∧ F.gradingElement / F.embedding t ∈ R' ∧ ∀ g ∈ I RY, F.embedding g / F.embedding t ∈ R') := by
  obtain ⟨hloc, R₀, hR₀, j, hj, hj0, hdiv, hdom⟩ := mem_normalizedBlowup_spec h
  have hl0 := isLocalSubalgebra_of_mem_productWithLine F.embedding F.gradingElement Y hR₀
  obtain ⟨RY, hRY, ho, hzz⟩ := exists_liesOver_of_mem_productWithLine F.embedding F.gradingElement Y hR₀
  refine ⟨hloc, RY, hRY, liesOver_of_dominates F.embedding hdom ho, ?_⟩
  rcases hzz with hz | hzi
  swap
  · exact Or.inl (hdom.1 hzi)
  have hzj : F.gradingElement / j ∈ R' := hdiv _ (coordinate_mem_gradedCenter F I hRY ho hz)
  have hgj : ∀ g ∈ I RY, F.embedding g / j ∈ R' := fun g hg => hdiv _ (map_mem_gradedCenter F I hRY ho hz hg)
  obtain ⟨s, hs, hsu⟩ := exists_isUnitIn_div_of_mem_spanIn hloc hdom.1 hj0
    (S := {F.gradingElement} ∪ F.embedding '' I RY)
    (by
      rintro s (rfl | ⟨g, hg, rfl⟩)
      · exact hzj
      · exact hgj g hg)
    (gradedCenter_subset_spanIn F I hY hl0 hRY ho hz hj)
  obtain ⟨-, hsj0, hinv⟩ := hsu
  rw [inv_div] at hinv
  rcases hs with rfl | ⟨t, ht, rfl⟩
  · refine Or.inr (Or.inl ⟨hdom.1 hz, fun g hg => ?_⟩)
    rw [← div_mul_div_cancel₀ hj0]
    exact R'.mul_mem (hgj g hg) hinv
  · refine Or.inr (Or.inr ⟨t, ht, ?_, ?_, fun g hg => ?_⟩)
    · rintro rfl
      simp at hsj0
    · rw [← div_mul_div_cancel₀ hj0]
      exact R'.mul_mem hzj hinv
    · rw [← div_mul_div_cancel₀ hj0]
      exact R'.mul_mem (hgj g hg) hinv

end
end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
