import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.ValuationSubalgebras
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_spanIn_singleton_iff {R : Subalgebra k L} {x y : L} (hy : y ≠ 0) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {y} ↔ x / y ∈ R := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hy, mul_one]
    exact a.2
  · intro hx
    refine Submodule.mem_span_singleton.mpr ⟨⟨x / y, hx⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact div_mul_cancel₀ x hy

theorem le_normalize (A : Subalgebra k L) : A ≤ _root_.Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

private theorem nonunit_mul {R : Subalgebra k L} {r a : L} (hr : r ∈ R) (haR : a ∈ R)
    (ha : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R a) : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (r * a) := by
  rintro ⟨-, h2, h3⟩
  apply ha
  have hr0 : r ≠ 0 := left_ne_zero_of_mul h2
  have ha0 : a ≠ 0 := right_ne_zero_of_mul h2
  refine ⟨haR, ha0, ?_⟩
  have : a⁻¹ = r * (r * a)⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem hr h3

private theorem nonunit_add {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    {a b : L} (haR : a ∈ R) (ha : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hbR : b ∈ R) (hb : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (a + b) := by
  rintro ⟨-, hu0, hui⟩
  have hau : (a + b)⁻¹ * a ∈ R := R.mul_mem hui haR
  rcases hR _ hau with h | h
  · exact nonunit_mul hui haR ha h
  · have e : 1 - (a + b)⁻¹ * a = (a + b)⁻¹ * b := by field_simp; ring
    rw [e] at h
    exact nonunit_mul hui hbR hb h

theorem exists_isUnitIn_ratio {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {G : Set L} {j : L} (hj : j ≠ 0)
    (hjG : j ∈ _root_.Desingularization.LogRegularModels.spanIn R G) (hG : ∀ x ∈ G, x / j ∈ R) : ∃ x ∈ G, _root_.Desingularization.LogRegularModels.IsUnitIn R (x / j) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ z ∈ Submodule.span R G, z / j ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (z / j) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem g hg => exact ⟨hG g hg, hcon g hg⟩
    | zero => exact ⟨by simp, fun h => h.2.1 (by simp)⟩
    | add a b _ _ ha hb =>
      rw [add_div]
      exact ⟨R.add_mem ha.1 hb.1, nonunit_add hR ha.1 ha.2 hb.1 hb.2⟩
    | smul r z _ hz' =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact ⟨R.mul_mem r.2 hz'.1, nonunit_mul r.2 hz'.1 hz'.2⟩
  have h1 := (key j hjG).2
  rw [div_self hj] at h1
  exact h1 ⟨R.one_mem, one_ne_zero, by simp⟩

theorem map_mem_nonUnits {R : Subalgebra k K} (ι : K →ₐ[k] L) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) :
    ι x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map ι) := by
  obtain ⟨hxR, hxu⟩ := hx
  refine ⟨Subalgebra.mem_map.mpr ⟨x, hxR, rfl⟩, ?_⟩
  rintro ⟨-, h0, hinv⟩
  apply hxu
  refine ⟨hxR, fun hx0 => h0 (by simp [hx0]), ?_⟩
  rw [← map_inv₀] at hinv
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp hinv
  have e : y = x⁻¹ := RingHom.injective (ι : K →+* L) (by simpa using hyx)
  rwa [← e]

theorem base_unique {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (ι : K →ₐ[k] L) {R' : Subalgebra k L}
    (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') {R₀ R₁ : Subalgebra k K} (h0 : R₀ ∈ Y) (h1 : R₁ ∈ Y) (o0 : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver ι R' R₀)
    (o1 : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver ι R' R₁) : R₀ = R₁ := by
  have hloc : IsLocalRing R' := by
    have hu : ∀ (y : L) (hy : y ∈ R'), _root_.Desingularization.LogRegularModels.IsUnitIn R' y → IsUnit (⟨y, hy⟩ : R') := by
      intro y hy h
      exact ⟨⟨⟨y, hy⟩, ⟨y⁻¹, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1), Subtype.ext (inv_mul_cancel₀ h.2.1)⟩, rfl⟩
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    rcases hR' a a.2 with h | h
    · exact Or.inl (hu a a.2 h)
    · right
      have e : ((1 - a : R') : L) = 1 - (a : L) := by simp
      exact hu _ (1 - a).2 (by rw [e]; exact h)
  obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (@LocalSubring.mk L _ R'.toSubring hloc)
  obtain ⟨hle, hlocal⟩ := LocalSubring.le_def.mp hV
  have hRV : ∀ y ∈ R', y ∈ V := fun y hy => hle hy
  have hunit : ∀ y ∈ R', y ≠ 0 → y⁻¹ ∈ V → y⁻¹ ∈ R' := by
    intro y hy hy0 hyi
    have hu : IsUnit (Subring.inclusion hle ⟨y, hy⟩) :=
      ⟨⟨⟨y, hle hy⟩, ⟨y⁻¹, hyi⟩, Subtype.ext (mul_inv_cancel₀ hy0), Subtype.ext (inv_mul_cancel₀ hy0)⟩, rfl⟩
    obtain ⟨w, hw⟩ := hlocal.map_nonunit _ hu
    have h1 : ((w : R'.toSubring) : L) * ((↑w⁻¹ : R'.toSubring) : L) = 1 := by
      rw [← Subring.coe_mul, w.mul_inv]; rfl
    rw [hw] at h1
    have e : ((↑w⁻¹ : R'.toSubring) : L) = y⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [← e]
    exact (↑w⁻¹ : R'.toSubring).2
  let O : Subalgebra k K :=
    { carrier := {x | ι x ∈ V}
      mul_mem' := fun {a b} ha hb => by
        show ι (a * b) ∈ V
        rw [map_mul]; exact mul_mem ha hb
      one_mem' := by
        show ι 1 ∈ V
        rw [map_one]; exact one_mem V
      add_mem' := fun {a b} ha hb => by
        show ι (a + b) ∈ V
        rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        show ι 0 ∈ V
        rw [map_zero]; exact zero_mem V
      algebraMap_mem' := fun r => by
        show ι (algebraMap k K r) ∈ V
        rw [AlgHom.commutes]; exact hRV _ (R'.algebraMap_mem r) }
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    show ι x ∈ V ∨ ι x⁻¹ ∈ V
    rw [map_inv₀]
    exact V.mem_or_inv_mem _
  have hdom : ∀ R₀ : Subalgebra k K, _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver ι R' R₀ →
      _root_.Desingularization.LogRegularModels.Dominates O R₀ := by
    intro R₀ o
    obtain ⟨oa, ob⟩ := o
    refine ⟨fun x hx => hRV _ (oa (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)), ?_⟩
    intro x hx
    obtain ⟨hxR', hnu⟩ := ob (map_mem_nonUnits ι hx)
    refine ⟨hRV _ hxR', ?_⟩
    rintro ⟨-, hx0, hxi⟩
    apply hnu
    have hy0 : ι x ≠ 0 := by simpa using hx0
    refine ⟨hxR', hy0, hunit _ hxR' hy0 ?_⟩
    have : ι x⁻¹ ∈ V := hxi
    rwa [map_inv₀] at this
  exact hY.2 R₀ h0 R₁ h1 O hval (hdom R₀ o0) (hdom R₁ o1)

theorem ideals_mono {J : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Y : _root_.Desingularization.LogRegularModels.Model k K} (h : ∀ a, ∀ R ∈ Y, J a R ⊆ J (a + 1) R)
    {a b : ℕ} (hab : a ≤ b) {R : Subalgebra k K} (hR : R ∈ Y) : J a R ⊆ J b R := by
  induction hab with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (h _ R hR)

end Desingularization.WeakFactorization.Cobordism.DegreeCharts
