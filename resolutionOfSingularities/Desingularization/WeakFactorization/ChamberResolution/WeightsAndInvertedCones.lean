import Desingularization.WeakFactorization.ChamberResolution.DegreeIdealProducts
import Desingularization.WeakFactorization.ToricMonomialConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem invertedCone_mono (Ch : ToricChart k K) {Inv Inv' : Finset (Fin Ch.dim)} (h : Inv ⊆ Inv') : Ch.invertedCone Inv ⊆ Ch.invertedCone Inv' := by
  intro m hm
  simp only [ToricChart.invertedCone, Set.mem_setOf_eq] at hm ⊢
  exact fun j hj hjI => hm j hj (fun h' => hjI (h h'))

theorem add_mem_invertedCone (Ch : ToricChart k K) {Inv : Finset (Fin Ch.dim)} {x y : Fin Ch.dim → ℤ} (hx : x ∈ Ch.invertedCone Inv)
    (hy : y ∈ Ch.invertedCone Inv) : x + y ∈ Ch.invertedCone Inv := by
  simp only [ToricChart.invertedCone, Set.mem_setOf_eq] at hx hy ⊢
  intro j hj hjI
  have h1 := hx j hj hjI
  have h2 := hy j hj hjI
  rw [Pi.add_apply]
  omega

theorem weight_add (Ch : ToricChart k K) (x y : Fin Ch.dim → ℤ) : Ch.weight (x + y) = Ch.weight x + Ch.weight y := by
  unfold ToricChart.weight
  exact map_add _ _ _

theorem weight_nsmul (Ch : ToricChart k K) (x : Fin Ch.dim → ℤ) (c : ℕ) : Ch.weight (c • x) = c * Ch.weight x := by
  unfold ToricChart.weight
  rw [map_nsmul, nsmul_eq_mul]

theorem weight_neg (Ch : ToricChart k K) (x : Fin Ch.dim → ℤ) : Ch.weight (-x) = - Ch.weight x := by
  unfold ToricChart.weight
  exact map_neg _ _

theorem weight_zsmul (Ch : ToricChart k K) (x : Fin Ch.dim → ℤ) (c : ℤ) : Ch.weight (c • x) = c * Ch.weight x := by
  unfold ToricChart.weight
  rw [map_zsmul, smul_eq_mul]

theorem weight_single (Ch : ToricChart k K) (j : Fin Ch.dim) : Ch.weight (Pi.single j 1) = Ch.coordWeight j := by
  unfold ToricChart.weight ToricChart.weightHom
  simp [Pi.single_apply]

private theorem wic_mono_add (Ch : ToricChart k K) (a b : Fin Ch.dim → ℤ) :
    Ch.monomial (a + b) = Ch.monomial a * Ch.monomial b := by
  unfold ToricChart.monomial
  rw [ofAdd_add, map_mul, Units.val_mul]

private theorem wic_mono_nsmul (Ch : ToricChart k K) (c : ℕ) (a : Fin Ch.dim → ℤ) :
    Ch.monomial (c • a) = Ch.monomial a ^ c := by
  unfold ToricChart.monomial
  rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem span_image_monomial_shift (Ch : ToricChart k K) {R1 : Subalgebra k K} {X Y : Set (Fin Ch.dim → ℤ)} {z : Fin Ch.dim → ℤ}
    (hXY : X ⊆ Y) (hz : _root_.Desingularization.LogRegularModels.IsUnitIn R1 (Ch.monomial z)) (h : ∀ y ∈ Y, ∃ c : ℕ, y + c • z ∈ X) :
    _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' X) = _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' Y) := by
  obtain ⟨-, hz0, hzi⟩ := hz
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm (Submodule.span_mono (Set.image_mono hXY))
  rw [Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc⟩ := h y hy
  have he : Ch.monomial y = (Ch.monomial z)⁻¹ ^ c * Ch.monomial (y + c • z) := by
    rw [wic_mono_add Ch, wic_mono_nsmul Ch, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
  rw [SetLike.mem_coe, he]
  have hmem := Submodule.smul_mem (Submodule.span (↥R1) (Ch.monomial '' X))
    (⟨(Ch.monomial z)⁻¹ ^ c, pow_mem hzi c⟩ : ↥R1) (Submodule.subset_span ⟨y + c • z, hc, rfl⟩)
  rwa [Subalgebra.smul_def, smul_eq_mul] at hmem

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

structure IsChamberChartPoint (F : GradedExtension k K L) (C : Chamber F) (Ch : ToricChart k K) (R1 : Subalgebra k K) (Inv : Finset (Fin Ch.dim)) :
    Prop where
  invertedIndices_spec : ∀ j ∈ Inv, (j : ℕ) < Ch.numPolynomialCoords
  mem_spec : R1 ∈ _root_.Desingularization.LogRegularModels.spec (Ch.adjoinMonomials {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0})
  degreeIdeals_eq : ∀ l : ℤ, weightIdeal F C.charts l R1 = _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l})
  divisorIdeal_eq : _root_.Desingularization.LogRegularModels.radical R1 (chamberBoundaryIdeal F C R1) = _root_.Desingularization.LogRegularModels.radical R1 (_root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' Ch.boundaryExponentsOff (Ch.invertedCone Inv) Inv))

variable {F : GradedExtension k K L} {C : Chamber F} {Ch : ToricChart k K} {R1 : Subalgebra k K} {Inv : Finset (Fin Ch.dim)}

private theorem wic_le_locAt {A : Subalgebra k K} (p : Ideal ↥A) :
    A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

private theorem wic_coe_ne_zero {A : Subalgebra k K} {p : Ideal ↥A} {s : ↥A} (hs : s ∉ p) : (s : K) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext (by simpa using h)
  rw [this]
  exact p.zero_mem

private theorem wic_one_notMem {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) : (1 : ↥A) ∉ p :=
  fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h)

private theorem wic_locAt_repr {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ a s : ↥A, s ∉ p ∧ x = (a : K) / s := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  have h1 := wic_one_notMem hp
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by rw [OneMemClass.coe_one, div_one]⟩
    · exact ⟨1, b, hb, by rw [OneMemClass.coe_one, one_div]⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by rw [OneMemClass.coe_one, div_one]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * t + b * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    rw [div_add_div _ _ (wic_coe_ne_zero hs) (wic_coe_ne_zero ht)]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    rw [div_mul_div_comm]
    push_cast
    ring

private theorem wic_num_mem {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) {a s c w : ↥A}
    (hs : s ∉ p) (hc : c ∈ p) (hw : w ∉ p) (h : (a : K) / s = (c : K) / w) : a ∈ p := by
  rw [div_eq_div_iff (wic_coe_ne_zero hs) (wic_coe_ne_zero hw)] at h
  have h2 : a * w = c * s := Subtype.ext (by push_cast; exact h)
  have h3 : a * w ∈ p := by
    rw [h2]
    exact p.mul_mem_right s hc
  exact (hp.mem_or_mem h3).resolve_right hw

private theorem wic_one_notMem_max {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) :
    ¬ ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ (1 : K) = (a : K) / s := by
  rintro ⟨a, s, ha, hs, h⟩
  apply wic_one_notMem hp
  refine wic_num_mem hp (wic_one_notMem hp) ha hs ?_
  rw [OneMemClass.coe_one, div_one]
  exact h

private theorem wic_max_add {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) {x y : K}
    (hx : ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ x = (a : K) / s) (hy : ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ y = (a : K) / s) :
    ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ x + y = (a : K) / s := by
  obtain ⟨a, s, ha, hs, rfl⟩ := hx
  obtain ⟨b, t, hb, ht, rfl⟩ := hy
  refine ⟨a * t + b * s, s * t, p.add_mem (p.mul_mem_right _ ha) (p.mul_mem_right _ hb),
    fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
  rw [div_add_div _ _ (wic_coe_ne_zero hs) (wic_coe_ne_zero ht)]
  push_cast
  ring

private theorem wic_max_mul {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) {r x : K}
    (hr : r ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) (hx : ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ x = (a : K) / s) :
    ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ r * x = (a : K) / s := by
  obtain ⟨a, s, ha, hs, rfl⟩ := hx
  obtain ⟨c, w, hw, rfl⟩ := wic_locAt_repr hp hr
  refine ⟨c * a, w * s, p.mul_mem_left c ha, fun h => (hp.mem_or_mem h).elim hw hs, ?_⟩
  rw [div_mul_div_comm]
  push_cast
  ring

private theorem wic_span_max {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) {Z : Set K}
    (hZ : ∀ z ∈ Z, ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ z = (a : K) / s) {x : K}
    (hx : x ∈ Submodule.span ↥(_root_.Desingularization.LogRegularModels.localizationAt A p) Z) :
    ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ x = (a : K) / s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hZ x hx
  | zero => exact ⟨0, 1, p.zero_mem, wic_one_notMem hp, by rw [ZeroMemClass.coe_zero, zero_div]⟩
  | add x y _ _ hx hy => exact wic_max_add hp hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact wic_max_mul hp r.2 hx

private theorem wic_inv_mem {A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) (hM : ¬ ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ x = (a : K) / s) :
    x ≠ 0 ∧ x⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  obtain ⟨a, s, hs, rfl⟩ := wic_locAt_repr hp hx
  have ha : a ∉ p := fun ha => hM ⟨a, s, ha, hs, rfl⟩
  refine ⟨div_ne_zero (wic_coe_ne_zero ha) (wic_coe_ne_zero hs), ?_⟩
  rw [inv_div, div_eq_mul_inv]
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ s.2))
    (Algebra.subset_adjoin (Set.mem_union_right _ ⟨a, ha, rfl⟩))

theorem IsChamberChartPoint.coneAlgebra_le (h : IsChamberChartPoint F C Ch R1 Inv) : Ch.adjoinMonomials {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0} ≤ R1 := by
  have hs := h.mem_spec
  unfold _root_.Desingularization.LogRegularModels.spec at hs
  obtain ⟨p, -, hR⟩ := hs
  rw [hR]
  exact wic_le_locAt p

theorem IsChamberChartPoint.chartAlgebra_le (h : IsChamberChartPoint F C Ch R1 Inv) : Ch.center ≤ R1 := by
  intro x hx
  apply h.coneAlgebra_le
  unfold ToricChart.adjoinMonomials
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem IsChamberChartPoint.monomial_mem (h : IsChamberChartPoint F C Ch R1 Inv) {x : Fin Ch.dim → ℤ} (hx : x ∈ Ch.invertedCone Inv) (hw : Ch.weight x = 0) :
    Ch.monomial x ∈ R1 := by
  apply h.coneAlgebra_le
  unfold ToricChart.adjoinMonomials
  exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨x, ⟨hx, hw⟩, rfl⟩)

noncomputable def enlargeIndices (Inv : Finset (Fin Ch.dim)) (z : Fin Ch.dim → ℤ) : Finset (Fin Ch.dim) := by
  classical exact Inv ∪ Finset.univ.filter (fun j : Fin Ch.dim => (j : ℕ) < Ch.numPolynomialCoords ∧ 0 < z j)

theorem mem_enlargeIndices {z : Fin Ch.dim → ℤ} {j : Fin Ch.dim} : j ∈ enlargeIndices Inv z ↔ j ∈ Inv ∨ ((j : ℕ) < Ch.numPolynomialCoords ∧ 0 < z j) := by
  unfold enlargeIndices
  simp

theorem subset_enlargeIndices (z : Fin Ch.dim → ℤ) : Inv ⊆ enlargeIndices Inv z := by
  intro j hj
  exact mem_enlargeIndices.mpr (Or.inl hj)

theorem add_nsmul_mem_invertedCone {z : Fin Ch.dim → ℤ} (hz : z ∈ Ch.invertedCone Inv) {x : Fin Ch.dim → ℤ} (hx : x ∈ Ch.invertedCone (enlargeIndices Inv z))
    (c : ℕ) (hc : ∀ j, (x j).natAbs ≤ c) : x + c • z ∈ Ch.invertedCone Inv := by
  simp only [ToricChart.invertedCone, Set.mem_setOf_eq] at hz hx ⊢
  intro j hj hjI
  have hzj := hz j hj hjI
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  by_cases hpos : 0 < z j
  · have h1 := neg_abs_le (x j)
    have h2 : ((x j).natAbs : ℤ) ≤ c := by exact_mod_cast hc j
    rw [Int.natCast_natAbs] at h2
    have h3 : (0 : ℤ) ≤ c := by positivity
    have h4 : 1 ≤ z j := by omega
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr h4)]
  · have hxj : 0 ≤ x j := hx j hj (by
      rw [mem_enlargeIndices]
      push_neg
      exact ⟨hjI, fun _ => not_lt.mp hpos⟩)
    have hz0 : z j = 0 := by omega
    rw [hz0, mul_zero, add_zero]
    exact hxj

theorem natAbs_le_sum_natAbs (x : Fin Ch.dim → ℤ) (j : Fin Ch.dim) : (x j).natAbs ≤ ∑ i, (x i).natAbs := by
  exact Finset.single_le_sum (f := fun i => (x i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

private theorem wic_locAt_mem_spec {A A' : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime) (h1 : A ≤ A')
    (h2 : A' ≤ _root_.Desingularization.LogRegularModels.localizationAt A p) : _root_.Desingularization.LogRegularModels.localizationAt A p ∈ _root_.Desingularization.LogRegularModels.spec A' := by
  let P : Ideal ↥A' :=
    { carrier := {x | ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ (x : K) = (a : K) / s}
      add_mem' := fun {x y} hx hy => by
        obtain ⟨a, s, ha, hs, he⟩ := wic_max_add hp hx hy
        exact ⟨a, s, ha, hs, by push_cast; exact he⟩
      zero_mem' := ⟨0, 1, p.zero_mem, wic_one_notMem hp, by simp⟩
      smul_mem' := fun c {x} hx => by
        obtain ⟨a, s, ha, hs, he⟩ := wic_max_mul hp (h2 c.2) hx
        exact ⟨a, s, ha, hs, by rw [smul_eq_mul]; push_cast; exact he⟩ }
  have hP : P.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one P).mpr ?_, fun {x y} hxy => ?_⟩
    · rintro ⟨a, s, ha, hs, he⟩
      exact wic_one_notMem_max hp ⟨a, s, ha, hs, by simpa using he⟩
    · obtain ⟨c, w, hc, hw, he⟩ := hxy
      obtain ⟨a, s, hs, hxe⟩ := wic_locAt_repr hp (h2 x.2)
      obtain ⟨b, t, ht, hye⟩ := wic_locAt_repr hp (h2 y.2)
      have hab : a * b ∈ p := by
        refine wic_num_mem hp (s := s * t) (fun h => (hp.mem_or_mem h).elim hs ht) hc hw ?_
        rw [← he]
        push_cast
        rw [hxe, hye, div_mul_div_comm]
      rcases hp.mem_or_mem hab with ha | hb
      · exact Or.inl ⟨a, s, ha, hs, hxe⟩
      · exact Or.inr ⟨b, t, hb, ht, hye⟩
  unfold _root_.Desingularization.LogRegularModels.spec
  rw [Set.mem_setOf_eq]
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · unfold _root_.Desingularization.LogRegularModels.localizationAt
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (h1 hx))) ?_)
    rintro _ ⟨b, hb, rfl⟩
    refine Algebra.subset_adjoin (Set.mem_union_right _ ⟨⟨b, h1 b.2⟩, ?_, rfl⟩)
    rintro ⟨c, w, hc, hw, he⟩
    apply hb
    refine wic_num_mem hp (wic_one_notMem hp) hc hw ?_
    rw [OneMemClass.coe_one, div_one]
    exact he
  · conv_lhs => unfold _root_.Desingularization.LogRegularModels.localizationAt
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => h2 hx) ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact (wic_inv_mem hp (h2 b.2) hb).2

theorem IsChamberChartPoint.enlarge [Desingularization.PerfectBaseField k] (h : IsChamberChartPoint F C Ch R1 Inv) {z : Fin Ch.dim → ℤ} (hz : z ∈ Ch.invertedCone Inv) (hw : Ch.weight z = 0)
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R1 (Ch.monomial z)) : IsChamberChartPoint F C Ch R1 (enlargeIndices Inv z) := by
  obtain ⟨hzR, hz0, hzi⟩ := hu
  have hsh : ∀ y : Fin Ch.dim → ℤ, y ∈ Ch.invertedCone (enlargeIndices Inv z) →
      y + ((∑ i, (y i).natAbs) + 1) • z ∈ Ch.invertedCone Inv :=
    fun y hy => add_nsmul_mem_invertedCone hz hy _ (fun j => (natAbs_le_sum_natAbs y j).trans (Nat.le_succ _))
  have hwsh : ∀ (y : Fin Ch.dim → ℤ) (c : ℕ), Ch.weight (y + c • z) = Ch.weight y := by
    intro y c
    rw [weight_add Ch, weight_nsmul Ch, hw, mul_zero, add_zero]
  have hS : ∀ l : ℤ, {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l} ⊆
      {m | m ∈ Ch.invertedCone (enlargeIndices Inv z) ∧ Ch.weight m = l} :=
    fun l m hm => ⟨invertedCone_mono Ch (subset_enlargeIndices z) hm.1, hm.2⟩
  have hA'R : Ch.adjoinMonomials {m | m ∈ Ch.invertedCone (enlargeIndices Inv z) ∧ Ch.weight m = 0} ≤ R1 := by
    unfold ToricChart.adjoinMonomials
    rw [Algebra.adjoin_le_iff]
    rintro _ (hx | ⟨m, hm, rfl⟩)
    · exact h.chartAlgebra_le hx
    · have hm' : Ch.monomial (m + ((∑ i, (m i).natAbs) + 1) • z) ∈ R1 :=
        h.monomial_mem (hsh m hm.1) (by rw [hwsh]; exact hm.2)
      rw [wic_mono_add Ch, wic_mono_nsmul Ch] at hm'
      have he : Ch.monomial m = Ch.monomial m * Ch.monomial z ^ ((∑ i, (m i).natAbs) + 1) *
          (Ch.monomial z)⁻¹ ^ ((∑ i, (m i).natAbs) + 1) := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
      rw [he]
      exact R1.mul_mem hm' (R1.pow_mem hzi _)
  have hAA' : Ch.adjoinMonomials {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0} ≤
      Ch.adjoinMonomials {m | m ∈ Ch.invertedCone (enlargeIndices Inv z) ∧ Ch.weight m = 0} := by
    unfold ToricChart.adjoinMonomials
    exact Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono (hS 0)))
  refine ⟨fun j hj => ?_, ?_, fun l => ?_, ?_⟩
  · rw [mem_enlargeIndices] at hj
    rcases hj with hj | hj
    · exact h.invertedIndices_spec j hj
    · exact hj.1
  · have hs := h.mem_spec
    unfold _root_.Desingularization.LogRegularModels.spec at hs
    obtain ⟨p, hp, hR⟩ := hs
    rw [hR] at hA'R ⊢
    exact wic_locAt_mem_spec hp hAA' hA'R
  · rw [h.degreeIdeals_eq l]
    refine span_image_monomial_shift Ch (hS l) ⟨hzR, hz0, hzi⟩ (fun y hy => ⟨_, hsh y hy.1, ?_⟩)
    rw [hwsh]
    exact hy.2
  · rw [h.divisorIdeal_eq]
    congr 1
    refine span_image_monomial_shift Ch ?_ ⟨hzR, hz0, hzi⟩ ?_
    · intro m hm
      simp only [ToricChart.boundaryExponentsOff, Set.mem_setOf_eq] at hm ⊢
      exact ⟨invertedCone_mono Ch (subset_enlargeIndices z) hm.1, hm.2.1,
        fun i hi hiI => hm.2.2 i hi (fun h' => hiI (subset_enlargeIndices z h'))⟩
    · intro y hy
      simp only [ToricChart.boundaryExponentsOff, Set.mem_setOf_eq] at hy ⊢
      refine ⟨(∑ i, (y i).natAbs) + 1, hsh y hy.1, by rw [hwsh]; exact hy.2.1, fun i hi hiI => ?_⟩
      have hinp : (i : ℕ) < Ch.numPolynomialCoords := lt_of_lt_of_le hi Ch.numBoundaryCoords_le
      have hzi0 : 0 ≤ z i := by
        simp only [ToricChart.invertedCone, Set.mem_setOf_eq] at hz
        exact hz i hinp hiI
      have hyb := natAbs_le_sum_natAbs y i
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      by_cases hiI' : i ∈ enlargeIndices Inv z
      · rw [mem_enlargeIndices] at hiI'
        have hzpos : 0 < z i := (hiI'.resolve_left hiI).2
        have h1 := neg_abs_le (y i)
        have h2 : ((y i).natAbs : ℤ) ≤ ((∑ j, (y j).natAbs : ℕ) : ℤ) := by exact_mod_cast hyb
        rw [Int.natCast_natAbs] at h2
        rw [Nat.cast_add, Nat.cast_one]
        have h3 : (0 : ℤ) ≤ ((∑ j, (y j).natAbs : ℕ) : ℤ) := by positivity
        have h4 : 1 ≤ z i := by omega
        nlinarith [mul_nonneg (add_nonneg h3 zero_le_one) (sub_nonneg.mpr h4)]
      · have h5 := hy.2.2 i hi hiI'
        have h6 : (0 : ℤ) ≤ ((∑ j, (y j).natAbs + 1 : ℕ) : ℤ) * z i := mul_nonneg (by positivity) hzi0
        linarith

private theorem wic_mul_mem_span {R : Subalgebra k K} {X Y : Set K} {x y : K}
    (hx : x ∈ Submodule.span ↥R X) (hy : y ∈ Submodule.span ↥R Y) :
    x * y ∈ Submodule.span ↥R (Set.image2 (· * ·) X Y) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span (Set.mem_image2_of_mem ha hb)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a c _ _ ha hc => rw [add_mul]; exact Submodule.add_mem _ ha hc
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private theorem wic_exists_unit {R A : Subalgebra k K} {p : Ideal ↥A} (hp : p.IsPrime)
    (hR : R = _root_.Desingularization.LogRegularModels.localizationAt A p) {Z : Set K} (hZ : Z ⊆ (R : Set K))
    (h1 : (1 : K) ∈ Submodule.span ↥R Z) : ∃ z ∈ Z, z ≠ 0 ∧ z⁻¹ ∈ R := by
  subst hR
  by_contra hcon
  push_neg at hcon
  have hZM : ∀ z ∈ Z, ∃ a s : ↥A, a ∈ p ∧ s ∉ p ∧ z = (a : K) / s := by
    intro z hz
    by_contra hM
    obtain ⟨h0, hi⟩ := wic_inv_mem hp (hZ hz) hM
    exact hcon z hz h0 hi
  exact wic_one_notMem_max hp (wic_span_max hp hZM h1)

theorem IsChamberChartPoint.exists_isUnitIn_pair [Desingularization.PerfectBaseField k] (h : IsChamberChartPoint F C Ch R1 Inv) (hR1 : R1 ∈ C.space) {N : ℤ}
    (hN : ∀ A ∈ C.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart N) :
    ∃ m m', m ∈ Ch.invertedCone Inv ∧ Ch.weight m = N ∧ m' ∈ Ch.invertedCone Inv ∧ Ch.weight m' = -N ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R1 (Ch.monomial (m + m')) := by
  obtain ⟨-, -, -, hW, -⟩ := C.cover
  rw [hW] at hR1
  simp only [Set.mem_iUnion] at hR1
  obtain ⟨A, hA, hRA⟩ := hR1
  obtain ⟨t, htA, ht0, htinv, htN⟩ := hN A hA
  obtain ⟨g, hg⟩ := (F.mem_grading_iff N t).mp htN
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply ht0
    rw [hg, map_zero, zero_mul]
  have hgW : g ∈ weightIdeal F C.charts N R1 := by
    unfold Desingularization.WeakFactorization.weightIdeal _root_.Desingularization.LogRegularModels.spanIn
    apply Submodule.subset_span
    refine ⟨A, hA, hRA, ?_⟩
    rw [← hg]
    exact Algebra.subset_adjoin (Set.mem_union_right _ htA)
  have hgW' : g⁻¹ ∈ weightIdeal F C.charts (-N) R1 := by
    unfold Desingularization.WeakFactorization.weightIdeal _root_.Desingularization.LogRegularModels.spanIn
    apply Submodule.subset_span
    refine ⟨A, hA, hRA, ?_⟩
    rw [map_inv₀, zpow_neg, ← mul_inv, ← hg]
    exact Algebra.subset_adjoin (Set.mem_union_right _ htinv)
  rw [h.degreeIdeals_eq N] at hgW
  rw [h.degreeIdeals_eq (-N)] at hgW'
  unfold _root_.Desingularization.LogRegularModels.spanIn at hgW hgW'
  have h1 := wic_mul_mem_span hgW hgW'
  rw [mul_inv_cancel₀ hg0] at h1
  have hZ : Set.image2 (· * ·) (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = N})
      (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = -N}) ⊆ (R1 : Set K) := by
    rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩
    show Ch.monomial m * Ch.monomial m' ∈ (R1 : Set K)
    rw [← wic_mono_add Ch]
    exact h.monomial_mem (add_mem_invertedCone Ch hm.1 hm'.1) (by rw [weight_add Ch, hm.2, hm'.2]; ring)
  have hs := h.mem_spec
  unfold _root_.Desingularization.LogRegularModels.spec at hs
  obtain ⟨p, hp, hR⟩ := hs
  obtain ⟨_, ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩, hne, hinv⟩ := wic_exists_unit hp hR hZ h1
  refine ⟨m, m', hm.1, hm.2, hm'.1, hm'.2, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  rw [wic_mono_add Ch]
  exact ⟨hZ ⟨_, ⟨m, hm, rfl⟩, _, ⟨m', hm', rfl⟩, rfl⟩, hne, hinv⟩

theorem IsChamberChartPoint.exists_enlargement_with_period [Desingularization.PerfectBaseField k] (h : IsChamberChartPoint F C Ch R1 Inv) (hR1 : R1 ∈ C.space) {N : ℤ}
    (hN : ∀ A ∈ C.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart N) :
    ∃ Inv', Inv ⊆ Inv' ∧ IsChamberChartPoint F C Ch R1 Inv' ∧ ∃ κ, κ ∈ Ch.invertedCone Inv' ∧ -κ ∈ Ch.invertedCone Inv' ∧ Ch.weight κ = N := by
  obtain ⟨m, m', hm, hmw, hm', hm'w, hu⟩ := h.exists_isUnitIn_pair hR1 hN
  have hz : m + m' ∈ Ch.invertedCone Inv := add_mem_invertedCone Ch hm hm'
  have hw : Ch.weight (m + m') = 0 := by
    rw [weight_add Ch, hmw, hm'w]
    ring
  refine ⟨enlargeIndices Inv (m + m'), subset_enlargeIndices _, h.enlarge hz hw hu, m,
    invertedCone_mono Ch (subset_enlargeIndices _) hm, ?_, hmw⟩
  simp only [ToricChart.invertedCone, Set.mem_setOf_eq] at hm hm' ⊢
  intro j hj hjI
  rw [mem_enlargeIndices] at hjI
  push_neg at hjI
  have h1 := hm j hj hjI.1
  have h2 := hm' j hj hjI.1
  have h3 := hjI.2 hj
  rw [Pi.add_apply] at h3
  rw [Pi.neg_apply]
  omega

end

end Desingularization.WeakFactorization.ChamberResolution
