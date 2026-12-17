import Desingularization.WeakFactorization.ChamberCharts.GradedMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

structure OverPoint (F : GradedExtension k K L) (Wd : Wall F Y I) (C : Chamber F) (R1 R0 : Subalgebra k K) where
  chartAlgebra : Subalgebra k L
  chartAlgebra_mem_charts : chartAlgebra ∈ C.charts
  base_mem_spec : R1 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero chartAlgebra)
  localAlgebra : Subalgebra k L
  localAlgebra_mem_spec : localAlgebra ∈ _root_.Desingularization.LogRegularModels.spec chartAlgebra
  comap_localAlgebra : localAlgebra.comap F.embedding = R1
  exists_eq_unit_mul_of_hasWeight : ∀ {w : ℤ} {x : L}, x ∈ localAlgebra → Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w x →
    ∃ g, _root_.Desingularization.LogRegularModels.IsUnitIn R1 g ∧ ∃ a ∈ chartAlgebra, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement w a ∧ x = F.embedding g * a
  wallChartAlgebra : Subalgebra k L
  wallChartAlgebra_mem_charts : wallChartAlgebra ∈ Wd.charts
  wallBase_mem_spec : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero wallChartAlgebra)

private theorem exists_div_of_mem_localizationAt_aux {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M} {p : Ideal A} (hp : p.IsPrime) {x : M}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ a s : A, s ∉ p ∧ x = (a : M) / s := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hne : ∀ b : A, b ∉ p → (b : M) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨⟨y, hy⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, s, hs, rfl⟩ := hy
    obtain ⟨a', s', hs', rfl⟩ := hz
    refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    rw [div_add_div _ _ (hne s hs) (hne s' hs')]
    push_cast
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨a, s, hs, rfl⟩ := hy
    obtain ⟨a', s', hs', rfl⟩ := hz
    refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    rw [div_mul_div_comm]
    push_cast
    rfl

theorem le_of_mem_spec [Desingularization.PerfectBaseField k] {M : Type u} [Field M] [Algebra k M] {A R : Subalgebra k M} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem isLocalSubalgebra_of_mem_spec [Desingularization.PerfectBaseField k] {M : Type u} [Field M] [Algebra k M] {A R : Subalgebra k M} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨p, hp, rfl⟩ := h
  have hgenA : ∀ a : A, (a : M) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun a => Algebra.subset_adjoin (Or.inl a.2)
  have hgenInv : ∀ b : A, b ∉ p → (b : M)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hne : ∀ b : A, b ∉ p → (b : M) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := exists_div_of_mem_localizationAt_aux hp hx
  by_cases ha : a ∈ p
  · right
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    have hsa : s - a ∉ p := fun h => hs (by simpa using p.add_mem h ha)
    have heq : (1 : M) - (a : M) / s = ((s - a : A) : M) / s := by
      push_cast
      rw [sub_div, div_self (hne s hs)]
    refine ⟨sub_mem (one_mem _) hx, ?_, ?_⟩
    · rw [heq]; exact div_ne_zero (hne _ hsa) (hne s hs)
    · rw [heq, inv_div, div_eq_mul_inv]
      exact mul_mem (hgenA s) (hgenInv _ hsa)
  · left
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    refine ⟨hx, div_ne_zero (hne a ha) (hne s hs), ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact mul_mem (hgenA s) (hgenInv a ha)

variable {Wd : Wall F Y I} {C : Chamber F}

theorem mem_wall_of_mem_chamber (hadj : Wd.minus = C ∨ Wd.plus = C) {R : Subalgebra k L} (h : R ∈ C.base) : R ∈ Wd.base := by
  rcases hadj with rfl | rfl
  · rw [Wd.minus_base_eq] at h
    unfold GradedExtension.side at h
    exact h.1
  · rw [Wd.plus_base_eq] at h
    unfold GradedExtension.side at h
    exact h.1

theorem chamber_divisor_eq (hadj : Wd.minus = C ∨ Wd.plus = C) : C.boundary = Wd.boundary := by
  rcases hadj with rfl | rfl
  · exact Wd.minus_boundary_eq
  · exact Wd.plus_boundary_eq

theorem nonempty_wallChamberPoint [Desingularization.PerfectBaseField k] {R1 R0 : Subalgebra k K} (hR1 : R1 ∈ C.space) (hR0 : R0 ∈ Wd.space) :
    Nonempty (OverPoint F Wd C R1 R0) := by
  obtain ⟨-, hchC, -, hspaceC, -⟩ := C.cover
  obtain ⟨-, -, -, hspaceW, -⟩ := Wd.cover
  rw [hspaceC, Set.mem_iUnion₂] at hR1
  rw [hspaceW, Set.mem_iUnion₂] at hR0
  obtain ⟨A, hA, hR1A⟩ := hR1
  obtain ⟨B, hB, hR0B⟩ := hR0
  have hinv := WallCharts.invariant_of_graded_field F (hchC A hA).2.1
  have hloc := isLocalSubalgebra_of_mem_spec hR1A
  have hA0 : A.comap F.embedding ≤ R1 := le_of_mem_spec hR1A
  have hb := WallCharts.base_field_axioms k
  exact ⟨{
    chartAlgebra := A
    chartAlgebra_mem_charts := hA
    base_mem_spec := hR1A
    localAlgebra := WallCharts.centerLocalization F.embedding F.transcendental A hinv R1 hb hloc
    localAlgebra_mem_spec := WallCharts.centerLocalization_mem_spec F.embedding F.transcendental A hinv R1 hb hloc hA0
    comap_localAlgebra := WallCharts.comap_centerLocalization F.embedding F.transcendental A hinv R1 hb hloc hR1A hA0
    exists_eq_unit_mul_of_hasWeight := fun hx hxw =>
      WallCharts.exists_eq_mul_of_mem_centerLocalization F.embedding F.transcendental A hinv R1 hb hloc hA0 hx hxw
    wallChartAlgebra := B
    wallChartAlgebra_mem_charts := hB
    wallBase_mem_spec := hR0B }⟩

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0)

theorem isLocalSubalgebra [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra o.localAlgebra := by
  exact isLocalSubalgebra_of_mem_spec o.localAlgebra_mem_spec

theorem localAlgebra_mem_chamber : o.localAlgebra ∈ C.base := by
  obtain ⟨-, -, hbase, -⟩ := C.cover
  rw [hbase]
  exact Set.mem_biUnion o.chartAlgebra_mem_charts o.localAlgebra_mem_spec

theorem embedding_mem {r : K} (hr : r ∈ R1) : F.embedding r ∈ o.localAlgebra := by
  rw [← o.comap_localAlgebra] at hr
  exact hr

theorem mem_base_of_embedding_mem {r : K} (hr : F.embedding r ∈ o.localAlgebra) : r ∈ R1 := by
  rw [← o.comap_localAlgebra]
  exact hr

theorem isUnitIn_base_of_isUnitIn {r : K} (hr : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.embedding r)) : _root_.Desingularization.LogRegularModels.IsUnitIn R1 r := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hr ⊢
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨o.mem_base_of_embedding_mem h1, fun h => h2 (by rw [h, map_zero]), o.mem_base_of_embedding_mem ?_⟩
  rw [map_inv₀]
  exact h3

theorem mem_spec_wallChartAlgebra [Desingularization.PerfectBaseField k] {R' : Subalgebra k L} (h : R' ∈ Wd.base) (h0 : R0 ≤ F.degreeZero R') : R' ∈ _root_.Desingularization.LogRegularModels.spec o.wallChartAlgebra := by
  obtain ⟨-, -, -, -, -, hlast⟩ := Wd.cover
  exact hlast _ o.wallChartAlgebra_mem_charts R' h ((le_of_mem_spec o.wallBase_mem_spec).trans h0)

theorem mem_spec_of_mem_chamber {A2 : Subalgebra k L} (hA2 : A2 ∈ C.charts) {R' : Subalgebra k L} (h : R' ∈ C.base)
    (h1 : F.degreeZero A2 ≤ F.degreeZero R') : R' ∈ _root_.Desingularization.LogRegularModels.spec A2 := by
  obtain ⟨-, -, -, -, -, hlast⟩ := C.cover
  exact hlast A2 hA2 R' h h1

theorem contraction_localAlgebra : F.degreeZero o.localAlgebra = R1 := by
  exact o.comap_localAlgebra

end OverPoint

theorem term_mem_of_mem_span {R' : Subalgebra k L} {R0 : Subalgebra k K} (hR0 : ∀ r ∈ R0, F.embedding r ∈ R') {X : Set K} {l : ℤ}
    (hX : ∀ g ∈ X, F.embedding g * F.gradingElement ^ l ∈ R') {g : K} (hg : g ∈ _root_.Desingularization.LogRegularModels.spanIn R0 X) : F.embedding g * F.gradingElement ^ l ∈ R' := by
  have hg' : g ∈ Submodule.span R0 X := hg
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_mul]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
    exact mul_mem (hR0 a a.2) hx

theorem term_mem_of_mem_degreeIdeal [Desingularization.PerfectBaseField k] {R0 : Subalgebra k K} {R' : Subalgebra k L} (h : R' ∈ Wd.base)
    (h0 : R0 ≤ F.degreeZero R') {l : ℤ} {g : K} (hg : g ∈ weightIdeal F Wd.charts l R0) : F.embedding g * F.gradingElement ^ l ∈ R' := by
  have hR0 : ∀ r ∈ R0, F.embedding r ∈ R' := fun r hr => h0 hr
  obtain ⟨-, -, -, -, -, hlast⟩ := Wd.cover
  refine term_mem_of_mem_span (X := {g | ∃ A ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ∧
    F.embedding g * F.gradingElement ^ l ∈ Algebra.adjoin k (F.embedding '' (R0 : Set K) ∪ (A : Set L))}) hR0 ?_ hg
  rintro g' ⟨A, hA, hR0A, hmem⟩
  have hAR : A ≤ R' := le_of_mem_spec (hlast A hA R' h ((le_of_mem_spec hR0A).trans h0))
  refine Algebra.adjoin_le ?_ hmem
  rintro y (⟨r, hr, rfl⟩ | hy)
  · exact hR0 r hr
  · exact hAR hy

theorem gradedMonomial_mem_of_mem_cone [Desingularization.PerfectBaseField k] {R0 : Subalgebra k K} {Ch : ToricChart k K} (hCh : Ch.IsChartAt F Wd R0)
    {R' : Subalgebra k L} (h : R' ∈ Wd.base) (h0 : R0 ≤ F.degreeZero R') {m : Fin Ch.dim → ℤ} (hm : m ∈ Ch.exponentCone) :
    gradedMonomial F Ch m ∈ R' := by
  obtain ⟨-, hspan, -⟩ := hCh
  have hm' : Ch.monomial m ∈ weightIdeal F Wd.charts (Ch.weight m) R0 := by
    rw [hspan (Ch.weight m)]
    exact Submodule.subset_span ⟨m, ⟨hm, rfl⟩, rfl⟩
  exact term_mem_of_mem_degreeIdeal h h0 hm'

end Desingularization.WeakFactorization.ChamberCharts
