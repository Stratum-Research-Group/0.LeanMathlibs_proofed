import Desingularization.WeakFactorization.ToricTowers.ChartColon.ChartColon
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan ChartColon

universe u

section
variable (k : Type u) [Field k] [PerfectField k]

def GradedPiecesCoherent : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L), S.Admissible →
  ∀ l : ℤ, ∀ x ∈ S.wallSpace.space, ∃ B, Desingularization.LogRegularModels.IsAffineChart B ∧ x ∈ _root_.Desingularization.LogRegularModels.spec B ∧ _root_.Desingularization.LogRegularModels.spec B ⊆ S.wallSpace.space ∧
    ∃ A : Set K, A.Finite ∧ ∀ x' ∈ _root_.Desingularization.LogRegularModels.spec B, weightIdeal S.fieldMap S.wallSpace.charts l x' = _root_.Desingularization.LogRegularModels.spanIn x' A

end

namespace SpanSpreading
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_of_isUnit_prod {R : Subalgebra k K} {ι : Type*} [DecidableEq ι] {s : Finset ι} {g : ι → K}
    (hg : ∀ i ∈ s, g i ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, g i)) {a : ι} (ha : a ∈ s) : _root_.Desingularization.LogRegularModels.IsUnitIn R (g a) := by
  classical
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨-, hne, hinv⟩ := h
  have hsplit : (∏ i ∈ s, g i) = g a * ∏ i ∈ s.erase a, g i := (Finset.mul_prod_erase s g ha).symm
  have hrest : (∏ i ∈ s.erase a, g i) ∈ R :=
    Subalgebra.prod_mem R (fun i hi => hg i (Finset.mem_of_mem_erase hi))
  have hP : (∏ i ∈ s.erase a, g i) ≠ 0 := fun h0 => hne (by rw [hsplit, h0, mul_zero])
  refine ⟨hg a ha, fun h0 => hne (by rw [hsplit, h0, zero_mul]), ?_⟩
  have hinv' : (g a)⁻¹ = (∏ i ∈ s.erase a, g i) * (∏ i ∈ s, g i)⁻¹ := by
    rw [hsplit, mul_inv, mul_left_comm, mul_inv_cancel₀ hP, mul_one]
  rw [hinv']
  exact R.mul_mem hrest hinv

theorem mem_span_of_unit_mul {R : Subalgebra k K} {T : Set K} {b y : K} (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) (h : b * y ∈ _root_.Desingularization.LogRegularModels.spanIn R T) :
    y ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hb
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  obtain ⟨-, hb0, hbinv⟩ := hb
  rw [SetLike.mem_coe] at h ⊢
  have hy : y = b⁻¹ * (b * y) := by rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rw [hy]
  exact Submodule.smul_mem _ (⟨b⁻¹, hbinv⟩ : R) h

private theorem exists_den_mul_mem_of_mem_localizationAt {B : Subalgebra k K} {p : Ideal B}
    (hp : p.IsPrime) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt B p) :
    ∃ s : B, s ∉ p ∧ (s : K) * x ∈ B := by
  have h1 : (1 : B) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hy⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have hb' : b = 0 := Subtype.ext h0
        rw [hb']
        exact p.zero_mem
      rw [mul_inv_cancel₀ hb0]
      exact B.one_mem
  | algebraMap c => exact ⟨1, h1, by simpa using B.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, fun hst => (hp.mem_or_mem hst).elim hs ht, ?_⟩
    have e : ((s * t : B) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
      push_cast
      ring
    rw [e]
    exact B.add_mem (B.mul_mem t.2 hsx) (B.mul_mem s.2 hty)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, fun hst => (hp.mem_or_mem hst).elim hs ht, ?_⟩
    have e : ((s * t : B) : K) * (x * y) = ((s : K) * x) * ((t : K) * y) := by
      push_cast
      ring
    rw [e]
    exact B.mul_mem hsx hty

private theorem exists_den_mul_mem_span_of_mem_span {B : Subalgebra k K} {p : Ideal B}
    (hp : p.IsPrime) {T : Set K} {x : K}
    (hx : x ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt B p) T) :
    ∃ s : B, s ∉ p ∧ (s : K) * x ∈ Submodule.span B T := by
  have h1 : (1 : B) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, h1, by simpa using Submodule.subset_span hy⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, fun hst => (hp.mem_or_mem hst).elim hs ht, ?_⟩
    have e : ((s * t : B) : K) * (x + y) = t • ((s : K) * x) + s • ((t : K) * y) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ hsx) (Submodule.smul_mem _ _ hty)
  | smul r x _ hx =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨u, hu, hur⟩ := exists_den_mul_mem_of_mem_localizationAt hp r.2
    refine ⟨u * s, fun hus => (hp.mem_or_mem hus).elim hu hs, ?_⟩
    have e : ((u * s : B) : K) * (r • x) = (⟨(u : K) * r, hur⟩ : B) • ((s : K) * x) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hsx

private theorem mem_span_of_le_of_mem_span {B R : Subalgebra k K} (hBR : B ≤ R) {T : Set K} {x : K}
    (hx : x ∈ Submodule.span B T) : x ∈ Submodule.span R T := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul b x _ hx =>
    have e : b • x = (⟨b, hBR b.2⟩ : R) • x := by
      simp only [Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hx

private theorem isUnitIn_left_of_mul {R : Subalgebra k K} {a c : K} (ha : a ∈ R) (hc : c ∈ R)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * c)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨-, h0, hinv⟩ := h
  refine ⟨ha, left_ne_zero_of_mul h0, ?_⟩
  have e : a⁻¹ = c * (a * c)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]
  rw [e]
  exact R.mul_mem hc hinv

private theorem span_le_of_forall_den {B : Subalgebra k K} {p q : Ideal B} (hp : p.IsPrime) {T T' : Set K}
    (h : _root_.Desingularization.LogRegularModels.spanIn
      (_root_.Desingularization.LogRegularModels.localizationAt B p) T =
      _root_.Desingularization.LogRegularModels.spanIn
      (_root_.Desingularization.LogRegularModels.localizationAt B p) T')
    (σ : K → B) (hσ : ∀ t ∈ T, σ t ∉ p ∧ (σ t : K) * t ∈ Submodule.span B T')
    (hu : ∀ t ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn
      (_root_.Desingularization.LogRegularModels.localizationAt B q) (σ t)) :
    Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt B q) T ≤
      Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt B q) T' := by
  have hBq : B ≤ _root_.Desingularization.LogRegularModels.localizationAt B q :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  rw [Submodule.span_le]
  intro t ht
  have h2 : (σ t : K) * t ∈ _root_.Desingularization.LogRegularModels.spanIn
      (_root_.Desingularization.LogRegularModels.localizationAt B q) T' := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    exact mem_span_of_le_of_mem_span hBq (hσ t ht).2
  exact mem_span_of_unit_mul (hu t ht) h2

theorem exists_unit_spreading_span_eq (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {B R0 : Subalgebra k K} (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec B) {T T' : Set K}
    (hT : T.Finite) (hT' : T'.Finite) (h : _root_.Desingularization.LogRegularModels.spanIn R0 T = _root_.Desingularization.LogRegularModels.spanIn R0 T') :
    ∃ f ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn R0 f ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B, _root_.Desingularization.LogRegularModels.IsUnitIn R f → _root_.Desingularization.LogRegularModels.spanIn R T = _root_.Desingularization.LogRegularModels.spanIn R T' := by
  classical
  obtain ⟨p, hp, rfl⟩ := hR0
  have hsub : ∀ {S S' : Set K},
      _root_.Desingularization.LogRegularModels.spanIn
        (_root_.Desingularization.LogRegularModels.localizationAt B p) S =
      _root_.Desingularization.LogRegularModels.spanIn
        (_root_.Desingularization.LogRegularModels.localizationAt B p) S' →
      ∀ t ∈ S, ∃ s : B, s ∉ p ∧ (s : K) * t ∈ Submodule.span B S' := by
    intro S S' hS t ht
    have h1 : t ∈ _root_.Desingularization.LogRegularModels.spanIn
        (_root_.Desingularization.LogRegularModels.localizationAt B p) S := by
      unfold _root_.Desingularization.LogRegularModels.spanIn
      exact Submodule.subset_span ht
    rw [hS] at h1
    unfold _root_.Desingularization.LogRegularModels.spanIn at h1
    exact exists_den_mul_mem_span_of_mem_span hp h1
  choose! σ hσ using hsub h
  choose! σ' hσ' using hsub h.symm
  set F : B := (∏ t ∈ hT.toFinset, σ t) * ∏ t ∈ hT'.toFinset, σ' t with hF
  have hFp : F ∉ p := by
    have hmul : ∀ a b : B, a ∉ p → b ∉ p → a * b ∉ p :=
      fun a b ha hb hab => (hp.mem_or_mem hab).elim ha hb
    have h1 : (1 : B) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
    exact hmul _ _
      (Finset.prod_induction _ (· ∉ p) hmul h1 (fun t ht => (hσ t (hT.mem_toFinset.mp ht)).1))
      (Finset.prod_induction _ (· ∉ p) hmul h1 (fun t ht => (hσ' t (hT'.mem_toFinset.mp ht)).1))
  have hF0 : (F : K) ≠ 0 := by
    intro h0
    apply hFp
    have hF' : F = 0 := Subtype.ext h0
    rw [hF']
    exact p.zero_mem
  have hBle : ∀ q : Ideal B, B ≤ _root_.Desingularization.LogRegularModels.localizationAt B q :=
    fun q x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨F, F.2, ?_, ?_⟩
  · unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    exact ⟨hBle p F.2, hF0, Algebra.subset_adjoin (Or.inr ⟨F, hFp, rfl⟩)⟩
  · intro R hR hFR
    obtain ⟨q, hq, rfl⟩ := hR
    have hfac : ∀ c : B, c ∣ F → _root_.Desingularization.LogRegularModels.IsUnitIn
        (_root_.Desingularization.LogRegularModels.localizationAt B q) (c : K) := by
      rintro c ⟨d, hd⟩
      have e : (F : K) = (c : K) * (d : K) := by rw [hd]; push_cast; ring
      rw [e] at hFR
      exact isUnitIn_left_of_mul (hBle q c.2) (hBle q d.2) hFR
    have hu : ∀ t ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn
        (_root_.Desingularization.LogRegularModels.localizationAt B q) (σ t) := fun t ht =>
      hfac _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem σ (hT.mem_toFinset.mpr ht)) _)
    have hu' : ∀ t ∈ T', _root_.Desingularization.LogRegularModels.IsUnitIn
        (_root_.Desingularization.LogRegularModels.localizationAt B q) (σ' t) := fun t ht =>
      hfac _ (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem σ' (hT'.mem_toFinset.mpr ht)) _)
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [le_antisymm (span_le_of_forall_den hp h σ hσ hu) (span_le_of_forall_den hp h.symm σ' hσ' hu')]

theorem mul_mem_span_mul_set {R : Subalgebra k K} {A B : Set K} {a b : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.spanIn R A) (hb : b ∈ _root_.Desingularization.LogRegularModels.spanIn R B) :
    a * b ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.image2 (· * ·) A B) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at ha hb ⊢
  rw [SetLike.mem_coe] at ha hb ⊢
  rw [Set.image2_mul, ← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul ha hb

theorem mul_mem_span_of_forall {R : Subalgebra k K} {T1 T2 : Set K} {f g : K} (hf : ∀ t ∈ T1, f * t ∈ _root_.Desingularization.LogRegularModels.spanIn R T2)
    (hg : g ∈ _root_.Desingularization.LogRegularModels.spanIn R T1) : f * g ∈ _root_.Desingularization.LogRegularModels.spanIn R T2 := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hf hg ⊢
  simp only [SetLike.mem_coe] at hf hg ⊢
  induction hg using Submodule.span_induction with
  | mem t ht => exact hf t ht
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    have e : f * (r • x) = r • (f * x) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hx

end SpanSpreading

end Desingularization.WeakFactorization.ToricTowers
