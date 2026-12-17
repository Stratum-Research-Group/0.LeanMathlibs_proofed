import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Gluing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

private theorem chart_of_mem_normal {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : LogRegularModels.Model k K} {R : Subalgebra k K}
    (hW : LogRegularModels.IsNormalVariety W) (hR : R ∈ W) :
    ∃ A : Subalgebra k K, LogRegularModels.IsAffineChart A ∧ LogRegularModels.spec A ⊆ W ∧
      ∃ q : Ideal A, q.IsPrime ∧ R = LogRegularModels.localizationAt A q := by
  unfold LogRegularModels.IsNormalVariety at hW
  obtain ⟨⟨s, -, -, hsA, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  refine ⟨A, hsA A hAs, ?_, ?_⟩
  · rw [hWs]
    exact Set.subset_biUnion_of_mem hAs
  · unfold LogRegularModels.spec at hRA
    exact hRA

private theorem le_localizationAt' {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) (q : Ideal A) : A ≤ LogRegularModels.localizationAt A q := by
  unfold LogRegularModels.localizationAt
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem integral_mem_of_mem_normal {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : LogRegularModels.Model k K} {R : Subalgebra k K}
    (hW : LogRegularModels.IsNormalVariety W) (hR : R ∈ W) (x : K) (hx : IsIntegral R x) : x ∈ R := by
  obtain ⟨A, hA, -, q, hq, rfl⟩ := chart_of_mem_normal hW hR
  unfold LogRegularModels.IsAffineChart at hA
  exact SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hq hA.2.2 x hx

private theorem le_normalization' {k K : Type u} [Field k] [Field K] [Algebra k K]
    (B : Subalgebra k K) : B ≤ LogRegularModels.normalization B := by
  unfold LogRegularModels.normalization
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral B (algebraMap B K ⟨x, hx⟩)
  exact isIntegral_algebraMap

private theorem normalization_eq_of_integral_mem {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} (h : ∀ x : K, IsIntegral R x → x ∈ R) :
    LogRegularModels.normalization R = R := by
  apply le_antisymm _ (le_normalization' R)
  unfold LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact h x hx

private theorem adjoin_div_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {j : K} (hj : j⁻¹ ∈ R) :
    Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T) = R := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · show f / j ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem (hT hf) hj
  · intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)

private theorem localizationAt_mem_spec_self {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A L : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (hL : L = LogRegularModels.localizationAt A q) :
    L ∈ LogRegularModels.spec L := by
  have hmem : ∀ x : K, x ∈ L ↔ ∃ a b : A, b ∉ q ∧ x = a / b := by
    intro x
    rw [hL]
    exact SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq
  have h1q : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h)
  have hne : ∀ b : A, b ∉ q → (b : K) ≠ 0 := by
    intro b hb h
    apply hb
    have : b = 0 := Subtype.ext h
    rw [this]
    exact q.zero_mem
  have hmul : ∀ b b' : A, b ∉ q → b' ∉ q → b * b' ∉ q := by
    intro b b' hb hb' h
    rcases hq.mem_or_mem h with h | h
    · exact hb h
    · exact hb' h
  have key : ∀ a b a' b' : A, b ∉ q → b' ∉ q → (a : K) / b = a' / b' → a ∈ q → a' ∈ q := by
    intro a b a' b' hb hb' h ha
    have h2 : a * b' = a' * b := by
      apply Subtype.ext
      push_cast
      rw [div_eq_div_iff (hne b hb) (hne b' hb')] at h
      exact h
    have h3 : a' * b ∈ q := h2 ▸ q.mul_mem_right b' ha
    rcases hq.mem_or_mem h3 with h4 | h4
    · exact h4
    · exact absurd h4 hb
  let p : Ideal L :=
    { carrier := {x | ∃ a b : A, a ∈ q ∧ b ∉ q ∧ (x : K) = a / b}
      add_mem' := by
        rintro x y ⟨a, b, ha, hb, hx⟩ ⟨a', b', ha', hb', hy⟩
        refine ⟨a * b' + a' * b, b * b', q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ ha'),
          hmul b b' hb hb', ?_⟩
        push_cast
        rw [hx, hy, div_add_div _ _ (hne b hb) (hne b' hb')]
        ring
      zero_mem' := ⟨0, 1, q.zero_mem, h1q, by simp⟩
      smul_mem' := by
        rintro c x ⟨a, b, ha, hb, hx⟩
        obtain ⟨c1, c2, hc2, hc⟩ := (hmem c).1 c.2
        refine ⟨c1 * a, c2 * b, q.mul_mem_left _ ha, hmul c2 b hc2 hb, ?_⟩
        rw [smul_eq_mul]
        push_cast
        rw [hc, hx, div_mul_div_comm] }
  have hmemp : ∀ x : L, x ∈ p ↔ ∃ a b : A, a ∈ q ∧ b ∉ q ∧ (x : K) = a / b := fun x => Iff.rfl
  have hp : p.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hmemp]
      rintro ⟨a, b, ha, hb, h⟩
      exact h1q (key a b 1 1 hb h1q (by rw [← h]; simp) ha)
    · intro x y hxy
      obtain ⟨a, b, ha, hb, h⟩ := (hmemp _).1 hxy
      obtain ⟨a1, b1, hb1, hx⟩ := (hmem x).1 x.2
      obtain ⟨a2, b2, hb2, hy⟩ := (hmem y).1 y.2
      have h' : (a : K) / b = ↑(a1 * a2) / ↑(b1 * b2) := by
        rw [← h]
        push_cast
        rw [hx, hy, div_mul_div_comm]
      rcases hq.mem_or_mem (key a b (a1 * a2) (b1 * b2) hb (hmul b1 b2 hb1 hb2) h' ha) with h5 | h5
      · exact Or.inl ((hmemp x).2 ⟨a1, b1, h5, hb1, hx⟩)
      · exact Or.inr ((hmemp y).2 ⟨a2, b2, h5, hb2, hy⟩)
  unfold LogRegularModels.spec
  refine ⟨p, hp, ?_⟩
  apply le_antisymm (le_localizationAt' L p)
  unfold LogRegularModels.localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · obtain ⟨a, c, hc, hbe⟩ := (hmem b).1 b.2
    have ha : a ∉ q := fun ha => hb ((hmemp b).2 ⟨a, c, ha, hc, hbe⟩)
    show (b : K)⁻¹ ∈ L
    rw [hbe, inv_div]
    exact (hmem _).2 ⟨c, a, ha, rfl⟩

private theorem eq_of_dominates_localizationAt {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R R' : Subalgebra k K} {p : Ideal R} (hp : p.IsPrime)
    (hR' : R' = LogRegularModels.localizationAt R p)
    (hdom : LogRegularModels.nonUnits R ⊆ LogRegularModels.nonUnits R') : R' = R := by
  have hle : R ≤ R' := hR' ▸ le_localizationAt' R p
  apply le_antisymm _ hle
  rw [hR']
  unfold LogRegularModels.localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · show (b : K)⁻¹ ∈ R
    by_contra hinv
    have hbn : (b : K) ∈ LogRegularModels.nonUnits R := by
      unfold LogRegularModels.nonUnits LogRegularModels.IsUnitIn
      exact ⟨b.2, fun hu => hinv hu.2.2⟩
    have hbn' := hdom hbn
    unfold LogRegularModels.nonUnits LogRegularModels.IsUnitIn at hbn'
    apply hbn'.2
    refine ⟨hle b.2, ?_, ?_⟩
    · intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]
      exact p.zero_mem
    · rw [hR']
      unfold LogRegularModels.localizationAt
      exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem ideal_eq_of_one_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ J R) :
    J R = (R : Set K) := by
  obtain ⟨A, hA, hAW, q, hq, rfl⟩ := chart_of_mem_normal hW hR
  have hJ' := hJ
  unfold LogRegularModels.IsCoherentIdeal at hJ'
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ' A hA hAW
  have hJR := hJS _ (by unfold LogRegularModels.spec; exact ⟨q, hq, rfl⟩)
  rw [hJR] at h1 ⊢
  unfold LogRegularModels.spanIn at h1 ⊢
  apply Set.Subset.antisymm
  · intro x hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact le_localizationAt' A q (hSA hy)
    | zero => exact Subalgebra.zero_mem _
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | smul c y _ hy => exact Subalgebra.mul_mem _ c.2 hy
  · intro x hx
    have h2 := Submodule.smul_mem (Submodule.span (LogRegularModels.localizationAt A q) S)
      (⟨x, hx⟩ : LogRegularModels.localizationAt A q) (SetLike.mem_coe.mp h1)
    rw [SetLike.mem_coe]
    convert h2 using 1
    show x = x * 1
    rw [mul_one]

theorem normalized_blowup_eq_self_of_one_mem : NormalizedBlowupOfUnit.{u} := by
  intro k K _ _ _ _ W J hW hJ h1
  have hJR : ∀ R ∈ W, J R = (R : Set K) := fun R hR => ideal_eq_of_one_mem hW hJ hR (h1 R hR)
  ext R'
  unfold LogRegularModels.normalizedBlowup
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hR'A, hdom⟩
    have hjR : j ∈ R := by
      rw [hJR R hR] at hj
      exact hj
    unfold LogRegularModels.spec at hR'A
    obtain ⟨p, hp, hR'eq⟩ := hR'A
    unfold LogRegularModels.Dominates at hdom
    obtain ⟨hRR', hdom⟩ := hdom
    have hjA : j⁻¹ ∈ A := by
      rw [hA]
      apply le_normalization'
      apply Algebra.subset_adjoin
      right
      exact ⟨1, h1 R hR, one_div j⟩
    have hjR' : j⁻¹ ∈ R' := by
      rw [hR'eq]
      exact le_localizationAt' A p hjA
    have hjinv : j⁻¹ ∈ R := by
      by_contra hn
      have hjn : j ∈ LogRegularModels.nonUnits R := by
        unfold LogRegularModels.nonUnits LogRegularModels.IsUnitIn
        exact ⟨hjR, fun hu => hn hu.2.2⟩
      have h3 := hdom hjn
      unfold LogRegularModels.nonUnits LogRegularModels.IsUnitIn at h3
      exact h3.2 ⟨hRR' hjR, hj0, hjR'⟩
    have hAR : A = R := by
      rw [hA, adjoin_div_eq (hJR R hR).subset hjinv,
        normalization_eq_of_integral_mem (integral_mem_of_mem_normal hW hR)]
    subst hAR
    rw [eq_of_dominates_localizationAt hp hR'eq hdom]
    assumption
  · intro hR'
    refine ⟨R', hR', 1, h1 R' hR', one_ne_zero, _, rfl, ?_, ?_⟩
    · rw [adjoin_div_eq (j := 1) (hJR R' hR').subset (by rw [inv_one]; exact R'.one_mem),
        normalization_eq_of_integral_mem (integral_mem_of_mem_normal hW hR')]
      obtain ⟨A, -, -, q, hq, hR'eq⟩ := chart_of_mem_normal hW hR'
      exact localizationAt_mem_spec_self hq hR'eq
    · unfold LogRegularModels.Dominates
      exact ⟨le_rfl, fun _ h => h⟩

end Desingularization.WeakFactorization.Gluing
