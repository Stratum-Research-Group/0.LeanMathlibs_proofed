import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.ComponentSupports
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

theorem supportFunction_le_of_dominated {m : ℕ} {Γ₁ Γ₂ : Finset (Fin m → ℤ)} (h₁ : Γ₁.Nonempty) (h₂ : Γ₂.Nonempty) {T : Finset (Fin m)}
    {w : Fin m → ℚ} (hw : ∀ i, 0 ≤ w i) (hwT : ∀ i, i ∉ T → w i = 0)
    (h : ∀ a ∈ Γ₁, ∃ b ∈ Γ₂, ∀ i ∈ T, b i ≤ a i) : supportFunction Γ₂ w ≤ supportFunction Γ₁ w := by
  have hpair : ∀ a ∈ Γ₁, ∃ b ∈ Γ₂, pairing b w ≤ pairing a w := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := h a ha
    refine ⟨b, hb, ?_⟩
    unfold pairing
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ T
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hba i hi) (hw i)
    · simp [hwT i hi]
  unfold supportFunction
  rw [dif_pos h₁, dif_pos h₂]
  apply Finset.le_inf'
  intro a ha
  obtain ⟨b, hb, hle⟩ := hpair a ha
  exact le_trans (Finset.inf'_le _ hb) hle

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

open Classical in
noncomputable def newtonExponents (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (S : Finset (Fin m)) : Finset (Fin m → ℤ) :=
  if h : ∃ T : Set K, T ⊆ KK (stratumGenericPoint X D ξ S) ∩ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ S) ∧ T.Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ S) T = _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ S) (KK (stratumGenericPoint X D ξ S) ∩ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ S)) then
    (h.choose_spec.2.1.image (exponentVector D ξ S)).toFinset else ∅

variable {KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

private theorem spanIn_subset_of_le' {R η : Subalgebra k K} (h : R ≤ η) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn η S := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : (r • y : K) = (⟨(r : K), h r.2⟩ : η) • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

private theorem mul_mem_spanIn' {P : Subalgebra k K} {u y : K} {Y : Set K} (hu : u ∈ P)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn P Y) : u * y ∈ _root_.Desingularization.LogRegularModels.spanIn P Y := by
  have e : u * y = (⟨u, hu⟩ : P) • y := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hy

private theorem subset_spanIn' {P : Subalgebra k K} (Y : Set K) : Y ⊆ _root_.Desingularization.LogRegularModels.spanIn P Y :=
  Submodule.subset_span

private theorem spanIn_subset_spanIn' {P : Subalgebra k K} {Y Z : Set K} (h : Y ⊆ _root_.Desingularization.LogRegularModels.spanIn P Z) :
    _root_.Desingularization.LogRegularModels.spanIn P Y ⊆ _root_.Desingularization.LogRegularModels.spanIn P Z :=
  SetLike.coe_subset_coe.2 (Submodule.span_le.2 h)

private theorem spanIn_subset_radical' {η : Subalgebra k K} {b : K} (hb : b ∈ η) {S : Set K}
    (hS : S ⊆ _root_.Desingularization.LogRegularModels.radical η {b}) : _root_.Desingularization.LogRegularModels.spanIn η S ⊆ _root_.Desingularization.LogRegularModels.radical η {b} := by
  let I : Ideal η := Ideal.span {(⟨b, hb⟩ : η)}
  have key : ∀ x : K, x ∈ _root_.Desingularization.LogRegularModels.radical η {b} ↔ ∃ hx : x ∈ η, (⟨x, hx⟩ : η) ∈ I.radical := by
    intro x
    constructor
    · rintro ⟨hx, n, hn⟩
      refine ⟨hx, n, ?_⟩
      unfold _root_.Desingularization.LogRegularModels.spanIn at hn
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn
      obtain ⟨a, ha⟩ := hn
      rw [Ideal.mem_span_singleton']
      refine ⟨a, Subtype.ext ?_⟩
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← ha]
      rfl
    · rintro ⟨hx, n, hn⟩
      refine ⟨hx, n, ?_⟩
      rw [Ideal.mem_span_singleton'] at hn
      obtain ⟨a, ha⟩ := hn
      unfold _root_.Desingularization.LogRegularModels.spanIn
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      have := congrArg Subtype.val ha
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      rw [← this]
      rfl
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact (key 0).2 ⟨η.zero_mem, I.radical.zero_mem⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy1, hy2⟩ := (key y).1 hy
    obtain ⟨hz1, hz2⟩ := (key z).1 hz
    exact (key _).2 ⟨η.add_mem hy1 hz1, I.radical.add_mem hy2 hz2⟩
  | smul r y _ hy =>
    obtain ⟨hy1, hy2⟩ := (key y).1 hy
    exact (key _).2 ⟨η.mul_mem r.2 hy1, I.radical.mul_mem_left r hy2⟩

private theorem monomials_subset_of_le' (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R η : Subalgebra k K} (hR : R ∈ X)
    (hη : η ∈ X) (hle : R ≤ η) : _root_.Desingularization.LogRegularModels.monomials D R ⊆ _root_.Desingularization.LogRegularModels.monomials D η := by
  intro b hb
  obtain ⟨hbR, hb0, hDb⟩ := hb
  refine ⟨hle hbR, hb0, ?_⟩
  rw [(ChartProperties.idealSheafAxioms k).gen hX.1 hX.2 hR hη hle]
  apply spanIn_subset_radical' (hle hbR)
  intro d hd
  obtain ⟨hdR, n, hn⟩ := hDb hd
  exact ⟨hle hdR, n, spanIn_subset_of_le' hle _ hn⟩

private theorem ideal_subset_of_le' (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK)
    {R η : Subalgebra k K} (hR : R ∈ X) (hη : η ∈ X) (hle : R ≤ η) : KK R ⊆ KK η := by
  rw [(ChartProperties.idealSheafAxioms k).gen hX.1 hKK hR hη hle]
  exact subset_spanIn' _

private theorem monomial_eq_unit_mul' (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {P : Subalgebra k K} (hP : P ∈ X)
    (L' : LocalMonomialChart X D ξ P) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.monomials D P) :
    ∃ u : K, _root_.Desingularization.LogRegularModels.IsUnitIn P u ∧ x = u * L'.monomial (exponentVector D ξ (componentIndices ξ P) x) ∧
      ∀ i, 0 ≤ exponentVector D ξ (componentIndices ξ P) x i := by
  obtain ⟨hu, hnn⟩ := L'.monomial_form hX hP hx
  refine ⟨_, hu, ?_, hnn⟩
  rw [div_mul_cancel₀ _ (L'.monomial_ne_zero _)]

private theorem exists_finite_monomial_generators' (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {P : Subalgebra k K} (hP : P ∈ X) :
    ∃ T : Set K, T ⊆ KK P ∩ _root_.Desingularization.LogRegularModels.monomials D P ∧ T.Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn P T = _root_.Desingularization.LogRegularModels.spanIn P (KK P ∩ _root_.Desingularization.LogRegularModels.monomials D P) := by
  have hN : IsNoetherianRing P :=
    ((ChartProperties.subalgebraSpectrumProperties k).pt (isPoint_of_mem hX hP)).2.2.2.1
  obtain ⟨T, hT, hfin, heq⟩ := (ChartProperties.subalgebraSpectrumProperties k).fin_span
    (A := P) (S := KK P ∩ _root_.Desingularization.LogRegularModels.monomials D P) hN (fun x hx => hx.2.1)
  exact ⟨T, hT, hfin, heq⟩

theorem newtonExponents_spec (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) :
    ∃ T : Set K, T ⊆ KK (stratumGenericPoint X D ξ (componentIndices ξ R)) ∩ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ (componentIndices ξ R)) ∧ T.Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ (componentIndices ξ R)) T =
        _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ (componentIndices ξ R)) (KK (stratumGenericPoint X D ξ (componentIndices ξ R)) ∩ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ (componentIndices ξ R))) ∧
      (newtonExponents X D ξ KK (componentIndices ξ R) : Set (Fin m → ℤ)) = exponentVector D ξ (componentIndices ξ R) '' T := by
  classical
  obtain ⟨hη, -, -, -⟩ := stratumGenericPoint_spec hX hR (subset_refl (componentIndices ξ R))
  have h := exists_finite_monomial_generators' (KK := KK) hX hη
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2, ?_⟩
  unfold newtonExponents
  rw [dif_pos h]
  simp

theorem span_eq_span_monomials (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) (L : LocalMonomialChart X D ξ R) {T : Set K}
    (hT : T ⊆ _root_.Desingularization.LogRegularModels.monomials D R) : _root_.Desingularization.LogRegularModels.spanIn R T = _root_.Desingularization.LogRegularModels.spanIn R (L.monomial '' (exponentVector D ξ (componentIndices ξ R) '' T)) := by
  have hunit : ∀ a ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn R (a / L.monomial (exponentVector D ξ (componentIndices ξ R) a)) :=
    fun a ha => (L.monomial_form hX hR (hT ha)).1
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn'
    intro a ha
    obtain ⟨hu, -, -⟩ := hunit a ha
    have e : a = a / L.monomial (exponentVector D ξ (componentIndices ξ R) a) *
        L.monomial (exponentVector D ξ (componentIndices ξ R) a) :=
      (div_mul_cancel₀ a (L.monomial_ne_zero _)).symm
    rw [e]
    exact mul_mem_spanIn' hu (subset_spanIn' _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
  · apply spanIn_subset_spanIn'
    rintro _ ⟨c, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨-, -, hinv⟩ := hunit a ha
    have ha0 : a ≠ 0 := (hT ha).2.1
    have e : L.monomial (exponentVector D ξ (componentIndices ξ R) a) =
        (a / L.monomial (exponentVector D ξ (componentIndices ξ R) a))⁻¹ * a := by
      rw [inv_div, div_mul_cancel₀ _ ha0]
    rw [e]
    exact mul_mem_spanIn' hinv (subset_spanIn' _ ha)

theorem ideal_eq_span_monomial_part (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) {R : Subalgebra k K} (hR : R ∈ X) :
    KK R = _root_.Desingularization.LogRegularModels.spanIn R (KK R ∩ _root_.Desingularization.LogRegularModels.monomials D R) := by
  exact hM R hR

private theorem newtonExponents_nonneg' (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {γ : Fin m → ℤ}
    (hγ : γ ∈ newtonExponents X D ξ KK (componentIndices ξ R)) : SupportedIn (componentIndices ξ R) γ ∧ ∀ i, 0 ≤ γ i := by
  obtain ⟨hη, -, hcomp, -⟩ := stratumGenericPoint_spec hX hR (subset_refl (componentIndices ξ R))
  obtain ⟨T, hT, -, -, hΓ⟩ := newtonExponents_spec (KK := KK) hX hR
  have hγ' : γ ∈ exponentVector D ξ (componentIndices ξ R) '' T := by rw [← hΓ]; exact hγ
  obtain ⟨a, ha, rfl⟩ := hγ'
  refine ⟨exponentVector_supportedIn, ?_⟩
  obtain ⟨L'⟩ := nonempty_localMonomialChart hX hη
  have h := (L'.monomial_form hX hη (hT ha).2).2
  rw [hcomp] at h
  exact h

private theorem newtonExponents_span' (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R)
    {R : Subalgebra k K} (hR : R ∈ X) (L' : LocalMonomialChart X D ξ (stratumGenericPoint X D ξ (componentIndices ξ R))) :
    KK (stratumGenericPoint X D ξ (componentIndices ξ R)) = _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ (componentIndices ξ R)) (L'.monomial '' (newtonExponents X D ξ KK (componentIndices ξ R) : Set (Fin m → ℤ))) := by
  obtain ⟨hη, -, hcomp, -⟩ := stratumGenericPoint_spec hX hR (subset_refl (componentIndices ξ R))
  obtain ⟨T, hT, -, hspan, hΓ⟩ := newtonExponents_spec (KK := KK) hX hR
  have h := span_eq_span_monomials hX hη L' (fun x hx => (hT hx).2)
  rw [hcomp] at h
  rw [hΓ]
  exact (hM _ hη).trans (hspan.symm.trans h)

theorem ideal_eq_span_newtonMonomials (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) {R : Subalgebra k K}
    (hR : R ∈ X) (L : LocalMonomialChart X D ξ R) :
    KK R = _root_.Desingularization.LogRegularModels.spanIn R (L.monomial '' (newtonExponents X D ξ KK (componentIndices ξ R) : Set (Fin m → ℤ))) := by
  classical
  obtain ⟨hη, -, hcomp, hRη⟩ := stratumGenericPoint_spec hX hR (subset_refl (componentIndices ξ R))
  obtain ⟨L'⟩ := nonempty_localMonomialChart hX hη
  have hKη := newtonExponents_span' hX hM hR L'
  have hnn : ∀ γ ∈ (newtonExponents X D ξ KK (componentIndices ξ R) : Set (Fin m → ℤ)), ∀ i, 0 ≤ γ i := fun γ hγ => (newtonExponents_nonneg' (KK := KK) hX hR hγ).2
  have hgen : KK (stratumGenericPoint X D ξ (componentIndices ξ R)) = _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ (componentIndices ξ R)) (KK R) :=
    (ChartProperties.idealSheafAxioms k).gen hX.1 hKK hR hη hRη
  have hKR : KK R = _root_.Desingularization.LogRegularModels.spanIn R (L.monomial '' (exponentVector D ξ (componentIndices ξ R) '' (KK R ∩ _root_.Desingularization.LogRegularModels.monomials D R))) :=
    (hM R hR).trans (span_eq_span_monomials hX hR L (fun x hx => hx.2))
  have hE : ∀ e ∈ (exponentVector D ξ (componentIndices ξ R) '' (KK R ∩ _root_.Desingularization.LogRegularModels.monomials D R)), (∀ i, 0 ≤ e i) ∧ SupportedIn (componentIndices ξ R) e := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(L.monomial_form hX hR hb.2).2, exponentVector_supportedIn⟩
  apply Set.Subset.antisymm
  · rw [hKR]
    apply spanIn_subset_spanIn'
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨b, hb, rfl⟩ := he
    have hbη : b ∈ KK (stratumGenericPoint X D ξ (componentIndices ξ R)) := ideal_subset_of_le' hX hKK hR hη hRη hb.1
    have hbm : b ∈ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ (componentIndices ξ R)) := monomials_subset_of_le' hX hR hη hRη hb.2
    obtain ⟨u, hu, hbu, hnnb⟩ := monomial_eq_unit_mul' hX hη L' hbm
    rw [hcomp] at hbu hnnb
    have hmem : L'.monomial (exponentVector D ξ (componentIndices ξ R) b) ∈ _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ (componentIndices ξ R)) (L'.monomial '' (newtonExponents X D ξ KK (componentIndices ξ R) : Set (Fin m → ℤ))) := by
      have e : L'.monomial (exponentVector D ξ (componentIndices ξ R) b) = u⁻¹ * b := by
        rw [eq_inv_mul_iff_mul_eq₀ hu.2.1]; exact hbu.symm
      rw [e]
      rw [hKη] at hbη
      exact mul_mem_spanIn' hu.2.2 hbη
    obtain ⟨γ, hγ, hle⟩ := L'.exists_le_of_monomial_mem_span hX hη _ hnn hnnb hmem
    rw [hcomp] at hle
    have e2 : L.monomial (exponentVector D ξ (componentIndices ξ R) b) = L.monomial (exponentVector D ξ (componentIndices ξ R) b - γ) * L.monomial γ := by
      rw [← L.monomial_add, sub_add_cancel]
    rw [e2]
    exact mul_mem_spanIn' (L.monomial_mem hX hR (fun i hi => sub_nonneg.2 (hle i hi)))
      (subset_spanIn' _ ⟨γ, hγ, rfl⟩)
  · rw [hKR]
    apply spanIn_subset_spanIn'
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨T, hT, -, -, hΓ⟩ := newtonExponents_spec (KK := KK) hX hR
    have hγ' : γ ∈ exponentVector D ξ (componentIndices ξ R) '' T := by rw [← hΓ]; exact hγ
    obtain ⟨a, ha, rfl⟩ := hγ'
    obtain ⟨u, hu, hau, hnna⟩ := monomial_eq_unit_mul' hX hη L' (hT ha).2
    rw [hcomp] at hau hnna
    have hmemK : L'.monomial (exponentVector D ξ (componentIndices ξ R) a) ∈ KK (stratumGenericPoint X D ξ (componentIndices ξ R)) := by
      have e : L'.monomial (exponentVector D ξ (componentIndices ξ R) a) = u⁻¹ * a := by
        rw [eq_inv_mul_iff_mul_eq₀ hu.2.1]; exact hau.symm
      have ha1 := (hT ha).1
      rw [hKη] at ha1 ⊢
      rw [e]
      exact mul_mem_spanIn' hu.2.2 ha1
    have hsub : KK (stratumGenericPoint X D ξ (componentIndices ξ R)) ⊆ _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ (componentIndices ξ R)) (L'.monomial '' (exponentVector D ξ (componentIndices ξ R) '' (KK R ∩ _root_.Desingularization.LogRegularModels.monomials D R))) := by
      rw [hgen]
      apply spanIn_subset_spanIn'
      intro x hx
      rw [hKR] at hx
      refine spanIn_subset_spanIn' ?_ (spanIn_subset_of_le' hRη _ hx)
      rintro _ ⟨e, he, rfl⟩
      have hm : L.monomial e ∈ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ (componentIndices ξ R)) :=
        monomials_subset_of_le' hX hR hη hRη (L.monomial_mem_monomials hX hR (fun i _ => (hE e he).1 i))
      obtain ⟨v, hv, hve, -⟩ := monomial_eq_unit_mul' hX hη L' hm
      rw [hcomp, L.exponentVector_monomial (hE e he).2] at hve
      rw [hve]
      exact mul_mem_spanIn' hv.1 (subset_spanIn' _ ⟨e, he, rfl⟩)
    obtain ⟨e, he, hle⟩ := L'.exists_le_of_monomial_mem_span hX hη _ (fun e he => (hE e he).1) hnna (hsub hmemK)
    rw [hcomp] at hle
    have e2 : L.monomial (exponentVector D ξ (componentIndices ξ R) a) = L.monomial (exponentVector D ξ (componentIndices ξ R) a - e) * L.monomial e := by
      rw [← L.monomial_add, sub_add_cancel]
    rw [e2]
    exact mul_mem_spanIn' (L.monomial_mem hX hR (fun i hi => sub_nonneg.2 (hle i hi)))
      (subset_spanIn' _ ⟨e, he, rfl⟩)

theorem newtonExponents_nonneg (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {γ : Fin m → ℤ}
    (hγ : γ ∈ newtonExponents X D ξ KK (componentIndices ξ R)) : SupportedIn (componentIndices ξ R) γ ∧ ∀ i, 0 ≤ γ i := by
  exact newtonExponents_nonneg' hX hR hγ

theorem newtonExponents_nonempty (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) {R : Subalgebra k K}
    (hR : R ∈ X) : (newtonExponents X D ξ KK (componentIndices ξ R)).Nonempty := by
  obtain ⟨hη, -, -, -⟩ := stratumGenericPoint_spec hX hR (subset_refl (componentIndices ξ R))
  obtain ⟨T, -, -, hspan, hΓ⟩ := newtonExponents_spec (KK := KK) hX hR
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  rw [hempty, Finset.coe_empty] at hΓ
  have hT0 : T = ∅ := Set.image_eq_empty.1 hΓ.symm
  obtain ⟨A, hA, hηA, hAX⟩ := (ChartProperties.normalVarietyProperties k).pt hX.1 hη
  obtain ⟨G, -, -, ⟨f, hfG, hf0⟩, hG⟩ := hKK A hA hAX
  have hf : f ∈ KK (stratumGenericPoint X D ξ (componentIndices ξ R)) := by
    rw [hG _ hηA]
    exact subset_spanIn' _ hfG
  rw [hM _ hη, ← hspan, hT0] at hf
  unfold _root_.Desingularization.LogRegularModels.spanIn at hf
  simp at hf
  exact hf0 hf

theorem supportFunction_newtonExponents_restrict (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) (hKK : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK) (hM : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R)
    {S : Finset (Fin m)} (hS : S ∈ componentSupports X ξ) {T : Finset (Fin m)} (hTS : T ⊆ S) {w : Fin m → ℚ}
    (hw : ∀ i, 0 ≤ w i) (hwT : ∀ i, i ∉ T → w i = 0) :
    supportFunction (newtonExponents X D ξ KK S) w = supportFunction (newtonExponents X D ξ KK T) w := by
  classical
  obtain ⟨R₀, hR₀, rfl⟩ := mem_componentSupports.1 hS
  obtain ⟨hηS, -, hcS, -⟩ := stratumGenericPoint_spec hX hR₀ (subset_refl (componentIndices ξ R₀))
  obtain ⟨hηT, -, hcT, -⟩ := stratumGenericPoint_spec hX hR₀ hTS
  have hTS' : T ⊆ componentIndices ξ (stratumGenericPoint X D ξ (componentIndices ξ R₀)) := by rw [hcS]; exact hTS
  have hle : (stratumGenericPoint X D ξ (componentIndices ξ R₀)) ≤ (stratumGenericPoint X D ξ T) := (stratumGenericPoint_spec hX hηS hTS').2.2.2
  obtain ⟨LS⟩ := nonempty_localMonomialChart hX hηS
  obtain ⟨LT⟩ := nonempty_localMonomialChart hX hηT
  have hspecT := newtonExponents_spec (KK := KK) hX hηT
  rw [hcT] at hspecT
  obtain ⟨TT, hTT, -, -, hΓT⟩ := hspecT
  have hnnT : ∀ b ∈ (newtonExponents X D ξ KK T : Set (Fin m → ℤ)), ∀ i, 0 ≤ b i := by
    intro b hb
    have h := newtonExponents_nonneg' (KK := KK) hX hηT (γ := b) (by rw [hcT]; exact hb)
    exact h.2
  have hneT : (newtonExponents X D ξ KK T).Nonempty := by
    have h := newtonExponents_nonempty hX hKK hM hηT
    rw [hcT] at h
    exact h
  have hspT : KK (stratumGenericPoint X D ξ T) = _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ T) (LT.monomial '' (newtonExponents X D ξ KK T : Set (Fin m → ℤ))) := by
    have h := newtonExponents_span' hX hM hηT
    rw [hcT] at h
    exact h LT
  have hmT : ∀ a ∈ (newtonExponents X D ξ KK (componentIndices ξ R₀) : Set (Fin m → ℤ)),
      LS.monomial a ∈ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ T) := by
    intro a ha
    exact monomials_subset_of_le' hX hηS hηT hle
      (LS.monomial_mem_monomials hX hηS (fun i _ => (newtonExponents_nonneg' hX hR₀ ha).2 i))
  have ha : ∀ a ∈ newtonExponents X D ξ KK (componentIndices ξ R₀),
      ∃ b ∈ newtonExponents X D ξ KK T, ∀ i ∈ T, b i ≤ a i := by
    intro a ha
    obtain ⟨TS, hTSs, -, -, hΓS⟩ := newtonExponents_spec (KK := KK) hX hR₀
    have ha' : a ∈ exponentVector D ξ (componentIndices ξ R₀) '' TS := by rw [← hΓS]; exact ha
    obtain ⟨x, hx, rfl⟩ := ha'
    have hxK : x ∈ KK (stratumGenericPoint X D ξ T) := ideal_subset_of_le' hX hKK hηS hηT hle (hTSs hx).1
    have hxm : x ∈ _root_.Desingularization.LogRegularModels.monomials D (stratumGenericPoint X D ξ T) := monomials_subset_of_le' hX hηS hηT hle (hTSs hx).2
    obtain ⟨u, hu, hxu, hnnx⟩ := monomial_eq_unit_mul' hX hηT LT hxm
    rw [hcT] at hxu hnnx
    have hmem : LT.monomial (exponentVector D ξ T x) ∈
        _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ T) (LT.monomial '' (newtonExponents X D ξ KK T : Set (Fin m → ℤ))) := by
      have e : LT.monomial (exponentVector D ξ T x) = u⁻¹ * x := by
        rw [eq_inv_mul_iff_mul_eq₀ hu.2.1]; exact hxu.symm
      rw [e]
      rw [hspT] at hxK
      exact mul_mem_spanIn' hu.2.2 hxK
    obtain ⟨b, hb, hble⟩ := LT.exists_le_of_monomial_mem_span hX hηT _ hnnT hnnx hmem
    rw [hcT] at hble
    refine ⟨b, hb, fun i hi => ?_⟩
    have h := hble i hi
    rw [exponentVector_of_mem hi, ← exponentVector_of_mem (hTS hi)] at h
    exact h
  have hb : ∀ b ∈ newtonExponents X D ξ KK T,
      ∃ a ∈ newtonExponents X D ξ KK (componentIndices ξ R₀), ∀ i ∈ T, a i ≤ b i := by
    intro b hb
    have hb' : b ∈ exponentVector D ξ T '' TT := by rw [← hΓT]; exact hb
    obtain ⟨y, hy, rfl⟩ := hb'
    obtain ⟨u, hu, hyu, hnny⟩ := monomial_eq_unit_mul' hX hηT LT (hTT hy).2
    rw [hcT] at hyu hnny
    have hyK : LT.monomial (exponentVector D ξ T y) ∈ KK (stratumGenericPoint X D ξ T) := by
      have e : LT.monomial (exponentVector D ξ T y) = u⁻¹ * y := by
        rw [eq_inv_mul_iff_mul_eq₀ hu.2.1]; exact hyu.symm
      have hy1 := (hTT hy).1
      rw [hspT] at hy1 ⊢
      rw [e]
      exact mul_mem_spanIn' hu.2.2 hy1
    have hsub : KK (stratumGenericPoint X D ξ T) ⊆ _root_.Desingularization.LogRegularModels.spanIn (stratumGenericPoint X D ξ T) (LT.monomial ''
        ((fun a => exponentVector D ξ T (LS.monomial a)) '' (newtonExponents X D ξ KK (componentIndices ξ R₀) : Set (Fin m → ℤ)))) := by
      rw [(ChartProperties.idealSheafAxioms k).gen hX.1 hKK hηS hηT hle]
      apply spanIn_subset_spanIn'
      intro x hx
      rw [newtonExponents_span' hX hM hR₀ LS] at hx
      refine spanIn_subset_spanIn' ?_ (spanIn_subset_of_le' hle _ hx)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨v, hv, hva, -⟩ := monomial_eq_unit_mul' hX hηT LT (hmT a ha)
      rw [hcT] at hva
      rw [hva]
      exact mul_mem_spanIn' hv.1 (subset_spanIn' _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
    have hnnG : ∀ g ∈ (fun a => exponentVector D ξ T (LS.monomial a)) ''
        (newtonExponents X D ξ KK (componentIndices ξ R₀) : Set (Fin m → ℤ)), ∀ i, 0 ≤ g i := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨-, -, -, hnn⟩ := monomial_eq_unit_mul' hX hηT LT (hmT a ha)
      rw [hcT] at hnn
      exact hnn
    obtain ⟨g, hg, hgle⟩ := LT.exists_le_of_monomial_mem_span hX hηT _ hnnG hnny (hsub hyK)
    rw [hcT] at hgle
    obtain ⟨a, ha, rfl⟩ := hg
    refine ⟨a, ha, fun i hi => ?_⟩
    have h := hgle i hi
    simp only [exponentVector_of_mem hi] at h
    rw [LS.order_monomial (hTS' hi)] at h
    rw [exponentVector_of_mem hi]
    exact h
  have hneS := newtonExponents_nonempty hX hKK hM hR₀
  exact le_antisymm (supportFunction_le_of_dominated hneT hneS hw hwT hb)
    (supportFunction_le_of_dominated hneS hneT hw hwT ha)

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
