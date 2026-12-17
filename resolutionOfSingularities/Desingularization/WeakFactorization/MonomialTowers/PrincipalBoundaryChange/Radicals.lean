import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.WeakFactorization.LogChartChanges.RadicalsOfMonomials
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealMonomial
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
import Desingularization.SemistableReduction.LogChartAlgebra.FaceGeneralization
import Desingularization.SemistableReduction.LogChartAlgebra.NonUnitMonomialsInRadical
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_span_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : _root_.Desingularization.LogRegularModels.spanIn S (_root_.Desingularization.LogRegularModels.spanIn R T) = _root_.Desingularization.LogRegularModels.spanIn S T := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  apply Set.Subset.antisymm
  · have key : ((Submodule.span R T : Submodule R K) : Set K) ⊆ (Submodule.span S T : Submodule S K) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        have hrS : (r : K) ∈ S := h r.2
        have e : r • y = (⟨(r : K), hrS⟩ : S) • y := rfl
        rw [e]
        exact Submodule.smul_mem _ _ hy
    exact Submodule.span_le.mpr key
  · exact Submodule.span_mono Submodule.subset_span

theorem isUnit_of_one_mem_span {R : Subalgebra k K} {g : K} (hgR : g ∈ R) (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {g}) : _root_.Desingularization.LogRegularModels.IsUnitIn R g := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  have hrg : (r : K) * g = 1 := hr
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hrg
  refine ⟨hgR, hg0, ?_⟩
  have e : (r : K) = g⁻¹ := eq_inv_of_mul_eq_one_left hrg
  rw [← e]
  exact r.2

theorem one_mem_span_of_isUnit {R : Subalgebra k K} {f : K} {T : Set K} (hf : _root_.Desingularization.LogRegularModels.IsUnitIn R f) (hT : f ∈ _root_.Desingularization.LogRegularModels.spanIn R T) :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hf
  unfold _root_.Desingularization.LogRegularModels.spanIn at hT ⊢
  obtain ⟨-, hf0, hfinv⟩ := hf
  have hmem := Submodule.smul_mem (Submodule.span R T) (⟨f⁻¹, hfinv⟩ : R) hT
  have e : (⟨f⁻¹, hfinv⟩ : R) • f = (1 : K) := by
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ hf0
  rw [e] at hmem
  exact hmem

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem exists_mul_mem_of_mem_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A q) :
    ∃ u : A, u ∉ q ∧ ∃ a : A, x * (u : K) = (a : K) := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨1, (Ideal.ne_top_iff_one q).mp hq.ne_top, ⟨y, hy⟩, by simp⟩
    · have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]
        exact q.zero_mem
      exact ⟨b, hb, 1, by simp [hb0]⟩
  | algebraMap r =>
    exact ⟨1, (Ideal.ne_top_iff_one q).mp hq.ne_top, algebraMap k A r, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, a, ha⟩ := hy
    obtain ⟨v, hv, c, hc⟩ := hz
    refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, a * v + c * u, ?_⟩
    push_cast
    linear_combination (v : K) * ha + (u : K) * hc
  | mul y z _ _ hy hz =>
    obtain ⟨u, hu, a, ha⟩ := hy
    obtain ⟨v, hv, c, hc⟩ := hz
    refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, a * c, ?_⟩
    push_cast
    linear_combination (z * (v : K)) * ha + (a : K) * hc

private theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) :
    A ≤ _root_.Desingularization.LogRegularModels.localizationAt A q := fun x hx =>
  Algebra.subset_adjoin (Or.inl hx)

private theorem one_not_mem_spanIn_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {T : Set K}
    (hT : ∀ t ∈ T, ∃ a : A, a ∈ q ∧ (a : K) = t) :
    (1 : K) ∉ _root_.Desingularization.LogRegularModels.spanIn (_root_.Desingularization.LogRegularModels.localizationAt A q) T := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  set L := _root_.Desingularization.LogRegularModels.localizationAt A q
  have key : ∀ x ∈ (Submodule.span L T : Submodule L K), ∃ u : A, u ∉ q ∧ ∃ a : A, a ∈ q ∧ x * (u : K) = (a : K) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hT y hy
      exact ⟨1, (Ideal.ne_top_iff_one q).mp hq.ne_top, a, ha, by simp⟩
    | zero => exact ⟨1, (Ideal.ne_top_iff_one q).mp hq.ne_top, 0, q.zero_mem, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨u, hu, a, ha, hya⟩ := hy
      obtain ⟨v, hv, c, hc, hzc⟩ := hz
      refine ⟨u * v, fun h => (hq.mem_or_mem h).elim hu hv, a * v + c * u,
        q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hc), ?_⟩
      push_cast
      linear_combination (v : K) * hya + (u : K) * hzc
    | smul r y _ hy =>
      obtain ⟨u, hu, a, ha, hya⟩ := hy
      obtain ⟨v, hv, c, hc⟩ := exists_mul_mem_of_mem_localizationAt hq r.2
      refine ⟨v * u, fun h => (hq.mem_or_mem h).elim hv hu, c * a, q.mul_mem_left _ ha, ?_⟩
      show (r : K) * y * ((v * u : A) : K) = ((c * a : A) : K)
      push_cast
      linear_combination (y * (u : K)) * hc + (c : K) * hya
  intro h1
  obtain ⟨u, hu, a, ha, hua⟩ := key 1 h1
  apply hu
  have : u = a := Subtype.ext (by simpa using hua)
  rw [this]
  exact ha

private theorem one_mem_spanIn_localizationAt_of_not_mem {A : Subalgebra k K} {q : Ideal A} {T : Set K} {b : A}
    (hb : b ∉ q) (hbT : (b : K) ∈ T) :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (_root_.Desingularization.LogRegularModels.localizationAt A q) T := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  set L := _root_.Desingularization.LogRegularModels.localizationAt A q
  have hb0 : (b : K) ≠ 0 := by
    intro h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact q.zero_mem
  have hinv : (b : K)⁻¹ ∈ L := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hmem := Submodule.smul_mem (Submodule.span L T) (⟨(b : K)⁻¹, hinv⟩ : L) (Submodule.subset_span hbT)
  have e : (⟨(b : K)⁻¹, hinv⟩ : L) • (b : K) = (1 : K) := by
    show (b : K)⁻¹ * (b : K) = 1
    exact inv_mul_cancel₀ hb0
  rw [e] at hmem
  exact hmem

private theorem spanIn_mem_ideal {L : Subalgebra k K} {T : Set K} (P : Ideal L)
    (hT : ∀ t ∈ T, ∃ h : t ∈ L, (⟨t, h⟩ : L) ∈ P) :
    ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn L T, ∃ h : x ∈ L, (⟨x, h⟩ : L) ∈ P := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => exact ⟨L.zero_mem, P.zero_mem⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy, hyP⟩ := hy
    obtain ⟨hz, hzP⟩ := hz
    exact ⟨L.add_mem hy hz, P.add_mem hyP hzP⟩
  | smul r y _ hy =>
    obtain ⟨hy, hyP⟩ := hy
    refine ⟨L.mul_mem r.2 hy, ?_⟩
    have : (⟨r • y, L.mul_mem r.2 hy⟩ : L) = r * ⟨y, hy⟩ := rfl
    rw [this]
    exact P.mul_mem_left _ hyP

private theorem coe_mem_spanIn_of_mem_span {L : Subalgebra k K} {T : Set K} {y : L}
    (hy : y ∈ Ideal.span {z : L | (z : K) ∈ T}) :
    (y : K) ∈ _root_.Desingularization.LogRegularModels.spanIn L T := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
  | smul r z _ hz =>
    have e : ((r • z : L) : K) = r • (z : K) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hz

theorem boundary_subset_radical_generator {X : _root_.Desingularization.LogRegularModels.Model k K} {π D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D)
    (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π D) {R : Subalgebra k K} (hR : R ∈ X) {g : K} (hg : D R = _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    π R ⊆ _root_.Desingularization.LogRegularModels.radical R {g} := by
  obtain ⟨⟨s, -, -, hsaff, hXeq⟩, -⟩ := hX
  have hRU : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXeq ▸ hR
  simp only [Set.mem_iUnion] at hRU
  obtain ⟨A, hAs, hRA⟩ := hRU
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXeq]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  obtain ⟨S', -, hS'A, -, hπA⟩ := hπ A (hsaff A hAs) hAX
  obtain ⟨S, -, hSA, -, hDA⟩ := hD A (hsaff A hAs) hAX
  have hRA' := hRA
  obtain ⟨p, hp, rfl⟩ := hRA
  set L := _root_.Desingularization.LogRegularModels.localizationAt A p
  have hAL : A ≤ L := le_localizationAt A p
  intro x hx
  rw [hπA L hRA'] at hx
  have hxL : x ∈ L := by
    obtain ⟨h, -⟩ := spanIn_mem_ideal (⊤ : Ideal L) (fun t ht => ⟨hAL (hS'A ht), Submodule.mem_top⟩) x hx
    exact h
  unfold _root_.Desingularization.LogRegularModels.radical
  refine ⟨hxL, ?_⟩
  rw [← hg, hDA L hRA']
  let I : Ideal L := Ideal.span {z : L | (z : K) ∈ S}
  have hrad : (⟨x, hxL⟩ : L) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    let q : Ideal A := Ideal.comap ((Subalgebra.inclusion hAL : A →ₐ[k] L) : A →+* L) P
    have hq : q.IsPrime := Ideal.comap_isPrime _ _
    have hSq : ∀ t ∈ S, ∃ a : A, a ∈ q ∧ (a : K) = t := by
      intro t ht
      refine ⟨⟨t, hSA ht⟩, ?_, rfl⟩
      show (⟨t, hAL (hSA ht)⟩ : L) ∈ P
      exact hIP (Ideal.subset_span ht)
    have hL'X : _root_.Desingularization.LogRegularModels.localizationAt A q ∈ X :=
      hAX ⟨q, hq, rfl⟩
    have hD1 : (1 : K) ∉ D (_root_.Desingularization.LogRegularModels.localizationAt A q) := by
      rw [hDA _ ⟨q, hq, rfl⟩]
      exact one_not_mem_spanIn_localizationAt hq hSq
    have hπ1 : (1 : K) ∉ π (_root_.Desingularization.LogRegularModels.localizationAt A q) :=
      fun h => hD1 (hO _ hL'X h)
    rw [hπA _ ⟨q, hq, rfl⟩] at hπ1
    have hS'P : ∀ t ∈ S', ∃ h : t ∈ L, (⟨t, h⟩ : L) ∈ P := by
      intro t ht
      refine ⟨hAL (hS'A ht), ?_⟩
      by_contra hnot
      have hb : (⟨t, hS'A ht⟩ : A) ∉ q := hnot
      exact hπ1 (one_mem_spanIn_localizationAt_of_not_mem hb ht)
    obtain ⟨hxL', hxP⟩ := spanIn_mem_ideal P hS'P x hx
    exact hxP
  obtain ⟨n, hn⟩ := hrad
  refine ⟨n, ?_⟩
  have := coe_mem_spanIn_of_mem_span hn
  simpa using this

end Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange
