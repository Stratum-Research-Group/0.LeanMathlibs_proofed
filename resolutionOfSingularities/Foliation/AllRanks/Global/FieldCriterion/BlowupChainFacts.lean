import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.LocalGoodness.ListPullback
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field L] [Algebra k L]

theorem isLocalSubalgebra_of_mem_nbl {W : Model k L} {J : IdealSheaf k L} {R : Subalgebra k L} (h : R ∈ normalizedBlowup W J) : IsLocalSubalgebra R := by
  obtain ⟨R₀, -, j, -, -, A, -, hRA, -⟩ := h
  exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1

theorem nbl_empty_left (J : IdealSheaf k L) : normalizedBlowup (∅ : Model k L) J = ∅ := by
  ext R
  constructor
  · rintro ⟨R₀, hR₀, -⟩
    exact absurd hR₀ (by simp)
  · intro h
    exact absurd h (by simp)

theorem pull_principal_of_mem_nbl {W : Model k L} (hW : IsNormalVariety W) {J : IdealSheaf k L} (hJ : IsCoherentIdeal W J) {R : Subalgebra k L}
    (h : R ∈ normalizedBlowup W J) : ∃ g : L, g ≠ 0 ∧ pullback W J R = spanIn R {g} := by
  obtain ⟨g, hg⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ).2.2.1 R h
  refine ⟨g, ?_, hg⟩
  rintro rfl
  obtain ⟨R₀, hR₀, j, hj, hj0, -, -, -, hd⟩ := h
  have hjm : j ∈ pullback W J R := by
    unfold pullback spanIn
    exact Submodule.subset_span ⟨R₀, hR₀, hd, hj⟩
  rw [hg] at hjm
  unfold spanIn at hjm
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hjm
  obtain ⟨a, ha⟩ := hjm
  exact hj0 (by rw [← ha, smul_zero])

theorem isNormalVariety_of_openIn_model {X W V : Model k L} {π : IdealSheaf k L} (hX : IsNormalVariety X)
    (hW : Statement.RationalCharts.IsNormalizedBlowupModel X π W) (hV : IsOpenSubspace V W) (hne : V.Nonempty) : IsNormalVariety V := by
  obtain ⟨J, hJ, -, rfl, -⟩ := hW
  exact (ChartProperties.normalVarietyProperties k).openVar L V (normalizedBlowup X J) ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ).1 hV hne

theorem pull_invertible_along_nbl_chain {V : Model k L} (hV : V.Nonempty → IsNormalVariety V) {af : IdealSheaf k L} (haf : IsCoherentIdeal V af)
    (Ys : ℕ → Model k L) (cs : ℕ → IdealSheaf k L) (l : ℕ) (h0 : Ys 0 = normalizedBlowup V af)
    (hstep : ∀ i < l, Ys (i + 1) = normalizedBlowup (Ys i) (cs i)) :
    ∀ i ≤ l, ∀ R ∈ Ys i, IsLocalSubalgebra R ∧ (∃ R₀ ∈ V, Dominates R R₀) ∧
      ∃ g : L, g ≠ 0 ∧ pullback V af R = spanIn R {g} := by
  intro i
  induction i with
  | zero =>
    intro _ R hR
    rw [h0] at hR
    obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hRA, hd⟩ := id hR
    exact ⟨isLocalSubalgebra_of_mem_nbl hR, ⟨R₀, hR₀, hd⟩, pull_principal_of_mem_nbl (hV ⟨R₀, hR₀⟩) haf hR⟩
  | succ i ih =>
    intro hi R hR
    rw [hstep i (by omega)] at hR
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := id hR
    obtain ⟨hl1, ⟨R₀, hR₀, hd0⟩, g, hg0, hg⟩ := ih (by omega) R₁ hR₁
    have hV' : IsNormalVariety V := hV ⟨R₀, hR₀⟩
    refine ⟨isLocalSubalgebra_of_mem_nbl hR, ⟨R₀, hR₀, Curves.GlobalStep.Seeing.dominates_trans hd hd0⟩, g, hg0, ?_⟩
    exact Curves.GlobalStep.Seeing.pull_principal_of_dominates hV' af hR₀ hl1 (isLocalSubalgebra_of_mem_nbl hR) hd0 hd hg

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
section Cart

variable {K : IntermediateField k E} [Desingularization.PerfectBaseField k]

theorem isCartierOn_of_principal {W : Model k K} (hW : IsNormalVariety W) {D : IdealSheaf k K} (hD : IsCoherentIdeal W D)
    (hP : ∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ D R = spanIn R {g}) : IsCartierOn W D := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR
  obtain ⟨S, hSfin, -, -, hSgen⟩ := hD A hA hAW
  obtain ⟨g, hg0, hg⟩ := hP R hR
  have hRloc : IsLocalSubalgebra R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1
  obtain ⟨t, htS, ht0, hSt⟩ := (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hRloc hg0 ((hSgen R hRA).symm.trans hg)
  have hTR : (fun s => s / t) '' S ⊆ (R : Set K) := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    have hs' : s ∈ spanIn R {t} := by
      rw [← hSt]
      exact Submodule.subset_span hs
    unfold spanIn at hs'
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hs'
    obtain ⟨a, ha⟩ := hs'
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  obtain ⟨f, hfA, hfU, hTf⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hRA (hSfin.image _) hTR
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAf, hspec⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hf0
  refine ⟨away A f, hAf, ?_, ?_, t, ht0, ?_⟩
  · rw [hspec]
    exact ⟨hRA, hfU⟩
  · rw [hspec]
    exact fun R' hR' => hAW hR'.1
  · intro R' hR'
    have hR'A : R' ∈ spec A := by
      rw [hspec] at hR'
      exact hR'.1
    have hle : away A f ≤ R' := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hR').2.1
    rw [hSgen R' hR'A]
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      have hst : s / t ∈ R' := hle (hTf ⟨s, hs, rfl⟩)
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨s / t, hst⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ s ht0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span htS

theorem isCartierOn_pull_nbl_step {X : Model k K} {π : IdealSheaf k K} (hX : IsNormalVariety X) (Ys : ℕ → Model k K) (cs : ℕ → IdealSheaf k K)
    (i : ℕ) (hYi : ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (Ys i) W) (hc : IsCoherentIdeal (Ys i) (cs i))
    (hstep : Ys (i + 1) = normalizedBlowup (Ys i) (cs i)) :
    IsCartierOn (Ys (i + 1)) (pullback (Ys i) (cs i)) ∧ ∀ R ∈ Ys (i + 1), pullback (Ys i) (cs i) R ⊆ (R : Set K) := by
  by_cases hne : (Ys i).Nonempty
  · obtain ⟨W, hW, hYW⟩ := hYi
    have hv : IsNormalVariety (Ys i) := isNormalVariety_of_openIn_model hX hW hYW hne
    obtain ⟨hv1, hmod, -, -⟩ := (ChartProperties.normalizedBlowupChartDescription k).var hv hc
    rw [hstep]
    have hOpen : IsOpenSubspace (normalizedBlowup (Ys i) (cs i)) (normalizedBlowup (Ys i) (cs i)) :=
      ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv1 hR⟩
    have hidl := ((ChartProperties.idealSheafAxioms k).pull_idl hv hOpen hmod.1 hc).1
    refine ⟨isCartierOn_of_principal hv1 hidl (fun R hR => pull_principal_of_mem_nbl hv hc hR), ?_⟩
    intro R hR
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := id hR
    rw [(ChartProperties.idealSheafAxioms k).pull_at hv hR₁ (isLocalSubalgebra_of_mem_nbl hR) hd]
    have hvOpen : IsOpenSubspace (Ys i) (Ys i) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
    have hsub : cs i R₁ ⊆ (R₁ : Set K) := ((ChartProperties.idealSheafAxioms k).at_pt hvOpen hc hR₁).1
    intro x hx
    unfold spanIn at hx
    have key : Submodule.span R (cs i R₁) ≤ LinearMap.range (Algebra.linearMap R K) := by
      rw [Submodule.span_le]
      intro y hy
      exact ⟨⟨y, hd.1 (hsub hy)⟩, rfl⟩
    obtain ⟨z, hz⟩ := key hx
    rw [← hz]
    exact z.2
  · have he : Ys i = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have he' : Ys (i + 1) = ∅ := by rw [hstep, he]; exact nbl_empty_left _
    rw [he']
    exact ⟨fun R hR => absurd hR (by simp), fun R hR => absurd hR (by simp)⟩

end Cart

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem pull_invertible_on_last_of_isResolutionOutput (h0 : FoliationSetting K F X π) {V : Model k K} {af : IdealSheaf k K} (haf : IsCoherentIdeal V af)
    {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ∀ R ∈ S.coarseSpace S.length, ∃ g : K, g ≠ 0 ∧ pullback V af R = spanIn R {g} := by
  have : IsAlgClosed k := h0.1
  obtain ⟨-, hX, -, ⟨W, hW, hVW⟩, -⟩ := hCP
  obtain ⟨hY0, -, -, -, h1p, -⟩ := hS
  intro R hR
  exact (pull_invertible_along_nbl_chain (fun hne => isNormalVariety_of_openIn_model hX hW hVW hne) haf S.coarseSpace S.coarseIdeal S.length hY0
    (fun i hi => (h1p.2 i hi).2.2.1) S.length le_rfl R hR).2.2

theorem isCartierOn_exceptional_of_isResolutionOutput (h0 : FoliationSetting K F X π) {V Y : Model k K} {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Y CS) (hS : IsResolutionOutput K F X π Y CS S) :
    ∀ i < S.length, IsCartierOn (S.coarseSpace (i + 1)) (pullback (S.coarseSpace i) (S.coarseIdeal i)) ∧
      ∀ R ∈ S.coarseSpace (i + 1), pullback (S.coarseSpace i) (S.coarseIdeal i) R ⊆ (R : Set K) := by
  have : IsAlgClosed k := h0.1
  obtain ⟨-, hX, -⟩ := hCP
  obtain ⟨-, -, -, -, h1p, -⟩ := hS
  intro i hi
  exact isCartierOn_pull_nbl_step hX S.coarseSpace S.coarseIdeal i (h1p.1 i (le_of_lt hi)).1 (h1p.2 i hi).2.1 (h1p.2 i hi).2.2.1

end Foliation.AllRanks.Global.FieldCriterion
