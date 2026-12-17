import Foliation.AllRanks.Global.JoinOfModels.GluingListedPieces

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem pull_sumIdeal_eq_left_of_principal_of_lt {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {P n : IdealSheaf k K}
    (hP : IsFrameSupportedIdeal W β P) (hn : IsFrameSupportedIdeal W β n) {y R₁ : Subalgebra k K}
    (hyL : IsLocalSubalgebra y) (hR₁ : R₁ ∈ W) (hdy : Dominates y R₁) (w : AnalyticFrameLocus W β) (hwy : w.pt.HasCenter y)
    (hI : ∃ g, g ≠ 0 ∧ pullback W (addIdeal P n) y = spanIn y {g})
    (hineq : negLogIdealNorm W P w.pt < negLogIdealNorm W n w.pt) :
    pullback W (addIdeal P n) y = pullback W P y := by
  have hwR₁ : w.pt.HasCenter R₁ := FrameOfVariety.centre_of_dominates hwy hdy
  obtain ⟨g, hg0, hg⟩ := hI
  have hpullI : pullback W (addIdeal P n) y = spanIn y (P R₁ ∪ n R₁) := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hW hR₁ hyL hdy]
    exact FrameOfVariety.spanIn_spanIn_of_le hdy.1 _
  rw [hpullI] at hg
  obtain ⟨t, ht, ht0, htg⟩ := (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hyL hg0 hg
  have htP : t ∈ P R₁ := by
    rcases ht with ht | ht
    · exact ht
    exfalso
    obtain ⟨-, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hP.1 hR₁
    have hTsub : T ⊆ R₁ := fun x hx => FrameOfVariety.isCoherentIdeal_subset hW hP.1 hR₁ (hT ▸ Submodule.subset_span hx)
    obtain ⟨⟨g1, hg1T, hg1⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm hW hR₁ hwR₁ hTf ⟨f0, hf0T⟩ hTsub hT
    obtain ⟨-, -, T', hTf', ⟨f0', hf0T', -⟩, hT'⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hn.1 hR₁
    have hTsub' : T' ⊆ R₁ := fun x hx => FrameOfVariety.isCoherentIdeal_subset hW hn.1 hR₁ (hT' ▸ Submodule.subset_span hx)
    have htn : w.pt.v t ≤ idealNorm W n w.pt := ((ChartProperties.valuationPointAxioms k).norm hW hR₁ hwR₁ hTf' ⟨f0', hf0T'⟩ hTsub' hT').2 t ht
    have hg1P : g1 ∈ P R₁ := hT ▸ Submodule.subset_span hg1T
    have hg1y : g1 ∈ spanIn y {t} := htg ▸ Submodule.subset_span (Or.inl hg1P)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hg1y
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have htR : t ∈ R₁ := FrameOfVariety.isCoherentIdeal_subset hW hn.1 hR₁ ht
    have hv : w.pt.v g1 ≤ w.pt.v t := by
      rw [← hr, w.pt.mul _ (hwy.1 r.2) _ (hwy.1 (hdy.1 htR))]
      exact mul_le_of_le_one_left (w.pt.nonneg _) (hwy.2 r r.2).1
    have hle : idealNorm W P w.pt ≤ idealNorm W n w.pt := by rw [hg1]; linarith
    have hpos := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hP w
    have := Real.log_le_log hpos hle
    unfold negLogIdealNorm at hineq
    linarith
  have hPy : pullback W P y = spanIn y {t} := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hW hR₁ hyL hdy]
    have htg' : Submodule.span y (P R₁ ∪ n R₁) = Submodule.span y {t} :=
      SetLike.coe_injective htg
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [← htg']; exact Submodule.span_mono Set.subset_union_left
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span htP
  rw [hpullI, hPy]
  exact htg

theorem exists_chart_le_of_le_at {V : Model k K} (hV : IsNormalVariety V) {I J : IdealSheaf k K} (hI : IsCoherentIdeal V I) (hJ : IsCoherentIdeal V J)
    {y : Subalgebra k K} (hy : y ∈ V) (h : I y ⊆ J y) :
    ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V ∧ ∀ R ∈ spec A, I R ⊆ J R := by
  obtain ⟨hO, -⟩ := (ChartProperties.idealSheafAxioms k).le_open (FrameOfVariety.isOpenIn_self hV) hI hJ
  obtain ⟨A, hA, hyA, hAS⟩ := hO.2 y ⟨hy, h⟩
  exact ⟨A, hA, hyA, fun R hR => (hAS hR).1, fun R hR => (hAS hR).2⟩

theorem exists_common_chart_of_forall {V : Model k K} {t : ℕ} (Q : Fin t → Subalgebra k K → Prop) {y : Subalgebra k K}
    (h0 : ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V)
    (hQ : ∀ a, ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ ∀ R ∈ spec A, Q a R) :
    ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V ∧ ∀ a, ∀ R ∈ spec A, Q a R := by
  have key : ∀ s : Finset (Fin t), ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V ∧ ∀ a ∈ s, ∀ R ∈ spec A, Q a R := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · obtain ⟨A, hA, hy, hAV⟩ := h0
      exact ⟨A, hA, hy, hAV, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    · intro a s _ ih
      obtain ⟨A, hA, hy, hAV, hs⟩ := ih
      obtain ⟨A₁, hA₁, hy₁, hQ₁⟩ := hQ a
      have hO : IsOpenSubspace (spec A ∩ spec A₁) (spec A) :=
        (ChartProperties.normalVarietyProperties k).inter (⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩ : IsOpenSubspace (spec A) (spec A))
          (⟨subset_rfl, fun _ hR => ⟨A₁, hA₁, hR, subset_rfl⟩⟩ : IsOpenSubspace (spec A₁) (spec A₁))
      obtain ⟨A₂, hA₂, hy₂, hA₂s⟩ := hO.2 y ⟨hy, hy₁⟩
      refine ⟨A₂, hA₂, hy₂, fun R hR => hAV (hA₂s hR).1, ?_⟩
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact fun R hR => hQ₁ R (hA₂s hR).2
      · exact fun R hR => hs b hb R (hA₂s hR).1
  obtain ⟨A, hA, hy, hAV, hs⟩ := key Finset.univ
  exact ⟨A, hA, hy, hAV, fun a => hs a (Finset.mem_univ a)⟩

end gen

section frame
variable {k E : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field E] [Algebra k E] {K : IntermediateField k E}
  {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem nonempty_B_of_LT (ff : LocalGoodness.FrameData K F X π) (hβ : IsCoherentIdeal ff.model ff.β) (w : AnalyticFrameLocus ff.model ff.β) :
    ff.residualLocus.Nonempty := by
  by_contra hB
  obtain ⟨⟨-, -, R₁, hR₁, hc⟩, hnorm⟩ := w.2
  have h1 : (1 : K) ∈ ff.β R₁ := ⟨R₁.one_mem, fun R' hR' _ hξ hV => absurd ⟨R', ⟨hR', hξ⟩, hV⟩ hB⟩
  obtain ⟨-, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self ff.isNormalVariety) hβ hR₁
  have hTsub : T ⊆ R₁ := fun x hx => FrameOfVariety.isCoherentIdeal_subset ff.isNormalVariety hβ hR₁ (hT ▸ Submodule.subset_span hx)
  have hle := ((ChartProperties.valuationPointAxioms k).norm ff.isNormalVariety hR₁ hc hTf ⟨f0, hf0T⟩ hTsub hT).2 1 h1
  have hv1 : w.1.v 1 = 1 := w.1.one
  have : idealNorm ff.model ff.β w.1 = Real.exp (-1) := hnorm
  change w.1.v 1 ≤ idealNorm ff.model ff.β w.1 at hle
  rw [hv1, this] at hle
  have : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  linarith

end frame

end

end Foliation.AllRanks.Global.JoinOfModels
