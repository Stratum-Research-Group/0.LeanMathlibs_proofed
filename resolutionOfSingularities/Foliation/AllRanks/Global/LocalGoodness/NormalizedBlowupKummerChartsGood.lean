import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupCharts

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem pull_eq_spanIn_of_dominates [Desingularization.PerfectBaseField k] (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ V) (hl₀ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀)
    (hl' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hd : Dominates R' R₀) : pullback X π R' = spanIn R' (pullback X π R₀) := by
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  obtain ⟨Rx, hRx, hdx⟩ := exists_dominated_of_isFrameOpen ff hV R₀ hR₀
  rw [pull_eq_of_dominates hX subset_rfl π hl' hRx (dominates_trans hd hdx), pull_eq_of_dominates hX subset_rfl π hl₀ hRx hdx,
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_spanIn hd.1]

theorem spanIn_piGens_eq_of_dominates [Desingularization.PerfectBaseField k] (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) {A A' : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) (hAA' : A ≤ A')
    (hdom : ∀ R' ∈ spec A', ∃ R₀ ∈ spec A, Dominates R' R₀) (C : Subalgebra k E) (hC : Statement.mapToExtension K A' ≤ C) :
    spanIn C (piGens K X π A') = spanIn C (piGens K X π A) := by
  obtain ⟨S, hSA, hSgen⟩ := piGens_coherent hS ff hV hA hAV
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hpull : ∀ R' ∈ spec A', pullback X π R' = spanIn R' S := by
    intro R' hR'
    obtain ⟨R₀, hR₀, hd⟩ := hdom R' hR'
    rw [pull_eq_spanIn_of_dominates hS ff hV (hAV hR₀) (hB.spec_iff.1 hR₀).1 (hB.spec_iff.1 hR').1 hd, hSgen R₀ hR₀,
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_spanIn hd.1]
  have hSpi : ∀ s ∈ S, ((s : K) : E) ∈ piGens K X π A := fun s hs ↦
    ⟨s, hSA hs, fun R hR ↦ by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  apply Set.Subset.antisymm
  · show ((Submodule.span C (piGens K X π A') : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π A) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro x ⟨g, hg, hgR, rfl⟩
    have hgS : g ∈ spanIn A' S :=
      hB.span_local.2 fun R hR ↦ by rw [← hpull R hR]; exact hgR R hR
    have hgS' : g ∈ Submodule.span A' S := hgS
    refine Submodule.span_induction (p := fun y _ ↦ ((y : K) : E) ∈ (Submodule.span C (piGens K X π A) : Set E))
      (fun y hy ↦ Submodule.subset_span (hSpi y hy)) ?_ ?_ ?_ hgS'
    · simp
    · intro y z _ _ hy hz
      have := (Submodule.span C (piGens K X π A)).add_mem hy hz
      simpa using this
    · intro a y _ hy
      have haC : ((a : K) : E) ∈ C := hC ⟨(a : K), a.2, rfl⟩
      have := (Submodule.span C (piGens K X π A)).smul_mem (⟨((a : K) : E), haC⟩ : C) hy
      rw [Subalgebra.smul_def] at this ⊢
      simpa using this
  · show ((Submodule.span C (piGens K X π A) : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π A') : Set E)
    apply Submodule.span_mono
    rintro x ⟨g, hg, hgR, rfl⟩
    refine ⟨g, hAA' hg, fun R' hR' ↦ ?_, rfl⟩
    obtain ⟨R₀, hR₀, hd⟩ := hdom R' hR'
    rw [pull_eq_spanIn_of_dominates hS ff hV (hAV hR₀) (hB.spec_iff.1 hR₀).1 (hB.spec_iff.1 hR').1 hd]
    exact Submodule.subset_span (hgR R₀ hR₀)

theorem kummerChart_eq_normalizationIn {A' N : Subalgebra k E} {L : IntermediateField k E} {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (h1 : A' ≤ N) (h2 : ∀ y ∈ N, IsIntegral A' y)
    (hL : ∀ y, y ∈ L ↔ y ∈ KummerCharts.kummerField K G m h e) :
    KummerCharts.kummerChart K A' G m h e = InvariantIdeals.normalizationIn N L := by
  ext y
  show y ∈ (integralClosure A' E).restrictScalars k ⊓ (KummerCharts.kummerField K G m h e).toSubalgebra ↔
    y ∈ (integralClosure N E).restrictScalars k ⊓ L.toSubalgebra
  simp only [Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff,
    IntermediateField.mem_toSubalgebra, hL]
  constructor
  · rintro ⟨hy, hyL⟩; exact ⟨KummerCharts.isIntegral_mono_subalgebra h1 hy, hyL⟩
  · rintro ⟨hy, hyL⟩; exact ⟨InvariantIdeals.isIntegral_trans_subalgebra A' N h2 hy, hyL⟩

end Foliation.AllRanks.Global.LocalGoodness
