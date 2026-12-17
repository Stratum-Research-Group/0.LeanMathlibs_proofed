import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace IdealNormIntegralClosure
section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isOpenSubspace_self (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem exists_mem_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R₀, hR₀, hd⟩

theorem exists_isCentredAt_of_mem_tube (hM : ModelProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {w : LocalSeminorm k K} (hw : w ∈ F.tube F.X) :
    ∃ R ∈ F.X, w.IsCentredAt R := by
  obtain ⟨R, ⟨hR, hc⟩, -⟩ := hM.centre (hM.self F).1 hw
  exact ⟨R, hR, hc⟩

theorem idealNorm_le_one (hP : ValuativePointProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    (w : LocalSeminorm k K) : idealNorm W J w ≤ 1 := by
  by_cases hc : ∃ R ∈ W, w.IsCentredAt R
  · exact (hP.norm_ops hW hJ hJ hc).2.2.2.2.2.1
  · rw [IntegralClosureIdealNorm.idealNorm_eq_zero_of_not_isCentredAt hc]; norm_num

theorem idealNorm_eq_one_of_not_boundaryIdeal_lt_one (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (hV : VarietyProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {J : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) {w : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.IsCentredAt R)
    (hπ : ¬ idealNorm F.X F.π w < 1) : idealNorm F.X J w = 1 := by
  have hXv := F.var
  have hcen : ∃ R ∈ F.X, w.IsCentredAt R := ⟨R, hR, hc⟩
  obtain ⟨-, -, -, -, -, hle, hiff⟩ := hP.norm_ops hXv F.idl F.idl hcen
  have h1 : idealNorm F.X F.π w = 1 := le_antisymm hle (not_lt.1 hπ)
  have hπR : (1 : K) ∈ F.π R := (hiff R hR hc).1 h1
  obtain ⟨-, -, -, -, -, -, hiffJ⟩ := hP.norm_ops hXv hJ.1 hJ.1 hcen
  apply (hiffJ R hR hc).2
  have hpull : pullback F.X F.π R = F.π R := hI.pull_self hXv F.idl hR
  obtain ⟨-, n, hn⟩ := hJ.2.2 R hR (by rw [hpull]; exact hπR)
  have hsp := (hI.at_pt (isOpenSubspace_self hV hXv) hJ.1 hR).2.1
  rw [one_pow] at hn
  rw [← hsp]; exact hn

theorem subset_idealIntegralClosure_of_idealNorm_le (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hP : ValuativePointProperties k) (hV : VarietyProperties k) (hM : ModelProperties k)
    {j : ℕ} {F : EquivariantBoundaryVariety k K j} {J₁ J₂ : IdealSheaf k K} (hJ₁ : F.IsAdmissibleIdeal F.X J₁) (hJ₂ : IsCoherentIdeal F.X J₂)
    (hle : ∀ w ∈ boundaryTube F F.X, idealNorm F.X J₂ w ≤ idealNorm F.X J₁ w) : ∀ R ∈ F.X, J₂ R ⊆ idealIntegralClosure R (J₁ R) := by
  intro R hR f hf
  have hXv := F.var
  have hXo := isOpenSubspace_self hV hXv
  obtain ⟨hJ1R, -, T, hTf, ⟨g0, hg0T, hg0⟩, hT⟩ := hI.at_pt hXo hJ₁.1 hR
  obtain ⟨hJ2R, -, T₂, hT₂f, ⟨g2, hg2T, -⟩, hT₂⟩ := hI.at_pt hXo hJ₂ hR
  have hTR : T ⊆ R := fun x hx => hJ1R (by rw [hT]; exact Submodule.subset_span hx)
  have hT₂R : T₂ ⊆ R := fun x hx => hJ2R (by rw [hT₂]; exact Submodule.subset_span hx)
  have hIsPt : IsChartPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hXv hR
    exact ⟨A, hA, hRA⟩
  have hicl : idealIntegralClosure R (J₁ R) = idealIntegralClosure R T := by rw [hT]; exact (hC.span (R := R) (I := T)).2.1
  rw [hicl, hVT.test hIsPt hTf ⟨g0, hg0T, hg0⟩]
  intro w hwR hwc
  obtain ⟨⟨w₀, ⟨hw₀X, hw₀π, -⟩, hw₀R, -⟩, -⟩ := hM.surj (hM.self F).1 hR
  have hwt : w ∈ F.tube F.X := by
    refine ⟨?_, ?_, R, hR, hwc⟩
    · rw [hwR, ← hw₀R]; exact hw₀X
    · rw [hwR, ← hw₀R]; exact hw₀π
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := hP.norm (J := J₁) hXv hR hwc hTf ⟨g0, hg0T⟩ hTR hT
  refine ⟨g, hgT, ?_⟩
  rw [← hg]
  by_cases hπ : idealNorm F.X F.π w < 1
  · obtain ⟨-, hle2⟩ := hP.norm (J := J₂) hXv hR hwc hT₂f ⟨g2, hg2T⟩ hT₂R hT₂
    exact (hle2 f hf).trans (hle w ⟨hwt, hπ⟩)
  · rw [idealNorm_eq_one_of_not_boundaryIdeal_lt_one hI hP hV hJ₁ hR hwc hπ]
    exact (hwc.2 f (hJ2R hf)).1

theorem isMonomialIdealAt_of_isCosupportedIn_of_isPrincipalAt (hI : IdealSheafProperties k) {U : PointSpace k K} {J π : IdealSheaf k K} (hUo : IsOpenSubspace U U) (hJ : IsCoherentIdeal U J)
    (hC : IsCosupportedIn U J π) (hPr : ∀ R ∈ U, IsPrincipalAt J R) : ∀ R ∈ U, IsMonomialIdealAt π J R := by
  intro R hR
  obtain ⟨g, hg⟩ := hPr R hR
  obtain ⟨hJR, -, T, -, ⟨f0, hf0T, hf0⟩, hT⟩ := hI.at_pt hUo hJ hR
  have hgJ : g ∈ J R := by rw [hg]; exact Submodule.subset_span rfl
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : f0 ∈ J R := by rw [hT]; exact Submodule.subset_span hf0T
    rw [hg] at h1
    simp [spanIn] at h1
    exact hf0 h1
  have hgM : g ∈ boundaryMonoid π R := by
    refine ⟨hJR hgJ, hg0, fun x hx => ?_⟩
    obtain ⟨hxR, n, hn⟩ := hC R hR hx
    refine ⟨hxR, n, ?_⟩
    rw [hg] at hn
    unfold spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn
  unfold IsMonomialIdealAt
  rw [hg]
  apply Set.Subset.antisymm
  · intro x hx
    have hgS : g ∈ spanIn R {g} ∩ boundaryMonoid π R := ⟨Submodule.subset_span rfl, hgM⟩
    exact Submodule.span_mono (R := R) (Set.singleton_subset_iff.2 hgS) hx
  · intro x hx
    have h1 := Submodule.span_mono (R := R) (Set.inter_subset_left (s := spanIn R {g}) (t := boundaryMonoid π R)) hx
    unfold spanIn at h1 ⊢
    rwa [Submodule.span_eq] at h1

theorem isPrincipalAt_pullback_unitIdeal {W : PointSpace k K} {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ W) (hd : Dominates R R₀) :
    IsPrincipalAt (pullback W unitIdeal) R := by
  refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    unfold pullback spanIn at hx
    refine Submodule.span_le.2 ?_ hx
    rintro y ⟨R₁, -, hd₁, hy⟩
    have hyR : y ∈ R := hd₁.1 hy
    exact Submodule.mem_span_singleton.2 ⟨⟨y, hyR⟩, by simp [Subalgebra.smul_def]⟩
  · intro x hx
    unfold pullback spanIn
    refine Submodule.span_mono ?_ hx
    rintro y rfl
    exact ⟨R₀, hR₀, hd, R₀.one_mem⟩
end
end IdealNormIntegralClosure
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
