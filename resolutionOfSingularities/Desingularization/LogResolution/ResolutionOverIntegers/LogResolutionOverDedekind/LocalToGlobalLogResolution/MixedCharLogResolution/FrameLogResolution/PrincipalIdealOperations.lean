import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isPrincipalAt_congr {I J : IdealSheaf k K} {R : Subalgebra k K} (h : I R = J R) (hI : IsPrincipalAt I R) :
    IsPrincipalAt J R := by
  obtain ⟨g, hg⟩ := hI
  exact ⟨g, h ▸ hg⟩

theorem isPrincipalAt_idealPow {I : IdealSheaf k K} {R : Subalgebra k K} (h : IsPrincipalAt I R) (n : ℕ) :
    IsPrincipalAt (idealPow I n) R := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g ^ n, ?_⟩
  simp only [idealPow, spanIn] at hg ⊢
  rw [hg, Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isPrincipalAt_idealMul {I J : IdealSheaf k K} {R : Subalgebra k K} (hI : IsPrincipalAt I R) (hJ : IsPrincipalAt J R) :
    IsPrincipalAt (idealMul I J) R := by
  obtain ⟨g, hg⟩ := hI
  obtain ⟨h, hh⟩ := hJ
  refine ⟨g * h, ?_⟩
  have e : {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} = I R * J R := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  simp only [idealMul, spanIn] at hg hh ⊢
  rw [e, hg, hh, ← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq, Submodule.span_mul_span,
    Set.singleton_mul_singleton]

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  apply le_antisymm
  · refine Submodule.span_le.2 (fun x hx => ?_)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have : (r : K) * y = ((⟨r, h r.2⟩ : R') : K) * y := rfl
      rw [Subalgebra.smul_def, smul_eq_mul, this, ← smul_eq_mul, ← Subalgebra.smul_def]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem idealNorm_congr {W : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : LocalSeminorm k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isLocalSubalgebra_of_mem_of_isNormalVariety (hB : ChartAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, hRA⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hRA

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) {X Wa : PointSpace k K} {J J' N : IdealSheaf k K} {d : ℕ} {R0 R' : Subalgebra k K}
    (hX : IsNormalVariety X) (hWa : IsNormalVariety Wa) (hOv : LiesOver Wa X) (hR0 : R0 ∈ Wa) (hloc : IsLocalSubalgebra R')
    (hdR : Dominates R' R0) (hPJ : IsPrincipalAt (pullback X J) R0) (hN : IsPrincipalAt (pullback Wa N) R')
    (hJ' : ∀ R ∈ Wa, pullback X J' R = idealMul (idealPow (pullback X J) d) N R) : IsPrincipalAt (pullback X J') R' := by
  have hex : ∃ R ∈ Wa, Dominates R' R := ⟨R0, hR0, hdR⟩
  have e1 : pullback X J' R' = pullback Wa (idealMul (idealPow (pullback X J) d) N) R' := by
    rw [← hI.pull_pull hX hWa hOv hloc hex, hI.pull_at hWa hR0 hloc hdR, hJ' R0 hR0,
      ← hI.pull_at (J := idealMul (idealPow (pullback X J) d) N) hWa hR0 hloc hdR]
  have hops1 := hI.pull_ops (I := idealPow (pullback X J) d) (J := N) hWa hloc hex
  have hops2 := hI.pull_ops (I := pullback X J) (J := N) hWa hloc hex
  have hP : IsPrincipalAt (pullback Wa (pullback X J)) R' := by
    obtain ⟨h, hh⟩ := hPJ
    exact ⟨h, by rw [hI.pull_at hWa hR0 hloc hdR, hh, spanIn_spanIn_of_le hdR.1]⟩
  have hm : IsPrincipalAt (idealMul (pullback Wa (idealPow (pullback X J) d)) (pullback Wa N)) R' :=
    isPrincipalAt_idealMul (isPrincipalAt_congr (hops2.2.2 d).symm (isPrincipalAt_idealPow hP d)) hN
  exact isPrincipalAt_congr (e1.trans hops1.1).symm hm

end

theorem mul_pow_eq_min_pow_mul_max {J A B C : ℝ} (d r n₃ ν : ℕ) (hJ : 0 < J) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hr : 0 < r) :
    J ^ d * (A ^ r * C ^ r) = (min (A / (Real.exp (-((n₃ : ℝ) / r)) * B)) (C / Real.exp (-(ν : ℝ)))) ^ r *
      (J ^ d * max (A ^ r * Real.exp (-1) ^ (r * ν)) (C ^ r * (B ^ r * Real.exp (-1) ^ n₃))) := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hE : Real.exp (-1) ^ (r * ν) = Real.exp (-(ν : ℝ)) ^ r := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hF : Real.exp (-1) ^ n₃ = Real.exp (-((n₃ : ℝ) / r)) ^ r := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hE, hF]
  have hE0 := Real.exp_pos (-(ν : ℝ))
  have hF0 := Real.exp_pos (-((n₃ : ℝ) / r))
  generalize Real.exp (-(ν : ℝ)) = E at hE0 ⊢
  generalize Real.exp (-((n₃ : ℝ) / r)) = F at hF0 ⊢
  rcases le_total (A / (F * B)) (C / E) with h | h
  · rw [min_eq_left h]
    have h' : A * E ≤ C * (B * F) := by
      rw [div_le_div_iff₀ (by positivity) hE0] at h
      linarith
    have hp : A ^ r * E ^ r ≤ C ^ r * (B ^ r * F ^ r) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h' r
    rw [max_eq_right hp, div_pow]
    field_simp
    ring
  · rw [min_eq_right h]
    have h' : C * (B * F) ≤ A * E := by
      rw [div_le_div_iff₀ hE0 (by positivity)] at h
      linarith
    have hp : C ^ r * (B ^ r * F ^ r) ≤ A ^ r * E ^ r := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h' r
    rw [max_eq_left hp, div_pow]
    field_simp

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer
