import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace LocalizedUntiltPoint
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_subset_of_subset {R : Subalgebra Λ K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem spanIn_mono_left {R R' : Subalgebra Λ K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span R' S).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' S).add_mem hx hy
  | smul r x _ hx =>
    have : r • x = (⟨(r : K), h r.2⟩ : R') • x := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]; exact (Submodule.span R' S).smul_mem _ hx

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra Λ K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) (hu : IsUnitIn R x) :
    (1 : K) ∈ spanIn R S := by
  have h1 : (1 : K) = (⟨x⁻¹, hu.2.2⟩ : R) • x := by
    rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hu.2.1).symm
  rw [h1]; exact (Submodule.span R S).smul_mem _ hx

theorem isUnitIn_mul {R : Subalgebra Λ K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_mono {R R' : Subalgebra Λ K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem dominates_trans {A B C : Subalgebra Λ K} (hAB : Dominates A B) (hBC : Dominates B C) : Dominates A C :=
  ⟨le_trans hBC.1 hAB.1, hBC.2.trans hAB.2⟩

theorem dominates_refl (A : Subalgebra Λ K) : Dominates A A := ⟨le_rfl, subset_rfl⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace Λ K} {J : IdealSheaf Λ K} {S : Subalgebra Λ K} (h : S ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, _, _, _, _, _, _, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem idealSheaf_subset_of_isOpenSubspace {V W : PointSpace Λ K} (hVW : IsOpenSubspace V W) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal V J) {R : Subalgebra Λ K}
    (hR : R ∈ V) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  rw [hS R hRA]
  exact spanIn_subset_of_subset (hSA.trans (le_of_mem_spec hRA))

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O} [FaithfulSMul Λ K]

theorem eval_ne_zero_iff_isUnitIn (Q : UntiltPoint Vp Λ K) (x : Q.R) : Q.η x ≠ 0 ↔ IsUnitIn Q.R (x : K) := by
  rw [Ne, Q.ker]; exact not_not

noncomputable def evalKernel (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : Ideal R :=
  RingHom.ker (Q.η.comp (Subalgebra.inclusion h))

theorem notMem_evalKernel_iff (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) (x : R) :
    x ∉ evalKernel Q h ↔ IsUnitIn Q.R (x : K) := by
  rw [evalKernel, RingHom.mem_ker]
  exact eval_ne_zero_iff_isUnitIn Q (Subalgebra.inclusion h x)

theorem evalKernel_isPrime (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : (evalKernel Q h).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rw [notMem_evalKernel_iff]
    exact ⟨Q.R.one_mem, one_ne_zero, by simp [Q.R.one_mem]⟩
  · intro x y hxy
    by_contra hc
    rw [not_or, notMem_evalKernel_iff, notMem_evalKernel_iff] at hc
    have := isUnitIn_mul hc.1 hc.2
    exact (notMem_evalKernel_iff Q h (x * y)).2 (by push_cast; exact this) hxy

noncomputable def localizedSubalgebra (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : Subalgebra Λ K := localizationAt R (evalKernel Q h)

theorem le_localizedSubalgebra (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : R ≤ localizedSubalgebra Q h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem localizedSubalgebra_le (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : localizedSubalgebra Q h ≤ Q.R := by
  unfold localizedSubalgebra localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro _ (hx | ⟨b, hb, rfl⟩)
  · exact h hx
  · exact ((notMem_evalKernel_iff Q h b).1 hb).2.2

theorem isUnitIn_support_iff_isUnitIn_localizedSubalgebra (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) {x : K} (hx : x ∈ localizedSubalgebra Q h) :
    IsUnitIn Q.R x ↔ IsUnitIn (localizedSubalgebra Q h) x := by
  constructor
  · intro hu
    obtain ⟨a, b, hb, rfl⟩ := (SeparatedLocalization.mem_localizationAt_iff (evalKernel_isPrime Q h)).1 hx
    have hbU : IsUnitIn Q.R (b : K) := (notMem_evalKernel_iff Q h b).1 hb
    have hb0 : (b : K) ≠ 0 := hbU.2.1
    have ha : IsUnitIn Q.R (a : K) := by
      have := isUnitIn_mul hu hbU
      rwa [div_mul_cancel₀ _ hb0] at this
    have haR : IsUnitIn (localizedSubalgebra Q h) (a : K) := SeparatedLocalization.isUnitIn_localizationAt_of_notMem ((notMem_evalKernel_iff Q h a).2 ha)
    refine ⟨hx, hu.2.1, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact (localizedSubalgebra Q h).mul_mem (le_localizedSubalgebra Q h b.2) haR.2.2
  · exact isUnitIn_mono (localizedSubalgebra_le Q h)

noncomputable def localizedUntiltPoint (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : UntiltPoint Vp Λ K where
  ξ := Q.ξ
  dist := Q.dist
  R := localizedSubalgebra Q h
  η := Q.η.comp (Subalgebra.inclusion (localizedSubalgebra_le Q h))
  ker := fun x => by
    show Q.η (Subalgebra.inclusion (localizedSubalgebra_le Q h) x) = 0 ↔ _
    rw [Q.ker]
    exact not_congr (isUnitIn_support_iff_isUnitIn_localizedSubalgebra Q h x.2)

theorem localizedUntiltPoint_support (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) : (localizedUntiltPoint Q h).R = localizedSubalgebra Q h := rfl

theorem localizedUntiltPoint_eval (Q : UntiltPoint Vp Λ K) {R : Subalgebra Λ K} (h : R ≤ Q.R) {f : K} (hf : f ∈ localizedSubalgebra Q h) :
    (localizedUntiltPoint Q h).η ⟨f, hf⟩ = Q.η ⟨f, localizedSubalgebra_le Q h hf⟩ := rfl

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O}

theorem spanIn_spanIn (R : Subalgebra Λ K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem isUnitIn_pow {R : Subalgebra Λ K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => exact ⟨by simp [R.one_mem], by simp, by simp [R.one_mem]⟩
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem frameBoundaryIdeal_subset (hv : VarietyProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (R : Subalgebra Λ K) : frameBoundaryIdeal F R ⊆ R := by
  apply spanIn_subset_of_subset
  rintro f ⟨R0, hR0, hd, hf⟩
  exact hd.1 (idealSheaf_subset_of_isOpenSubspace ⟨subset_rfl, fun R hR => hv.pt F.var hR⟩ F.idl hR0 hf)

end
end LocalizedUntiltPoint
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
