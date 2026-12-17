import Foliation.Curves.GlobalStep.GradedVarietyWithBoundaryDefs
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Submodule GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem isCoherentIdeal_finite_spanIn_of_isCoveredByInvariantCharts {W : Model k K} (hW : F.grading.IsCoveredByInvariantCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  obtain ⟨A, a, -, b, c⟩ := hW R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p
theorem isCoherentIdeal_subset_of_isCoveredByInvariantCharts {W : Model k K} (hW : F.grading.IsCoveredByInvariantCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := isCoherentIdeal_finite_spanIn_of_isCoveredByInvariantCharts hW hJ hR
  rw [e]; exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset a
theorem isCoherentIdeal_spanIn_eq_of_isCoveredByInvariantCharts {W : Model k K} (hW : F.grading.IsCoveredByInvariantCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    spanIn R (J R) = J R := by
  obtain ⟨T, -, a, -, e⟩ := isCoherentIdeal_finite_spanIn_of_isCoveredByInvariantCharts hW hJ hR
  rw [e]; unfold spanIn; rw [span_span]

theorem isOpenIn_of_isCoveredByInvariantCharts_subset {V : Model k K} (h : F.grading.IsCoveredByInvariantCharts V) {W} (s : V ⊆ W) : IsOpenSubspace V W :=
  ⟨s, fun R hR => let ⟨A, a, _, b, c⟩ := h R hR; ⟨A, a, b, c⟩⟩

theorem isAdmissibleIdeal_unit : F.IsAdmissibleIdeal F.space fun R => (R : Set K) :=
  ⟨fun A _ _ => ⟨{1}, Set.finite_singleton _, by simp, ⟨1, rfl, one_ne_zero⟩, fun R _ => (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.spanIn_singleton_one R).symm⟩,
   fun A _ _ _ => ⟨{1}, by simp, fun f hf => ⟨0, hf ▸ F.grading.one⟩, fun R _ => (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.spanIn_singleton_one R).symm⟩,
   fun R _ f hf => by
    have : f ∈ R := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset (fun x hx => by obtain ⟨R', a, b, c⟩ := hx; exact b.1 (isCoherentIdeal_subset_of_isCoveredByInvariantCharts F.grading_isCoveredByInvariantCharts F.isCoherentIdeal_boundaryIdeal a c)) f hf
    exact And.intro this ⟨1, subset_span (by simpa using this)⟩⟩
theorem isModelSelf_of_nblVariety0 (nv : NormalizedBlowupIsVariety k) : IsModelSelf k := by
  intro K _ _ j F
  refine ⟨_, isAdmissibleIdeal_unit, Set.Subset.antisymm (fun R hR =>
    (nv K j F F.space _ F.isVariety F.grading_isCoveredByInvariantCharts isAdmissibleIdeal_unit.1 isAdmissibleIdeal_unit.2.1).2.2.2.1 R hR (one_mem _)) ?_⟩
  rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
  have un : ∀ x ∈ R, IsUnitIn (localizationAt _ p) x → IsUnitIn R x := fun x hx u => by
    by_contra h; exact (d.2 ⟨hx, h⟩).2 u
  have uf : IsUnitIn R f := un f hf ⟨d.1 hf, f0, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ p (mem_normalization_iff.2 (isIntegral_algebraMap
    (R := Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R))
    (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
  have a0 : Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R) ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx
    · show y / f ∈ R
      rw [div_eq_mul_inv]; exact mul_mem hy uf.2.2)
  have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
    obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.grading_isCoveredByInvariantCharts R hR
    exact mem_localizationAt_of_isIntegral hq a.2.2
  have a1 : normalization (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R)) ≤ R := fun x hx => hn x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl) (mem_normalization_iff.1 hx))
  have : localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact a1 hx
    · exact (un b (a1 b.2) (isUnitIn_localizationAt hb)).2.2)) d.1
  rw [this]; exact hR

open Classical in

theorem existsMemIdealValuationPos_of_nblVariety0 (nv : NormalizedBlowupIsVariety k) : ExistsMemIdealValuationPos k := by
  intro K _ _ j F J hJ w hw R hR c
  obtain ⟨A, a, -, hA, s⟩ := F.grading_isCoveredByInvariantCharts R hR
  obtain ⟨T, -, t2, -, t4⟩ := hJ.1 A a s
  have AR : A ≤ R := by obtain ⟨q, -, rfl⟩ := hA; exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A q
  have Aw := AR.trans c.1
  let p : Ideal A := { carrier := {x | w.v x = 0}
                       add_mem' := fun {x y} hx hy => le_antisymm
                         ((w.add _ (Aw x.2) _ (Aw y.2)).trans (max_le (le_of_eq hx) (le_of_eq hy))) (w.nonneg _)
                       zero_mem' := toFun_zero c
                       smul_mem' := fun r x hx => (w.mul _ (Aw r.2) _ (Aw x.2)).trans (mul_eq_zero_of_right _ hx) }
  have hp : p.IsPrime := ⟨(Ideal.ne_top_iff_one p).2 fun h => one_ne_zero (w.one.symm.trans h),
    fun {x y} h => mul_eq_zero.1 ((w.mul _ (Aw x.2) _ (Aw y.2)).symm.trans h)⟩
  have u : ∀ b : A, b ∉ p → IsUnitIn w.R b := fun b hb => by
    by_contra h; exact hb ((w.supp _ (Aw b.2)).2 h)
  have le : localizationAt A p ≤ w.R := Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Aw hx
    · exact (u b hb).2.2)
  have c1 : (trivialWithSupport w).HasCenter w.R := ⟨le_rfl, fun f hf => ⟨(trivialWithSupport_toFun_le_one_and_lt_one_iff w f).1, (trivialWithSupport_toFun_le_one_and_lt_one_iff w f).2.trans (w.supp f hf)⟩⟩
  have c2 : (trivialWithSupport w).HasCenter (localizationAt A p) := ⟨le, fun f hf => ⟨(trivialWithSupport_toFun_le_one_and_lt_one_iff w f).1, (trivialWithSupport_toFun_le_one_and_lt_one_iff w f).2.trans
    ⟨fun h v => (w.supp f (le hf)).1 h ⟨le hf, v.2.1, le v.2.2⟩, fun h => by
      obtain ⟨x, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hf
      by_cases hx : x ∈ p
      · rw [div_eq_mul_inv, w.mul _ (Aw x.2) _ (u b hb).2.2]; exact mul_eq_zero_of_left hx _
      · exact (h ⟨hf, div_ne_zero (coe_ne_zero_of_not_mem hx) (coe_ne_zero_of_not_mem hb), (mem_localizationAt_iff hp).2 ⟨b, x, hx, inv_div _ _⟩⟩).elim⟩⟩⟩
  obtain ⟨-, -, -, m, b⟩ := nv K j F F.space _ F.isVariety F.grading_isCoveredByInvariantCharts isAdmissibleIdeal_unit.1 isAdmissibleIdeal_unit.2.1
  have e : localizationAt A p = w.R := (b (trivialWithSupport w) ⟨_, hw.1, c1⟩ ⟨w.R, hw.1, rfl, one_mem _⟩).unique
    ⟨m _ (s ⟨p, hp, rfl⟩) (one_mem _), c2⟩ ⟨m _ hw.1 (one_mem _), c1⟩
  have h1 : (1 : K) ∈ pullback F.space F.π w.R := subset_span ⟨w.R, hw.1, ⟨le_rfl, subset_rfl⟩, hw.2.1⟩
  obtain ⟨-, n, hn⟩ := hJ.2.2 _ hw.1 h1
  replace hn : (1 : K) ∈ spanIn w.R (J w.R) := by rw [one_pow] at hn; exact hn
  rw [isCoherentIdeal_spanIn_eq_of_isCoveredByInvariantCharts F.grading_isCoveredByInvariantCharts hJ.1 hw.1, t4 w.R ⟨p, hp, e.symm⟩] at hn
  by_contra h
  push Not at h
  have := (toFun_le_of_mem_span c1 (t2.trans Aw) le_rfl (fun f hf => by
    have : w.v f = 0 := le_antisymm (h f (t4 R hA ▸ subset_span hf)) (w.nonneg f)
    exact le_of_eq (if_pos this)) 1 hn).2
  rw [(trivialWithSupport w).one] at this
  norm_num at this
end Foliation.Curves.GlobalStep
