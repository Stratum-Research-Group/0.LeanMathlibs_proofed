import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ComponentSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractionToZeroPart
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.OddIdealLocalGenerator
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GeneratorExistence
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_oddIdealLocalGenerator_of_not_le (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {P : Ideal R} [hPp : P.IsPrime] (hodd : ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P) :
    ∃ (z s : R) (n q : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q ∧ z ∉ P := by
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, v ∉ P := by
    by_contra hcon
    push Not at hcon
    exact hodd (Ideal.span_le.2 fun x hx => hcon x hx)
  obtain ⟨nv, hvn, hvo⟩ := hv
  refine ⟨v, v * v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(nv D)), nv, nv + nv + (-(nv D)) • mτ,
    ⟨hvn, hvo, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_mul_tauPower ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hvn hvn) _, ?_, ?_, ?_⟩, hvP⟩
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_smul_weightTwo_apply ht]; simp only [Pi.add_apply]; exact ⟨0, by ring⟩
  · intro h
    have : v * v * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(nv D)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (nv D) ∈ P := P.mul_mem_right _ h
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower] at this
    exact (hPp.mem_or_mem this).elim hvP hvP
  · intro b _
    rw [Ideal.mem_span_singleton']
    exact ⟨v * b * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(nv D)), by ring⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_common_notMem_mul_mem {A : Type*} [CommRing A] {P : Ideal A} [hPp : P.IsPrime] {J : Ideal A} (T : Finset A)
    (hT : ∀ t ∈ T, ∃ s ∉ P, s * t ∈ J) : ∃ s ∉ P, ∀ t ∈ T, s * t ∈ J := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun h => hPp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | insert a T ha ih =>
    obtain ⟨s, hs, hsT⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    obtain ⟨s', hs', hs'a⟩ := hT a (Finset.mem_insert_self a T)
    refine ⟨s * s', fun h => (hPp.mem_or_mem h).elim hs hs', fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · rw [mul_assoc]; exact J.mul_mem_left _ hs'a
    · rw [mul_right_comm]; exact J.mul_mem_right _ (hsT t ht)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_oddIdealLocalGenerator_of_le (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) [hN : IsNoetherianRing R] {P : Ideal R} [hPp : P.IsPrime]
    (hodd : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P) {z : R} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R)
    (hloc : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) z}) :
    ∃ (s : R) (n q : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q := by
  classical
  obtain ⟨n, hzn, hno⟩ := hz
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG)
  have hT' : ∀ t ∈ T, ∃ s ∉ P, s * t ∈ Ideal.span {z} := by
    intro t ht
    have h1 : algebraMap R (Localization.AtPrime P) t ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) :=
      Ideal.mem_map_of_mem _ (hT ▸ Ideal.subset_span ht)
    rw [hloc, ← Set.image_singleton, ← Ideal.map_span] at h1
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff P _ _).1 h1
  obtain ⟨s1, hs1, hs1T⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_common_notMem_mul_mem T hT'
  have hall : ∀ b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R, s1 * b ∈ Ideal.span {z} := by
    intro b hb
    rw [← hT] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hs1T x hx
    | zero => rw [mul_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  obtain ⟨q, hq⟩ : ∃ q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q s1 ∉ P := by
    by_contra hcon
    push Not at hcon
    exact hs1 (by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR s1]; exact Ideal.sum_mem _ fun q _ => hcon q)
  have hzh := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_span_singleton hR hzn
  have hall' : ∀ b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q s1 * b ∈ Ideal.span {z} := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hxm, hmo⟩ := hx
      have := hzh _ (hall x (Ideal.subset_span ⟨m, hxm, hmo⟩)) (q + m) (hR _ (s1 * x).2 _)
      have e : (⟨_, hR _ (s1 * x).2 (q + m)⟩ : R) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (q + m) (s1 * x) := rfl
      rw [e, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_of_isHomogeneousOfDegree hR _ _ hxm, add_sub_cancel_right] at this
      exact this
    | zero => rw [mul_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  have hqe : Even (q D) := by
    by_contra he
    exact hq (hodd (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component q _) (Int.not_even_iff_odd.1 he)))
  exact ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q s1, n, q, ⟨hzn, hno, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component q _, hqe, hq, hall'⟩⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GeneratorExistence
