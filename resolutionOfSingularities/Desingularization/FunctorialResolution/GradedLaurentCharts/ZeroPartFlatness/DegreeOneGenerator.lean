import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.LocalFlatness
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.DegreeOneGenerator
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.exists_local_generator_degreeOne (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ)
    (hyp : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P →
      ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) z})
    (𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) [h𝔭 : 𝔭.IsPrime] :
    ∃ m0 : R, ∀ (f : R) (φ : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) φ → φ D = 1 →
      ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * m0 := by
  classical
  have h0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded (D := D) hR
  have hq : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal h0 𝔭).IsPrime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime h0 h𝔭
  have hex := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_prime_comap_eq hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal h0 𝔭) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal h0 𝔭)
  refine hex.elim fun P hP => ?_
  have hPp : P.IsPrime := hP.1
  have hPh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P := hP.2.1
  have hPc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal h0 𝔭 := hP.2.2
  have key1 : ∀ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (m : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a ∉ P → a ∉ 𝔭 := by
    intro a m hm hn ha
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal h0 hm ha
    rw [← hPc] at h1
    exact hn h1
  by_cases hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P
  · have hz := hyp P hPh hI
    refine hz.elim fun z hz' => ?_
    have hzO : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := hz'.1
    refine hzO.elim fun nz hnz => ?_
    refine ⟨z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(nz D / 2)), fun f φ hf hφ => ?_⟩
    have hfm : algebraMap R (Localization.AtPrime P) f ∈
        Ideal.span {algebraMap R (Localization.AtPrime P) z} := by
      rw [← hz'.2]
      exact Ideal.mem_map_of_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous f hf (by rw [hφ]; exact odd_one))
    have hc := Ideal.mem_span_singleton'.1 hfm
    refine hc.elim fun c hc => ?_
    have hgs := IsLocalization.mk'_surjective P.primeCompl c
    refine hgs.elim fun gs hgs => ?_
    have heq : (gs.2 : R) * f = gs.1 * z := by
      apply IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)
      rw [map_mul, map_mul, ← hc, ← hgs, ← mul_assoc, mul_comm (algebraMap _ _ _), IsLocalization.mk'_spec]
    have hs : (gs.2 : R) ∉ P := gs.2.2
    have hsμ : ∃ μ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR μ (gs.2 : R) ∉ P := by
      by_contra hc'
      push Not at hc'
      exact hs ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_iff_subalgebraComponent_mem hR hPh _).2 hc')
    refine hsμ.elim fun μ hμ => ?_
    have hμe : Even (μ D) := by
      by_contra hne
      exact hμ (hI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component μ _) (Int.not_even_iff_odd.1 hne)))
    have hcomp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR μ (gs.2 : R) * f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (μ + φ - nz) gs.1 * z := by
      apply Subtype.ext
      have e1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous (μ + φ) ((gs.2 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) hf
      have e2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous (μ + φ) ((gs.1 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) hnz.1
      rw [add_sub_cancel_right] at e1
      have e3 := congrArg (fun w : R => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component (μ + φ) (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) heq
      simp only [Subalgebra.coe_mul] at e3
      rw [e1, e2] at e3
      exact e3
    have hge : Even ((μ + φ - nz) D) := by
      simp only [Pi.add_apply, Pi.sub_apply]
      obtain ⟨i, hi⟩ := hμe
      obtain ⟨j, hj⟩ := hnz.2
      exact ⟨i - j, by rw [hφ, hj, hi]; ring⟩
    have hμh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR μ (gs.2 : R) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) μ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component μ _
    have hgh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (μ + φ - nz) gs.1 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (μ + φ - nz) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component _ _
    refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR μ (gs.2 : R)) hμh hμe,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (μ + φ - nz) gs.1) hgh hge, ?_, ?_⟩
    · refine key1 _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_normalizeToZeroPart ht _ _ _) fun hm => hμ ?_
      rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR μ (gs.2 : R)) hμh hμe]
      exact P.mul_mem_right _ hm
    · have hexp : -(μ D / 2) = -((μ + φ - nz) D / 2) + -(nz D / 2) := by
        simp only [Pi.add_apply, Pi.sub_apply]
        obtain ⟨i, hi⟩ := hμe
        obtain ⟨j, hj⟩ := hnz.2
        rw [hφ, hj, hi]; omega
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, mul_right_comm, hcomp, hexp, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower_mul]; ring
  · have hx : ∃ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, x ∉ P := by
      by_contra hc
      push Not at hc
      exact hI (Ideal.span_le.2 hc)
    refine hx.elim fun x hx' => ?_
    have hxO : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := hx'.1
    refine hxO.elim fun nx hnx => ?_
    refine ⟨x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(nx D / 2)), fun f φ hf hφ => ?_⟩
    have hxe : Even ((nx + nx) D) := by simp only [Pi.add_apply]; exact ⟨nx D, rfl⟩
    have hfe : Even ((φ + nx) D) := by
      simp only [Pi.add_apply]; rw [hφ]; exact odd_one.add_odd hnx.2
    refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (x * x) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hnx.1 hnx.1) hxe, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (f * x) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hf hnx.1) hfe, ?_, ?_⟩
    · refine key1 _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_normalizeToZeroPart ht _ _ _) fun hm => hx'.2 ?_
      have h2 : x * x ∈ P := by
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower ht (x * x) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hnx.1 hnx.1) hxe]
        exact P.mul_mem_right _ hm
      rcases hPp.mem_or_mem h2 with h3 | h3 <;> exact h3
    · have hexp : -((nx + nx) D / 2) = -((φ + nx) D / 2) + -(nx D / 2) := by
        simp only [Pi.add_apply]
        obtain ⟨j, hj⟩ := hnx.2
        rw [hφ, hj]; omega
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, hexp, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower_mul]; ring

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.DegreeOneGenerator
