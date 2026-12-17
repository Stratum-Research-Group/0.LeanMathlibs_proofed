import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupLocalParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SaturationIdeals
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_idealOfSet_eq_map_map (h : R ≤ C) (Q : Ideal C) [Q.IsPrime] {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G).map (algebraMap C (Localization.AtPrime Q)) =
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G).map (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h))))).map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) := by
  rw [Ideal.map_map]
  have hcomp : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q).comp (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)))) =
      (algebraMap C (Localization.AtPrime Q)).comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) := RingHom.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap h Q)
  rw [hcomp, ← Ideal.map_map]
  congr 1
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.map_span]
  congr 1
  ext x; constructor
  · intro hx; exact ⟨⟨x, hGR hx⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact hy

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.saturationIdeal {U : Type*} [CommRing U] (M : Ideal U) (z : U) : Ideal U where
  carrier := {u | ∃ N : ℕ, u * z ^ N ∈ M}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M', hM⟩
    refine ⟨N + M', ?_⟩
    rw [add_mul, pow_add]
    have e1 : a * (z ^ N * z ^ M') = (a * z ^ N) * z ^ M' := by ring
    have e2 : b * (z ^ N * z ^ M') = (b * z ^ M') * z ^ N := by ring
    rw [e1, e2]; exact M.add_mem (M.mul_mem_right _ hN) (M.mul_mem_right _ hM)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a b ⟨N, hN⟩
    exact ⟨N, by rw [smul_eq_mul, mul_assoc]; exact M.mul_mem_left _ hN⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_strictTransformSet_eq_saturation (Q : Ideal C) [Q.IsPrime] (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G)).map (algebraMap C (Localization.AtPrime Q)) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.saturationIdeal ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G).map (algebraMap C (Localization.AtPrime Q)))
        (algebraMap C (Localization.AtPrime Q) ⟨single n c, hzC⟩) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
    rintro x ⟨hxC, N, y, hy, hxy⟩
    have hyC : y ∈ C := by rw [← hxy]; exact Subalgebra.mul_mem _ x.2 (Subalgebra.pow_mem _ hzC _)
    refine ⟨N, ?_⟩
    have e : (⟨y, hyC⟩ : C) = x * (⟨single n c, hzC⟩ : C) ^ N := Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact hxy.symm)
    rw [← map_pow, ← map_mul, ← e]
    exact Ideal.mem_map_of_mem _ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet G _).mp hy)
  · rintro u ⟨N, hN⟩
    obtain ⟨⟨c0, s0⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl u
    have h1 : algebraMap C (Localization.AtPrime Q) (c0 * (⟨single n c, hzC⟩ : C) ^ N) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G).map (algebraMap C (Localization.AtPrime Q)) := by
      have := Ideal.mul_mem_right (algebraMap C (Localization.AtPrime Q) (s0 : C)) _ hN
      rw [mul_assoc, mul_comm _ (algebraMap C _ (s0 : C)), ← mul_assoc, IsLocalization.mk'_spec] at this
      rwa [map_mul, map_pow]
    obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ _).mp h1
    have hmem : ((s * c0 : C) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G := by
      refine ⟨(s * c0).2, N, _, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet G _).mpr hsx, ?_⟩
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; ring
    have h2 : algebraMap C (Localization.AtPrime Q) (s * c0) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G)).map (algebraMap C (Localization.AtPrime Q)) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span hmem)
    have e : IsLocalization.mk' (Localization.AtPrime Q) c0 s0 =
        algebraMap C (Localization.AtPrime Q) (s * c0) * IsLocalization.mk' (Localization.AtPrime Q) 1 (⟨s, hs⟩ * s0) := by
      rw [← IsLocalization.mk'_one (M := Q.primeCompl), ← IsLocalization.mk'_mul]
      rw [IsLocalization.mk'_eq_iff_eq]
      simp only [one_mul, mul_one, Submonoid.coe_mul]; ring_nf
    change IsLocalization.mk' (Localization.AtPrime Q) c0 s0 ∈ _
    rw [e]; exact Ideal.mul_mem_right _ _ h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.saturation_span_parameter_eq {U : Type*} [CommRing U] [IsLocalRing U] [IsNoetherianRing U] {p : ℕ} (w : Fin p → U)
    (hspan : Ideal.span (Set.range w) = maximalIdeal U) (hdim : ringKrullDim U = p) {a b : Fin p} (hab : a ≠ b) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.saturationIdeal (Ideal.span {w a}) (w b) = Ideal.span {w a} := by
  apply le_antisymm
  · rintro u ⟨N, hN⟩
    have hprime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.span_parameter_isPrime w hspan hdim a
    rcases hprime.mem_or_mem hN with h | h
    · exact h
    · exact absurd (hprime.mem_of_pow_mem N h) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.parameter_notMem_span_parameter w hspan hdim hab)
  · intro u hu; exact ⟨0, by simpa using hu⟩

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SaturationIdeals
