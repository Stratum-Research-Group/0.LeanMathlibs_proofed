import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformComparison
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_le_of_comap (h : R ≤ C) (Q : Ideal C) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))
    (hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G ≤ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G ≤ Q := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
  intro x hx
  have hm : (⟨x, hGR hx⟩ : R) ∈ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) := hle (Ideal.subset_span hx)
  exact hm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_strictTransformSet_le_iff (h : R ≤ C) (Q : Ideal C) [Q.IsPrime] (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C)
    (hzQ : (⟨single n c, hzC⟩ : C) ∉ Q) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G) ≤ Q ↔ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G ≤ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) := by
  constructor
  · intro hle
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
    intro x hx
    have h1 : (⟨x, h (hGR hx)⟩ : C) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G) :=
      Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.subset_strictTransformSet (fun z hz => h (hGR hz)) hx)
    exact hle h1
  · intro hle
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
    rintro x ⟨hxC, N, y, hy, hxy⟩
    have hyC : y ∈ C := by rw [← hxy]; exact Subalgebra.mul_mem _ hxC (Subalgebra.pow_mem _ hzC _)
    have hyQ : (⟨y, hyC⟩ : C) ∈ Q := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_le_of_comap h Q hGR hle ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet G _).mp hy)
    have e : (⟨y, hyC⟩ : C) = x * (⟨single n c, hzC⟩ : C) ^ N := Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact hxy.symm)
    rw [e] at hyQ
    rcases Ideal.IsPrime.mem_or_mem inferInstance hyQ with h' | h'
    · exact h'
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance N h') hzQ

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_idealOfSet_strictTransformSet (h : R ≤ C) (Q : Ideal C) [Q.IsPrime] (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C)
    (hzQ : (⟨single n c, hzC⟩ : C) ∉ Q) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G)).map (algebraMap C (Localization.AtPrime Q)) =
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G).map (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h))))).map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) := by
  rw [Ideal.map_map]
  have hcomp : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q).comp (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)))) =
      (algebraMap C (Localization.AtPrime Q)).comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) := RingHom.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap h Q)
  rw [hcomp, ← Ideal.map_map]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
    rintro x ⟨hxC, N, y, hy, hxy⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hyC : y ∈ C := by rw [← hxy]; exact Subalgebra.mul_mem _ x.2 (Subalgebra.pow_mem _ hzC _)
    have hy' : (⟨y, hyC⟩ : C) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet G _).mp hy
    have hGmap : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G ≤ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G).map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)) := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
      intro z hz
      exact Ideal.mem_map_of_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) (Ideal.subset_span hz : (⟨z, hGR hz⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)
    have h1 : algebraMap C (Localization.AtPrime Q) ⟨y, hyC⟩ ∈
        ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G).map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)).map (algebraMap C (Localization.AtPrime Q)) :=
      Ideal.mem_map_of_mem _ (hGmap hy')
    have hzu : IsUnit (algebraMap C (Localization.AtPrime Q) ⟨single n c, hzC⟩) :=
      IsLocalization.map_units (Localization.AtPrime Q) (⟨_, hzQ⟩ : Q.primeCompl)
    have e : (⟨y, hyC⟩ : C) = x * (⟨single n c, hzC⟩ : C) ^ N := Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact hxy.symm)
    rw [e, map_mul, map_pow] at h1
    obtain ⟨w, hw⟩ := (hzu.pow N).exists_right_inv
    have hx : algebraMap C (Localization.AtPrime Q) x =
        algebraMap C (Localization.AtPrime Q) x * (algebraMap C (Localization.AtPrime Q) ⟨single n c, hzC⟩) ^ N * w := by
      rw [mul_assoc, hw, mul_one]
    rw [hx]; exact Ideal.mul_mem_right _ _ h1
  · apply Ideal.map_mono
    rw [Ideal.map_le_iff_le_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.subset_strictTransformSet (fun z hz => h (hGR hz)) hx)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformComparison
