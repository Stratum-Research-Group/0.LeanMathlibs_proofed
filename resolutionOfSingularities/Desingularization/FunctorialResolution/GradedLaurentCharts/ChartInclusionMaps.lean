import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformHomogeneity
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitMultipleSpan
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (h : R ≤ C) : R →+* C := (Subalgebra.inclusion h).toRingHom

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_val (h : R ≤ C) (x : R) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h x : C) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = x := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_injective (h : R ≤ C) : Function.Injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) :=
  fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_comap_chartInclusion (h : R ≤ C) (Q : Ideal C) (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)) := by
  intro f hf m hm
  have h' : (single m ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C := h hm
  have hmem := hQ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h f) hf m h'
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h ⟨_, hm⟩ = ⟨_, h'⟩ := Subtype.ext rfl
  rw [Ideal.mem_comap, e]
  exact hmem

variable (h : R ≤ C) (Q : Ideal C) [Q.IsPrime]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap : Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)) →+* Localization.AtPrime Q :=
  Localization.localRingHom _ Q (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h) rfl

instance _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_isLocalHom : IsLocalHom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) := Localization.isLocalHom_localRingHom _ _ _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap (x : R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q (algebraMap R _ x) = algebraMap C (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h x) :=
  Localization.localRingHom_to_map _ _ _ _ x

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)).primeCompl x
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap, Localization.localRingHom_mk'] at hx
  rw [IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨m, hm⟩, hm0⟩ := hx
  have hm0' : m = 0 ∨ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h a = 0 := mul_eq_zero.mp hm0
  have hmne : m ≠ 0 := fun h' => hm (h' ▸ Q.zero_mem)
  have ha : a = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_injective h (by simpa [hmne] using hm0')
  simp [ha]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.comap_chartLocalizationMap_maximalIdeal : (maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) =
    maximalIdeal (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h))) := by
  ext x
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff]
  exact ⟨fun h' hu => h' (hu.map _), fun h' hu => h' (IsLocalHom.map_nonunit _ hu)⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_surjective {c : K} {n : Fin r → ℤ} (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hden : ∀ x ∈ C, ∃ N : ℕ, x * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈ R)
    (hzQ : (⟨single n c, h hzR⟩ : C) ∉ Q) : Function.Surjective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q) := by
  have key : ∀ x : C, algebraMap C (Localization.AtPrime Q) x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q).range := by
    intro x
    obtain ⟨N, hN⟩ := hden x x.2
    have hgN : (⟨single n c, hzR⟩ : R) ^ N ∈ (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion h)).primeCompl := by
      apply Submonoid.pow_mem
      exact hzQ
    refine ⟨IsLocalization.mk' _ (⟨_, hN⟩ : R) ⟨_, hgN⟩, ?_⟩
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap, Localization.localRingHom_mk']
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
    congr 1
  intro u
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl u
  obtain ⟨a, ha⟩ := key x
  obtain ⟨b, hb⟩ := key s
  have hbu : IsUnit (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap h Q b) := hb ▸ IsLocalization.map_units _ s
  have hbu' : IsUnit b := IsLocalHom.map_nonunit _ hbu
  obtain ⟨b', hb'⟩ := hbu'.exists_right_inv
  refine ⟨a * b', ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← hb, ← ha, ← map_mul, mul_assoc, mul_comm b', hb', mul_one]

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
