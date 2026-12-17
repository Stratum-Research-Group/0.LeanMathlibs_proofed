import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.UnitDenominatorFractions
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K')

theorem preserves_adjoin_image_union_of_preserves (hSA : PowerSeriesMapProperties k) (hK : PreservationProperties k) {σ υ : Type} [Finite σ] {R : Subalgebra k K} {q₀ : PowerSeriesHom k K σ}
    (hq0 : Preserves q₀ (R : Set K)) {p : K} (hps : IsUnitMultiple (R : Set K) q₀ p) (v : υ → K') (N : υ → ℕ)
    (hv0 : ∀ a, v a ≠ 0) (q : PowerSeriesHom k K' (σ ⊕ υ)) (hqi : ∀ f, q (i f) = renameInlMap i σ υ (q₀ f))
    (hqv : ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a))) :
    Preserves q (Algebra.adjoin k (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) : Set K') := by
  set B' := Algebra.adjoin k (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))
  have hsub : (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) ⊆ B' :=
    Algebra.subset_adjoin
  have hiR : ∀ g ∈ R, i g ∈ B' := fun g hg => hsub (Or.inl ⟨g, hg, rfl⟩)
  have h1X : ∀ a, HasCoeffsIn (B' : Set K') (1 + X (Sum.inr a) : MvPowerSeries (σ ⊕ υ) K') :=
    fun a => BallPushProperties.hasCoeffsIn_add (hasCoeffsIn_one B') (BallPushProperties.hasCoeffsIn_X B' _)
  intro f hf
  refine hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) q (B := B') ?_ f hf
  rintro _ (⟨g, hg, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [hqi]
    exact hasCoeffsIn_mapInl i hSA hiR (hq0 g hg)
  · rw [hqv]
    exact hasCoeffsIn_mul (hasCoeffsIn_C_of_mem (hsub (Or.inr (Or.inl ⟨a, rfl⟩)))) (h1X a)
  · dsimp only
    have hcc : constantCoeff (1 + X (Sum.inr a) : MvPowerSeries (σ ⊕ υ) K') = 1 := by simp
    obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv (R := B') (h1X a) (by rw [hcc]; exact BallPushProperties.isUnitIn_one B')
    obtain ⟨u, hu, -, he⟩ := isUnitMultiple_map_of_eq_renameInlMap i hSA hiR hps (hqi p)
    have hinvq : q ((v a)⁻¹) = C ((v a)⁻¹) * (1 + X (Sum.inr a))⁻¹ := by
      have e1 : q ((v a)⁻¹) * q (v a) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hv0 a), map_one]
      have e2 : q (v a) * (C ((v a)⁻¹) * (1 + X (Sum.inr a))⁻¹) = 1 := by
        rw [hqv]
        calc C (v a) * (1 + X (Sum.inr a)) * (C (v a)⁻¹ * (1 + X (Sum.inr a))⁻¹)
            = C (v a * (v a)⁻¹) * ((1 + X (Sum.inr a)) * (1 + X (Sum.inr a))⁻¹) := by
              rw [map_mul]; ring
          _ = 1 := by rw [mul_inv_cancel₀ (hv0 a), map_one, hmul, one_mul]
      exact left_inv_eq_right_inv e1 e2
    rw [div_eq_mul_inv, map_mul, map_pow, he, hinvq]
    have e3 : (C (i p) * u) ^ N a * (C (v a)⁻¹ * (1 + X (Sum.inr a))⁻¹) =
        C (i p ^ N a / v a) * (u ^ N a * (1 + X (Sum.inr a))⁻¹) := by
      rw [div_eq_mul_inv, map_mul, map_pow, mul_pow]; ring
    rw [e3]
    exact hasCoeffsIn_mul (hasCoeffsIn_C_of_mem (hsub (Or.inr (Or.inr ⟨a, rfl⟩))))
      (hasCoeffsIn_mul (hasCoeffsIn_pow hu _) hinv)

theorem map_mem_radicalIn_map {R : Subalgebra k K} {S : Subalgebra k K'} (hRS : ∀ g ∈ R, i g ∈ S) {f m : K}
    (h : f ∈ radicalIn R {m}) : i f ∈ radicalIn S {i m} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 hn
  exact ⟨hRS f hf, n, mem_spanIn_singleton.2 ⟨i a, hRS a ha, by rw [← map_pow, e, map_mul]⟩⟩

theorem mem_radicalIn_of_mem_spanIn_singleton {R : Subalgebra k K} {f m m' : K} (h : f ∈ radicalIn R {m}) (hm : m ∈ spanIn R {m'}) :
    f ∈ radicalIn R {m'} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨b, hb, e'⟩ := mem_spanIn_singleton.1 hm
  exact ⟨hf, n, mem_spanIn_singleton.2 ⟨a * b, R.mul_mem ha hb, by rw [e, e']; ring⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
