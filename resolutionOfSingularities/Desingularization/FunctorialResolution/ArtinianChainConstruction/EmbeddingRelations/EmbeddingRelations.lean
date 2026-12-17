import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ElementRepresentations
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.FiniteGeneration
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.FractionRings
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartIsomorphisms
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesPowerMembership
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.EmbeddingRelations
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.exists_chart_representation (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hbB : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      ρ r = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∧
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (r : Localization.Away (c * c')) = x * Ring.inverse (c * c') ^ j := by
  obtain ⟨j, x, hint, hr⟩ := (_root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff _ hbB (r : Localization.Away (c * c'))).1 r.2
  have hx : x ∈ Q.piece (j, j) := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ j x).2 hint
  refine ⟨j, x, hx, hXX.2.1 j x hx r hr, ?_⟩
  rw [hr, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.awayLift_algebraMap_mul_invSelf_pow]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.chart_eq_of_cross_mul_eq (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    {j₀ j₁ : ℕ} {x₀ x₁ : K} (hx₀ : x₀ ∈ Q.piece (j₀, j₀)) (hx₁ : x₁ ∈ Q.piece (j₁, j₁)) {ν : ℕ × ℕ}
    {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν) (hB : IsUnit (c * c'))
    (h : x₀ * Ring.inverse (c * c') ^ j₀ * xb = x₁ * Ring.inverse (c * c') ^ j₁ * xa) :
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₀) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j₀ *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₁) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j₁ *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) := by
  set W := algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  set v := (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') : Q.Chart hc hc')
  have hW : W * v = 1 := IsLocalization.Away.mul_invSelf _
  have hvW : ∀ j : ℕ, v ^ j * W ^ j = 1 := fun j => by rw [← mul_pow, mul_comm v W, hW, one_pow]
  have hBi : (c * c') * Ring.inverse (c * c') = 1 := Ring.mul_inverse_cancel _ hB
  have hK : x₀ * xb * (c * c') ^ j₁ = x₁ * xa * (c * c') ^ j₀ := by
    have e := congrArg (· * (c * c') ^ (j₀ + j₁)) h
    have e1 : x₀ * Ring.inverse (c * c') ^ j₀ * xb * (c * c') ^ (j₀ + j₁) =
        x₀ * xb * (c * c') ^ j₁ * ((c * c') * Ring.inverse (c * c')) ^ j₀ := by ring
    have e2 : x₁ * Ring.inverse (c * c') ^ j₁ * xa * (c * c') ^ (j₀ + j₁) =
        x₁ * xa * (c * c') ^ j₀ * ((c * c') * Ring.inverse (c * c')) ^ j₁ := by ring
    rw [e1, e2, hBi, one_pow, one_pow, mul_one, mul_one] at e
    exact e
  have hS : Q.generator hx₀ * Q.generator hb * (Q.generator hc * Q.generator hc') ^ j₁ = Q.generator hx₁ * Q.generator ha * (Q.generator hc * Q.generator hc') ^ j₀ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, single_mul_single, single_pow]
    refine congrArg₂ _ ?_ hK
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hWu : IsUnit W := IsLocalization.Away.algebraMap_isUnit _
  refine (hWu.pow (j₀ + j₁)).mul_right_cancel ?_
  have eL : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₀) * v ^ j₀ * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) *
      W ^ (j₀ + j₁) = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₀ * Q.generator hb * (Q.generator hc * Q.generator hc') ^ j₁) *
        (v ^ j₀ * W ^ j₀) := by
    rw [map_mul, map_mul, map_pow]; ring
  have eR : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₁) * v ^ j₁ * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) *
      W ^ (j₀ + j₁) = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₁ * Q.generator ha * (Q.generator hc * Q.generator hc') ^ j₀) *
        (v ^ j₁ * W ^ j₁) := by
    rw [map_mul, map_mul, map_pow]; ring
  rw [eL, eR, hvW, hvW, hS]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.awayMap_mul_eq_of_lift_mul_eq (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (hbB : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hg : IsUnit (((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu).comp (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')).val.toRingHom) g))
    (y : Localization.Away g) (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν)
    (hy : IsLocalization.Away.lift g hg y * xb = xa) :
    Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))
        (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha)) := by
  have hl : ∀ r : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'),
      IsLocalization.Away.lift g hg (algebraMap _ (Localization.Away g) r) =
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (r : Localization.Away (c * c')) := fun r => IsLocalization.Away.lift_eq g hg r
  obtain ⟨⟨r₀, s₀⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) y
  change IsLocalization.Away.lift g hg (IsLocalization.mk' (Localization.Away g) r₀ s₀) * xb = xa at hy
  show Localization.awayMap ρ g (IsLocalization.mk' (Localization.Away g) r₀ s₀) * _ = _
  obtain ⟨j₀, x₀, hx₀, hρ₀, hι₀⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.exists_chart_representation Q 𝔈 IS hc hc' hQ hbB hu ρ hXX r₀
  obtain ⟨j₁, x₁, hx₁, hρ₁, hι₁⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.exists_chart_representation Q 𝔈 IS hc hc' hQ hbB hu ρ hXX (s₀ : _)
  have hspec := IsLocalization.mk'_spec (Localization.Away g) r₀ s₀
  have hψ := congrArg (IsLocalization.Away.lift g hg) hspec
  rw [map_mul, hl, hl] at hψ
  have hK : x₀ * Ring.inverse (c * c') ^ j₀ * xb = x₁ * Ring.inverse (c * c') ^ j₁ * xa := by
    rw [← hι₀, ← hι₁, ← hψ, ← hy]; ring
  have hCh : ρ r₀ * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) = ρ s₀ * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) := by
    rw [hρ₀, hρ₁]; exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.chart_eq_of_cross_mul_eq Q hc hc' hx₀ hx₁ ha hb hu hK
  have hL : Localization.awayMap ρ g (IsLocalization.mk' (Localization.Away g) r₀ s₀) *
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ s₀) =
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ r₀) := by
    rw [← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_algebraMap ρ g (s₀ : _), ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_algebraMap ρ g r₀, ← map_mul, hspec]
  obtain ⟨n, hn⟩ := s₀.2
  have hu' : IsUnit (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ s₀)) := by
    rw [← hn, map_pow, map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow n
  refine hu'.mul_right_cancel ?_
  calc _ = Localization.awayMap ρ g (IsLocalization.mk' (Localization.Away g) r₀ s₀) *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ s₀) *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) := by ring
    _ = _ := by
      rw [hL, ← map_mul, hCh, map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)))]
      exact mul_comm _ _

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.embedding_relation_localized_chart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelationOfLift.{u} := fun _ _ _ _ _ Q 𝔈 IS _ _ hc hc' hQ hbB hu ρ hXX g hg y ν xa xb ha hb hy =>
  _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.awayMap_mul_eq_of_lift_mul_eq Q 𝔈 IS hc hc' hQ hbB hu ρ hXX g hg y ν xa xb ha hb hy

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelations.EmbeddingRelations
