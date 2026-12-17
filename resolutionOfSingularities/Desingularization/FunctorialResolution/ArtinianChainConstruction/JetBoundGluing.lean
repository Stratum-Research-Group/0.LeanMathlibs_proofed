import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentAfterLocalization
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.FunctorialResolution.ValuativeIdealBounds.LiftAndDescent
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.Spans
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBoundGluing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_bounds_attained_and_compatible_of_parts (hA : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBound.{u}) (hO : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSpansAgreeOnOverlaps.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBoundsAttainedAndCompatible.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu mn nnG hN hX
  exact ⟨hA k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu mn nnG hN hX,
    hO k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu mn nnG hN hX⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.bounded_valuation_spans_agree_of_overlap (hO : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartOverlapIsLocalization.{u}) (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizesOnOverlaps.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSpansAgreeOnOverlaps.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu mn nnG hN hX i l i' l'
  haveI : IsArtinianRing K := hR.1
  obtain ⟨h, hhX, hhz, hRe⟩ := hO A K IS mc cc hcu mn nnG hN i l i' l'
  obtain ⟨h', hhX', hhz', hRe'⟩ := hO A K IS mc cc hcu mn nnG hN i' l' i l
  have hRe'' : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') =
      _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') h' := by
    rw [Set.union_comm]; exact hRe'
  rw [_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.span_boundedValuationIdeal_localization S Ach J d hRe (hL k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu mn nnG hN hX i l h hhX hhz),
    _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.span_boundedValuationIdeal_localization S Ach J d hRe'' (hL k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu mn nnG hN hX i' l' h' hhX' hhz')]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.second_charts_attain_bound_of_local (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizes.{u}) (hA : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBoundLocally.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBound.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu mn nnG hN hX i l κ _ _ hκ P t P₀ hG hO
  haveI : IsArtinianRing K := hR.1
  obtain ⟨x, hx, hxn, hxu, g, hg, N, hN', i₀, y, hy, hle⟩ := hA k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu mn nnG hN hX i l κ hκ P t P₀ hG hO
  have hgs := hL k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu mn nnG hN hX i l x hx hxn hg
  obtain ⟨n, hn⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.exists_pow_mul_mem_span _ hx (IsArtinianRing.isUnit_of_mem_nonZeroDivisors hxn) _ hgs
  have hmem : x ^ (n + N) * g ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)
      (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) := by
    have e : x ^ (n + N) * g = (⟨x ^ N, pow_mem hx _⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) • (x ^ n * g) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show _ = x ^ N * (x ^ n * g)
      ring
    rw [e]; exact Submodule.smul_mem _ _ hn
  have hX' : x ^ (n + N) * g ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l := by
    have e : x ^ (n + N) * g = x ^ n * (x ^ N * g) := by ring
    rw [e]; exact mul_mem (pow_mem hx _) hN'
  refine ⟨i₀, y, hy, ⟨_, hX'⟩, ?_, ?_⟩
  · have h := (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_span_image_val_iff' _ _ hX').1 hmem
    rwa [Ideal.span_eq] at h
  · have e : (⟨x ^ (n + N) * g, hX'⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) =
        (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ^ n * ⟨x ^ N * g, hN'⟩ := by
      apply Subtype.ext
      show x ^ (n + N) * g = x ^ n * (x ^ N * g)
      ring
    rw [e, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.1 (hxu.pow n), one_mul]
    exact hle

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.lift_and_descent_bound_of_lift_of_descent (hLi : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcLiftsToCharts.{u}) (hDe : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetIdealDescendsToChartAlgebra.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LiftAndDescentBound.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn toR Tch κ _ _ hκ P t P₀ hG hO
  classical
  letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
  obtain ⟨η, hη⟩ := hLi k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn κ hκ P t P₀ hG hO
  obtain ⟨G, hGJ, hGs⟩ := hDe k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn
  refine ⟨η, hη, insert 0 G, ?_, ?_⟩
  · intro h hh'
    rcases Finset.mem_insert.1 hh' with rfl | hG'
    · refine ⟨zero_mem _, fun κ' _ _ _ P' t' P₀' _ _ i₁ y' _ => ?_⟩
      show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀' 0) ≤ _
      rw [map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact pow_nonneg (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.normOnSet_nonneg _ _) _
    · exact hGJ h hG'
  · intro φ hφ
    have hmem := hGs φ hφ
    clear hφ
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hG', hrel⟩ := hx
      refine ⟨h, Finset.mem_insert_of_mem hG', le_of_eq ?_⟩
      exact congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.eval_of_embeddingRelation _ P P₀ hO η.toRingHom hη h x hrel)
    | zero => exact ⟨0, Finset.mem_insert_self _ _, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨h₁, h₁G, hx'⟩ := hx
      obtain ⟨h₂, h₂G, hy'⟩ := hy
      rcases le_total (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h₁)) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h₂)) with h12 | h12
      · exact ⟨h₂, h₂G, (map_add η x y ▸ _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le (hx'.trans h12) hy')⟩
      · exact ⟨h₁, h₁G, (map_add η x y ▸ _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx' (hy'.trans h12))⟩
    | smul r x _ hx =>
      obtain ⟨h₁, h₁G, hx'⟩ := hx
      refine ⟨h₁, h₁G, ?_⟩
      rw [smul_eq_mul, map_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul]
      calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η r) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η x) ≤ 1 * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η x) := mul_le_mul_of_nonneg_right (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hx'

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.chart_algebra_attains_bound_of_arcs_regular (hF : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsRegularOverCharts.{u}) (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LiftAndDescentBound.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebraAttainsBound.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc
    hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn κ _ _ hκ P t P₀ hG hO
  letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
  obtain ⟨η, hη, G, hGJ, hGφ⟩ := hL k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn κ hκ P t P₀ hG hO
  have hT : η (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')) = t :=
    _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.eval_chartParameter hc hc' P hG.2.1 (η.toRingHom.comp (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)))) hη
  obtain ⟨i₀, y, hy, hnrm⟩ := (hF k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hD hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg).2 κ hκ η
    (by rw [hT]; exact hG.2.2.2.1) (by rw [hT]; exact hG.2.2.2.2) P hη
  rw [hT] at hy
  have h0 : (0 : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) ∈ _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d
      ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
      (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')) := by
    intro κ' _ _ _ η' _ _ P' _ i₁ y' _
    rw [map_zero, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero]; exact pow_nonneg (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.normOnSet_nonneg _ _) _
  obtain ⟨h₀, h₀G, -⟩ := hGφ 0 h0
  obtain ⟨hm, hmG, hmax⟩ := G.exists_max_image (fun h => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h)) ⟨h₀, h₀G⟩
  refine ⟨i₀, y, hy, hm, hGJ hm hmG, ?_⟩
  rw [← hnrm]
  unfold _root_.Desingularization.FunctorialResolution.setNorm
  refine csSup_le ⟨_, 0, h0, rfl⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨h, hG', hle⟩ := hGφ φ hφ
  exact hle.trans (hmax h hG')

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBoundGluing
