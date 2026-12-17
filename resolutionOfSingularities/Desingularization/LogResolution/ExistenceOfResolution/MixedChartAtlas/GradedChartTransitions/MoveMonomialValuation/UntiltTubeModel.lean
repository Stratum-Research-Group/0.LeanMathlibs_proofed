import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.TiltPairEstimate
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.UntiltTubeModel
section
section
open NNReal

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.mem_untiltTube_model {l : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K l) {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hM : ∃ W, F.IsBlowupModel W ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace V W)
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K} (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube F V) : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube F F.X := by
  obtain ⟨hPX, hP1, ⟨R, hRV, hcR⟩, hlt⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_dominated_of_mem_normalizedBlowup (hVW.1 hRV)
  exact ⟨hPX, hP1, ⟨R₀, hR₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isCenterOf_of_dominates P hcR hd₀⟩, hlt⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.valuation_le_untiltIdealNorm (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {l : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K l) {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}
    (hM : ∃ W, F.IsBlowupModel W ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace V W) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) V) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K) P j τ) :
    (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm F.X F.π P := by
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.isCenterOf_localizationAt_normLtOneIdeal hC hL hd
  obtain ⟨R, hRc, hcR⟩ : ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
    refine ⟨_, ⟨_, ?_, rfl⟩, hc⟩
    infer_instance
  have hRV : R ∈ V := c.sub hRc
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_dominated_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isCenterOf_of_dominates P hcR hd₀
  have hbdd : BddAbove {t | ∃ R ∈ F.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R ∧ ∃ f ∈ F.π R, t = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact (hc₁.2 f (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.idealSheaf_subset F.var F.idl hR₁ hf)).1
  have hleX : ∀ R₁ ∈ F.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁ → ∀ f ∈ F.π R₁, P.seminorm f ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm F.X F.π P :=
    fun R₁ hR₁ hc₁ f hf => le_csSup hbdd ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have hb0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm F.X F.π P :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P _).trans (hleX R₀ hR₀ hc₀ _ (F.pπ R₀ hR₀))
  have hpullX : ∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R, P.seminorm f ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm F.X F.π P := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) ?_ hb0 ?_
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact hcR.1 (hd.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.idealSheaf_subset F.var F.idl hR₁ hf))
    · rintro t ⟨R₁, hR₁, hd, ht⟩
      exact hleX R₁ hR₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isCenterOf_of_dominates P hcR hd) t ht
  have hgmem : ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := by
    rw [c.pi R hRc]; exact Submodule.subset_span rfl
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.seminorm_presentation_eq_untiltNorm hL (∏ i, c.C.coord i ^ c.C.α i)
  obtain ⟨W, hW, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL.2.1
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  rw [e2, hmul, hTm, hunit _ hW, mul_one] at e1
  rw [← e1]
  exact hpullX _ hgmem

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.isChartLift_base {π' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'} {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {π₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {X₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π' V)
    (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π₀ X₀) (Φ : cB.S →+* c.S)
    (hΦ : ∀ sB, ((c.σ (Φ sB) : c.A) : K') = algebraMap K K' ((cB.σ sB : cB.A) : K))
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K'} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} {τB : Fin cB.n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K') P j τ) (hLB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp cB.C (j.comp Φ) τB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift cB (IsScalarTower.toAlgHom k K K') P (j.comp Φ) τB := by
  refine ⟨fun a ha => ?_, hLB, fun sB => ?_⟩
  · obtain ⟨sB, hsB⟩ := cB.surj ⟨a, ha⟩
    have e : (IsScalarTower.toAlgHom k K K') a = ((c.σ (Φ sB) : c.A) : K') := by
      rw [hΦ, hsB]; rfl
    rw [e]
    exact hL.1 _ (c.σ (Φ sB)).2
  · obtain ⟨h, he⟩ := hL.2.2 (Φ sB)
    have e : (IsScalarTower.toAlgHom k K K') ((cB.σ sB : cB.A) : K) = ((c.σ (Φ sB) : c.A) : K') := by
      rw [hΦ]; rfl
    have h' : (IsScalarTower.toAlgHom k K K') ((cB.σ sB : cB.A) : K) ∈ P.R := by rw [e]; exact h
    refine ⟨h', ?_⟩
    rw [RingHom.comp_apply, he]
    exact congrArg P.η (Subtype.ext e.symm)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.UntiltTubeModel
