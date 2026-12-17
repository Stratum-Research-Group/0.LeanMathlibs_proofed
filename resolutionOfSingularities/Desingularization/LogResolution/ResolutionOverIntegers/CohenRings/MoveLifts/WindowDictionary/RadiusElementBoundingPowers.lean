import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartRingDimensionBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartAxiomsAndMatchedTiltIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PartnersInClosedBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace LiftedIdealNormBounds

def ExtendedPowersBoundedOfRadiusElement (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ (Th : yy.tiltData.Kh),
    (∀ D ∈ yy.tiltData.T.ch, ∃ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback yy.FV.X yy.FV.π) yy.FV.X)
      (x : Fin D.n → D.R) (γ : Fin D.n → ℕ),
      IsHomogeneousZariskiChart yy.FV zc ∧ IsProductDoubleChartOver yy.FV yy.tiltData.T.F.G yy.tiltData.ι yy.tiltData.coord D zc ∧ 1 ≤ r₀ ∧
      (Nontrivial D.S → 4 * zc.n + 1 ≤ r₀) ∧
      (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧ (∀ l, D.C.α l = r₀ * γ l) ∧
      ∃ u : D.R, IsUnit u ∧ Th = (u : yy.tiltData.Kh) * ∏ l, ((x l : D.R) : yy.tiltData.Kh) ^ γ l) →
    ∀ (I : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → ∀ D : ℕ, 1 ≤ D →
      yy.tiltData.T.IdealNormLocallyConstantOfCompletedRadius yy.tiltData.ι Th yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D)

theorem existsRadiusElementBoundingPowers_of_extendedPowersBounded (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (hT : ExtendedPowersBoundedOfRadiusElement p Λ kb) : ExistsRadiusElementBoundingPowers p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy
  obtain ⟨-, -, hIΛ, -⟩ := chartAxioms_and_properties_of_hasWittBaseOver hstd.1
  have hstd' := hstd
  obtain ⟨-, -, -, -, -, -, -, hWin, hZc, -⟩ := hstd'
  obtain ⟨-, -, -, -, -, hIM, hTpow, -⟩ := hWin
  have hr₀ : 0 < r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h | h
    · exfalso
      subst h
      obtain ⟨R, hRV, h1⟩ := hZc.1
      obtain ⟨g, -, hg⟩ := hIM.2.2 R hRV
      apply h1
      rw [hTpow R hRV g hg, pow_zero]
      exact Submodule.subset_span rfl
    · exact h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h23, -, -, h26, -, h28, -⟩ :=
    yy.tiltData.clauses
  obtain ⟨γ, hαγ, -⟩ := h28 Tv r₀ hr₀ (by
    intro R hR
    have hRV : R ∈ V := (Set.ext_iff.1 yy.FV_X R).1 hR
    obtain ⟨g, -, hg⟩ := hIM.2.2 R hRV
    refine ⟨g, hg, ?_⟩
    rw [hIΛ.pull_self yy.FV.var yy.FV.idl hR, yy.FV_π]
    exact hTpow R hRV g hg)
  have hcl : ∀ D ∈ yy.tiltData.T.ch, ∃ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback yy.FV.X yy.FV.π) yy.FV.X)
      (x : Fin D.n → D.R) (γ' : Fin D.n → ℕ),
      IsHomogeneousZariskiChart yy.FV zc ∧ IsProductDoubleChartOver yy.FV yy.tiltData.T.F.G yy.tiltData.ι yy.tiltData.coord D zc ∧ 1 ≤ r₀ ∧
      (Nontrivial D.S → 4 * zc.n + 1 ≤ r₀) ∧
      (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧ (∀ l, D.C.α l = r₀ * γ' l) ∧
      ∃ u : D.R, IsUnit u ∧ (∏ i, yy.tiltData.coord i ^ γ i) = (u : yy.tiltData.Kh) * ∏ l, ((x l : D.R) : yy.tiltData.Kh) ^ γ' l := by
    intro D hD
    obtain ⟨zc, hHom, hPO⟩ := h26 D hD
    have hsub := UniformizerLocalization.embedding_mem_affineRing_of_isProductDoubleChartOver yy hPO
    obtain ⟨-, ⟨e, hxs, hXe⟩, -⟩ := h23 D hD
    have hPO' := hPO
    obtain ⟨I, J, μ, e₀, lam, phi, h₀, -, -, -, -, -, -, -, ⟨σ, Φ, h1, h2, h3, h4, h5⟩⟩ := hPO'
    have hxl : ∀ l, ∃ y : D.R, D.ι y = Ideal.Quotient.mk _ (D.C.coord l) ∧ (l ∈ D.C.xs → y = D.XR l) := by
      intro l
      by_cases hl : l ∈ D.C.xs
      · exact ⟨D.XR l, D.hX l hl, fun _ => rfl⟩
      · have : ∃ y : D.R, D.ι y = Ideal.Quotient.mk _ (D.C.coord l) := by
          rcases hσl : σ l with i | l' | i | k
          · exact absurd (h1 l i hσl).2 hl
          · refine ⟨⟨yy.tiltData.ι (zc.xA l'.1 : KV), hsub _ (zc.xA l'.1).2⟩, ?_⟩
            rw [h5 (zc.xA l'.1) _ (zc.C.coord l'.1) rfl (zc.hx l'.1), h2 l l' hσl]
          · exact ⟨lam i.1, h3 l i hσl⟩
          · exact ⟨phi k, h4 l k hσl⟩
        obtain ⟨y, hy⟩ := this
        exact ⟨y, hy, fun h => absurd h hl⟩
    choose x hx hxX using hxl
    have hxs' : ∀ l, l ∈ D.C.xs ↔ ∃ i, e i = l := fun l => by
      rw [hxs, Finset.mem_map]; simp
    let γ' : Fin D.n → ℕ := Function.extend e γ (fun _ => 0)
    have hγe : ∀ i, γ' (e i) = γ i := fun i => e.injective.extend_apply _ _ _
    have hγo : ∀ l, (¬ ∃ i, e i = l) → γ' l = 0 := fun l h => Function.extend_apply' _ _ _ h
    refine ⟨zc, x, γ', hHom, hPO, hr₀, fun hS => ?_, hx, ?_, 1, isUnit_one, ?_⟩
    · haveI := hS
      exact UniformizerLocalization.four_mul_dim_add_one_le_of_nontrivial_chartRing hRk hstd yy hD zc hsub
    · intro l
      by_cases h : ∃ i, e i = l
      · obtain ⟨i, rfl⟩ := h
        rw [hγe, (hXe i).2.2, hαγ i]
      · rw [hγo l h, D.C.α_zero l (fun hl => h ((hxs' l).1 hl)), mul_zero]
    · rw [OneMemClass.coe_one, one_mul]
      have hsub' : (Finset.univ.map e) ⊆ (Finset.univ : Finset (Fin D.n)) := Finset.subset_univ _
      rw [← Finset.prod_subset hsub' (fun l _ hl => by
        rw [hγo l (fun ⟨i, hi⟩ => hl (by rw [Finset.mem_map]; exact ⟨i, Finset.mem_univ _, hi⟩)), pow_zero]),
        Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hγe, hxX (e i) ((hxs' _).2 ⟨i, rfl⟩), (hXe i).1]
  exact ⟨_, hcl, hT O Vp red t KV F eqv V Tv r₀ om omD hstd yy _ hcl⟩

end LiftedIdealNormBounds

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
