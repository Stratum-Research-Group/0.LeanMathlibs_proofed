import Desingularization.SemistableReduction.LocalDominatingModels.GaussNormBounds
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundIdealStability
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]

variable {z : Subalgebra k K} {u : Desingularization.LogRegularModels.SeminormPoint k K} (τ : K →ₐ[k] MvPowerSeries σ K)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_nonneg (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hu : u.HasCenter z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : 0 ≤ Desingularization.SemistableReduction.BallPresentations.gaussNorm u F :=
  (FC.gauss.le_gaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hu) hF).2.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_le_one (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hu : u.HasCenter z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : Desingularization.SemistableReduction.BallPresentations.gaussNorm u F ≤ 1 :=
  (FC.gauss.le_gaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hu) hF).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_one_of_hasCoeffsIn (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hu : u.HasCenter z) {x : K} (hx : HasCoeffsIn (z : Set K) (τ x)) : MapsIntoWithGaussNormLE z u τ 1 x :=
  ⟨hx, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_le_one FC hu hx⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mul (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hN : IsNoetherianRing z) (hu : u.HasCenter z) {t t' : ℝ} {x y : K} (hx : MapsIntoWithGaussNormLE z u τ t x)
    (hy : MapsIntoWithGaussNormLE z u τ t' y) : MapsIntoWithGaussNormLE z u τ (t * t') (x * y) := by
  refine ⟨by rw [map_mul]; exact hasCoeffsIn_mul hx.1 hy.1, ?_⟩
  rw [map_mul, gaussNorm_eq_gaussNorm_toFun, (FC.gauss.gs_mul hN (FC.gauss.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hu) hx.1 hy.1).1, ← gaussNorm_eq_gaussNorm_toFun, ← gaussNorm_eq_gaussNorm_toFun]
  exact mul_le_mul hx.2 hy.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_nonneg FC hu hy.1) ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.gaussNorm_nonneg FC hu hx.1).trans hx.2)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_add (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hN : IsNoetherianRing z) (hu : u.HasCenter z) {t : ℝ} {x y : K} (hx : MapsIntoWithGaussNormLE z u τ t x)
    (hy : MapsIntoWithGaussNormLE z u τ t y) : MapsIntoWithGaussNormLE z u τ t (x + y) := by
  refine ⟨by rw [map_add]; exact hasCoeffsIn_add hx.1 hy.1, ?_⟩
  rw [map_add, gaussNorm_eq_gaussNorm_toFun]
  exact (FC.gauss.gs_mul hN (FC.gauss.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hu) hx.1 hy.1).2.trans (max_le hx.2 hy.2)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_zero (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hu : u.HasCenter z) {t : ℝ} (ht : 0 ≤ t) : MapsIntoWithGaussNormLE z u τ t 0 := by
  have h0 : HasCoeffsIn (z : Set K) (τ 0) := by
    rw [map_zero]
    intro d
    simp
  refine ⟨h0, ?_⟩
  have hv : u.v 0 = 0 := (u.supp 0 u.R.zero_mem).2 (fun h => h.2.1 rfl)
  rw [map_zero]
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  simp only [map_zero, hv, ciSup_const]
  exact ht

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_of_mem_spanIn (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hN : IsNoetherianRing z) (hu : u.HasCenter z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {t : ℝ} (ht : 0 ≤ t) {S : Set K} (hS : ∀ x ∈ S, MapsIntoWithGaussNormLE z u τ t x) :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn R₀ S, MapsIntoWithGaussNormLE z u τ t f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_zero τ FC hu ht
  | add x y _ _ hx hy => exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_add τ FC hN hu hx hy
  | smul r x _ hx =>
    rw [smul_eq_coe_mul]
    have h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_mul τ FC hN hu (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mapsIntoWithGaussNormLE_one_of_hasCoeffsIn τ FC hu (hR₀ r r.2)) hx
    rwa [one_mul] at h
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.taylorBalls_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : BallFamilies.LogChartBallPresentationProperties k :=
  BallFamilies.taylorBall_of_logChartTaylor k L.taylorPt L.sepBasis L.monoForm L.chartTaylor L.chartGood L.base FC.keep FC.hDeformationExtension

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_logCoordinates_of_isBallPresentation (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (i : K →ₐ[k] K') (π : Desingularization.LogRegularModels.IdealSheaf k K) {y : Subalgebra k K}
    (hy : BirationalAlgebra.IsPoint y) {T : K'} {p : LocalPresentation k K'} (hp : IsBallPresentation i π y ![T] T p) :
    ∃ (c : Desingularization.LogRegularModels.LogCoordinates y (π y)) (τ₀ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
      (e : Fin p.N ≃ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)),
      (∀ f, constantCoeff (τ₀ f) = f) ∧ IsLogTranslation c 1 τ₀ ∧ (∀ f ∈ y, HasCoeffsIn (y : Set K) (τ₀ f)) ∧
      ∀ f d, coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have BF := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.taylorBalls_of_familyResults L FC
  obtain ⟨c, e, hball⟩ := (BF.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hτ0, hτT, hkeep⟩ := (L.taylorPt K π y hy c).1 1
  have htr : BallFamilies.TranslatesCoords τ₀ (BallFamilies.logChartCoords c.e c.y c.W) (BallFamilies.logChartFlags c.r c.c c.d) X 1 := by
    intro a
    rcases a with a | a | a
    · simp [BallFamilies.logChartCoords, BallFamilies.logChartFlags, hτT.1 a]
    · simp [BallFamilies.logChartCoords, BallFamilies.logChartFlags, hτT.2.1 a]
    · simp [BallFamilies.logChartCoords, BallFamilies.logChartFlags, hτT.2.2 a]
  have hsep : BallFamilies.IsSeparablyGenerated k (BallFamilies.logChartCoords c.e c.y c.W) := by
    unfold BallFamilies.IsSeparablyGenerated BallFamilies.logChartCoords
    intro f
    have hs := (L.sepBasis K π y hy c).2
    exact @Algebra.IsSeparable.isSeparable _ _ _ _ _ hs f
  refine ⟨c, τ₀, e, hτ0, hτT, hkeep (Subalgebra.one_mem _), fun f d => ?_⟩
  exact BF.coef i T (BallFamilies.logChartCoords c.e c.y c.W) (BallFamilies.logChartFlags c.r c.c c.d) τ₀ p e hτ0 htr hsep hball f d
end
end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
