import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealStability
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorMapBall
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]

theorem gaussNorm_eq_fam_gaussNorm (u : SeminormPoint k K) (F : MvPowerSeries σ K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u F = BallFamilies.gaussNorm u.v F := rfl

theorem hasCoeffsIn_mul {z : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => z.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_add {z : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact z.add_mem (hF _) (hG _)

variable {z : Subalgebra k K} {u : SeminormPoint k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)

def IsBoundedMove (z : Subalgebra k K) (u : SeminormPoint k K) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (t : ℝ) (x : K) : Prop :=
  HasCoeffsIn (z : Set K) (τ x) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u (τ x) ≤ t

theorem gaussNorm_nonneg_of_hasCoeffsIn (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : 0 ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u F :=
  (FC.gauss.le_gaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hF).2.2

theorem gaussNorm_le_one_of_hasCoeffsIn (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u F ≤ 1 :=
  (FC.gauss.le_gaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hF).2.1

theorem isBoundedMove_one_of_hasCoeffsIn (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {x : K} (hx : HasCoeffsIn (z : Set K) (τ x)) : IsBoundedMove z u τ 1 x :=
  ⟨hx, gaussNorm_le_one_of_hasCoeffsIn FC hu hx⟩

theorem isBoundedMove_mono {t t' : ℝ} (h : t ≤ t') {x : K} (hx : IsBoundedMove z u τ t x) : IsBoundedMove z u τ t' x := ⟨hx.1, hx.2.trans h⟩

theorem isBoundedMove_mul (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {t t' : ℝ} {x y : K} (hx : IsBoundedMove z u τ t x)
    (hy : IsBoundedMove z u τ t' y) : IsBoundedMove z u τ (t * t') (x * y) := by
  refine ⟨by rw [map_mul]; exact hasCoeffsIn_mul hx.1 hy.1, ?_⟩
  rw [map_mul, gaussNorm_eq_fam_gaussNorm, (FC.gauss.gs_mul hN (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hx.1 hy.1).1, ← gaussNorm_eq_fam_gaussNorm, ← gaussNorm_eq_fam_gaussNorm]
  exact mul_le_mul hx.2 hy.2 (gaussNorm_nonneg_of_hasCoeffsIn FC hu hy.1) ((gaussNorm_nonneg_of_hasCoeffsIn FC hu hx.1).trans hx.2)

theorem isBoundedMove_add (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {t : ℝ} {x y : K} (hx : IsBoundedMove z u τ t x)
    (hy : IsBoundedMove z u τ t y) : IsBoundedMove z u τ t (x + y) := by
  refine ⟨by rw [map_add]; exact hasCoeffsIn_add hx.1 hy.1, ?_⟩
  rw [map_add, gaussNorm_eq_fam_gaussNorm]
  exact (FC.gauss.gs_mul hN (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hu) hx.1 hy.1).2.trans (max_le hx.2 hy.2)

theorem isBoundedMove_zero (FC : FamilyHypotheses k) (hu : u.HasCenterOn z) {t : ℝ} (ht : 0 ≤ t) : IsBoundedMove z u τ t 0 := by
  have h0 : HasCoeffsIn (z : Set K) (τ 0) := by
    rw [map_zero]
    intro d
    simp
  refine ⟨h0, ?_⟩
  have : u.v 0 = 0 := (u.supp 0 u.R.zero_mem).2 (fun h => h.2.1 rfl)
  rw [map_zero]
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  simp only [map_zero, this, ciSup_const]
  exact ht

theorem isBoundedMove_of_mem_spanIn (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {t : ℝ} (ht : 0 ≤ t) {S : Set K} (hS : ∀ x ∈ S, IsBoundedMove z u τ t x) :
    ∀ f ∈ spanIn R₀ S, IsBoundedMove z u τ t f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact isBoundedMove_zero τ FC hu ht
  | add x y _ _ hx hy => exact isBoundedMove_add τ FC hN hu hx hy
  | smul r x _ hx =>
    rw [smul_eq_coe_mul]
    have := isBoundedMove_mul τ FC hN hu (isBoundedMove_one_of_hasCoeffsIn τ FC hu (hR₀ r r.2)) hx
    rwa [one_mul] at this
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ballTranslationProperties (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : BallFamilies.BallTranslationProperties k :=
  BallFamilies.ballProperties_of_taylorMap_logChart k L.taylorPt L.sepBasis L.monoForm L.chartTaylor L.chartGood L.base FC.keep FC.hSeriesHomExtension

theorem exists_logTaylor_of_isBallPresentation (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (i : K →ₐ[k] K') (π : IdealSheaf k K) {y : Subalgebra k K}
    (hy : BirationalSubalgebras.IsPoint y) {T : K'} {p : LocalPresentation k K'} (hp : IsBallPresentation i π y ![T] T p) :
    ∃ (c : LogCoordinates y (π y)) (τ₀ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
      (e : Fin p.N ≃ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)),
      (∀ f, constantCoeff (τ₀ f) = f) ∧ IsLogTaylorTranslation c 1 τ₀ ∧ (∀ f ∈ y, HasCoeffsIn (y : Set K) (τ₀ f)) ∧
      ∀ f d, coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have BF := ballTranslationProperties L FC
  obtain ⟨c, e, hball⟩ := (BF.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hτ0, hτT, hkeep⟩ := (L.taylorPt K π y hy c).1 1
  have htr : BallFamilies.Translates τ₀ (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordFlags c.r c.c c.d) X 1 := by
    intro a
    rcases a with a | a | a
    · simp [BallFamilies.logCoords, BallFamilies.logCoordFlags, hτT.1 a]
    · simp [BallFamilies.logCoords, BallFamilies.logCoordFlags, hτT.2.1 a]
    · simp [BallFamilies.logCoords, BallFamilies.logCoordFlags, hτT.2.2 a]
  have hsep : BallFamilies.GeneratesOverPthPowers k (BallFamilies.logCoords c.e c.y c.W) :=
    Desingularization.LogResolution.FFiniteRings.PDegree.isPGenerating_top_of_pBasis c.dim.1 _ (L.sepBasis K π y hy c).2
  refine ⟨c, τ₀, e, hτ0, hτT, hkeep (Subalgebra.one_mem _), fun f d => ?_⟩
  exact BF.coef i T (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordFlags c.r c.c c.d) τ₀ p e hτ0 htr hsep hball f d
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
