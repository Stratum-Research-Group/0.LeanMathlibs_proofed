import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NonUnitsIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace PolynomialUpToMonomial

section
variable {Λ K L : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field L] [Algebra Λ L]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.IsPolynomialUpToMonomial (ι : K →ₐ[Λ] L) (A : Subalgebra Λ K) {σ : Type} (y : σ → L) (U : Set σ) (f : L) : Prop :=
  ∃ (H : MvPolynomial σ A) (d : σ →₀ ℕ), (∀ s ∈ d.support, s ∈ U) ∧
    f * d.prod (fun s n => y s ^ n) = MvPolynomial.eval₂ (ι.toRingHom.comp A.val.toRingHom) y H

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.isPolynomialUpToMonomial_of_mem_adjoin (ι : K →ₐ[Λ] L) (A : Subalgebra Λ K) {σ : Type} (y : σ → L) (U : Set σ) (T : Set L)
    (hT : ∀ t ∈ T, IsPolynomialUpToMonomial ι A y U t) : ∀ f ∈ Algebra.adjoin Λ T, IsPolynomialUpToMonomial ι A y U f := by
  classical
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap Λ A c), 0, by simp, ?_⟩
    simp [MvPolynomial.eval₂_C]
  | add x w _ _ hx hw =>
    obtain ⟨H, d, hd, e⟩ := hx
    obtain ⟨G, d', hd', e'⟩ := hw
    refine ⟨H * MvPolynomial.monomial d' 1 + G * MvPolynomial.monomial d 1, d + d', ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
      · exact hd s h
      · exact hd' s h
    · rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_monomial, map_one, one_mul]
      rw [← e, ← e']
      ring
  | mul x w _ _ hx hw =>
    obtain ⟨H, d, hd, e⟩ := hx
    obtain ⟨G, d', hd', e'⟩ := hw
    refine ⟨H * G, d + d', ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
      · exact hd s h
      · exact hd' s h
    · rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rw [MvPolynomial.eval₂_mul, ← e, ← e']
      ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.isUnitIn_one {R : Subalgebra Λ L} : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.isUnitIn_pow {R : Subalgebra Λ L} {x : L} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one
  | succ n ih => rw [pow_succ]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_mul ih hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.zero_mem_nonUnitsIn {R : Subalgebra Λ L} : (0 : L) ∈ nonUnitsIn R := ⟨zero_mem _, fun h => h.2.1 rfl⟩

end
end PolynomialUpToMonomial

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.existsLocalizingPolyPresentation (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    ExistsLocalizingPolyPresentation Vp Λ kb := by
  classical
  intro red mt t KV _ _ _ j F FV V TD ek CD _ z hz R hR hzR hnon
  have hlam0 : ∀ i (hi : i ∈ CD.P.I), IsUnitIn CD.D.R ((CD.P.lam i : CD.D.R) : TD.Kh) := fun i hi =>
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_iff_isUnit (CD.P.lam i)).2 (CD.P.hlam i hi).1
  have hX0 : ∀ i (hi : i ∉ CD.P.I), IsUnitIn CD.D.R (TD.coord i) := fun i hi => by
    obtain ⟨x, hx, hu⟩ := CD.P.unitX i hi
    rw [← hx]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_iff_isUnit x).2 hu
  have hB : CD.P.h₀ ∈ CD.P.B₀ := CD.P.h₀B
  rw [CD.P.hB₀] at hB
  obtain ⟨H', d, hd, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.isPolynomialUpToMonomial_of_mem_adjoin TD.ι CD.zc.A (freeFiberCoordValue CD) (unitCoords CD) _ (by
    rintro t ((((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩)) | ⟨k, rfl⟩)
    · exact ⟨MvPolynomial.C a, 0, by simp, by simp⟩
    · exact ⟨MvPolynomial.X (Sum.inl ⟨i, hi⟩), 0, by simp, by simp [freeFiberCoordValue]⟩
    · refine ⟨1, Finsupp.single (Sum.inl ⟨i, hi⟩) 1, ?_, ?_⟩
      · intro s hs
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hs)]
        exact fun k => Sum.inl_ne_inr
      · rw [Finsupp.prod_single_index (by simp), pow_one, MvPolynomial.eval₂_one]
        simp only [freeFiberCoordValue, Sum.elim_inl]
        exact inv_mul_cancel₀ (hlam0 i hi).2.1
    · exact ⟨MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩)), 0, by simp, by simp [freeFiberCoordValue]⟩
    · refine ⟨1, Finsupp.single (Sum.inr (Sum.inl ⟨i, hi⟩)) 1, ?_, ?_⟩
      · intro s hs
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hs)]
        exact fun k h => Sum.inl_ne_inr (Sum.inr_injective h)
      · rw [Finsupp.prod_single_index (by simp), pow_one, MvPolynomial.eval₂_one]
        simp only [freeFiberCoordValue, Sum.elim_inl, Sum.elim_inr]
        exact inv_mul_cancel₀ (hX0 i hi).2.1
    · exact ⟨MvPolynomial.X (Sum.inr (Sum.inr k)), 0, by simp, by simp [freeFiberCoordValue]⟩) CD.P.h₀ hB
  have heq : CD.P.h₀ * (∏ s ∈ d.support, freeFiberCoordValue CD s ^ d s) =
      MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) (MvPolynomial.map CD.zc.A.val.toRingHom H') := by
    rw [MvPolynomial.eval₂_map]; exact he
  refine ⟨MvPolynomial.map CD.zc.A.val.toRingHom H', d, fun d' => ?_, ?_, hd, heq⟩
  · rw [MvPolynomial.coeff_map]; exact (H'.coeff d').2
  by_contra hno
  push Not at hno
  obtain ⟨q, hq, rfl⟩ := hR
  have hDR : CD.D.R ≤ localizationAt CD.D.R q := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec ⟨q, hq, rfl⟩
  have hy : ∀ s, freeFiberCoordValue CD s ∈ CD.D.R := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | k)
    · simp only [freeFiberCoordValue, Sum.elim_inl]; exact (CD.P.lam i).2
    · simp only [freeFiberCoordValue, Sum.elim_inl, Sum.elim_inr]; exact (hX0 i hi).1
    · simp only [freeFiberCoordValue, Sum.elim_inr]; exact (CD.P.phi k).2
  have hUy : ∀ s ∈ unitCoords CD, IsUnitIn CD.D.R (freeFiberCoordValue CD s) := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | k) hs
    · simp only [freeFiberCoordValue, Sum.elim_inl]; exact hlam0 i hi
    · simp only [freeFiberCoordValue, Sum.elim_inl, Sum.elim_inr]; exact hX0 i hi
    · exact absurd rfl (hs k)
  have hprod : IsUnitIn (localizationAt CD.D.R q) (∏ s ∈ d.support, freeFiberCoordValue CD s ^ d s) :=
    Finset.prod_induction _ (IsUnitIn (localizationAt CD.D.R q)) (fun _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_mul) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.isUnitIn_one
      (fun s hs => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.isUnitIn_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_of_le hDR (hUy s (hd s hs))) _)
  have hh0 : IsUnitIn CD.D.R CD.P.h₀ := by
    have h1 : CD.P.h₀ ∈ CD.D.R := by
      rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inl CD.P.h₀B)
    have h2 : CD.P.h₀⁻¹ ∈ CD.D.R := by
      rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inr rfl)
    exact ⟨h1, CD.P.h₀ne, h2⟩
  have hU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_of_le hDR hh0) hprod
  rw [heq] at hU
  have hN : MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) (MvPolynomial.map CD.zc.A.val.toRingHom H') ∈
      nonUnitsIn (localizationAt CD.D.R q) := by
    rw [MvPolynomial.eval₂_eq]
    refine Finset.sum_induction _ (· ∈ nonUnitsIn (localizationAt CD.D.R q))
      (fun a b ha hb => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.add_mem_nonUnitsIn hq ha hb) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.PolynomialUpToMonomial.zero_mem_nonUnitsIn (fun d' _ => ?_)
    have hc : (MvPolynomial.map CD.zc.A.val.toRingHom H').coeff d' ∈ nonUnitsIn z :=
      ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hz (by rw [MvPolynomial.coeff_map]; exact (H'.coeff d').2), hno d'⟩
    rw [mul_comm]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.mul_mem_nonUnitsIn hq (prod_mem fun s _ => pow_mem (hDR (hy s)) _) (hnon _ hc)
  exact hN.2 hU

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
