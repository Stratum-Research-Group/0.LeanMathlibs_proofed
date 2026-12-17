import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UnitTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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

namespace CenterIdeal
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (isUnitIn_mul isUnitIn_support_of_seminorm_ne_zero seminorm_mul seminorm_one)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → k}
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.centerIdeal (Q : UntiltPoint Vp k K t) {A : Subalgebra k K} (hA : A ≤ Q.R) : Ideal A :=
  RingHom.ker (Q.η.comp (Subalgebra.inclusion hA).toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.mem_centerIdeal_iff (Q : UntiltPoint Vp k K t) {A : Subalgebra k K} (hA : A ≤ Q.R) (a : A) :
    a ∈ centerIdeal Q hA ↔ ¬ IsUnitIn Q.R (a : K) := Q.ker ⟨a, hA a.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.centerIdeal_isPrime (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K t) {A : Subalgebra k K} (hA : A ≤ Q.R) :
    (centerIdeal Q hA).IsPrime := by
  have : IsDomain (UntiltRing Vp Q.ξ) := (hC Q.ξ Q.dist).2.1
  exact RingHom.ker_isPrime _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.localizationAt_centerIdeal_le (Q : UntiltPoint Vp k K t) {A : Subalgebra k K} (hA : A ≤ Q.R) : localizationAt A (centerIdeal Q hA) ≤ Q.R := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA hx
  · exact not_not.1 fun h => hb ((mem_centerIdeal_iff Q hA b).2 fun hu => h hu.2.2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.pow_mem_support_seminorm_eq_one (Q : UntiltPoint Vp k K t) {x : K} (hx : x ∈ Q.R) (h : Q.seminorm x = 1) (n : ℕ) :
    x ^ n ∈ Q.R ∧ Q.seminorm (x ^ n) = 1 := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨one_mem _, seminorm_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨mul_mem ih.1 hx, by rw [seminorm_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q ih.1 hx, ih.2, h, one_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.prod_mem_support_seminorm_eq_one {σ : Type*} (Q : UntiltPoint Vp k K t) (S : Finset σ) (f : σ → K)
    (h : ∀ i ∈ S, f i ∈ Q.R ∧ Q.seminorm (f i) = 1) : S.prod f ∈ Q.R ∧ Q.seminorm (S.prod f) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨one_mem _, seminorm_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q⟩
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_mem h1.1 h2.1, by rw [seminorm_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) Q h1.1 h2.1, h1.2, h2.2, one_mul]⟩
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.exists_common_denominator {σ : Type*} (A : Subalgebra k K) (q : Ideal A) (hq : q.IsPrime) (P : MvPolynomial σ K)
    (hP : ∀ d, P.coeff d ∈ localizationAt A q) : ∃ s : A, s ∉ q ∧ ∀ d, (s : K) * P.coeff d ∈ A := by
  classical
  have h : ∀ d, ∃ b : A, b ∉ q ∧ (b : K) * P.coeff d ∈ A := fun d => by
    obtain ⟨x, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hq).1 (hP d)
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact q.zero_mem)
    exact ⟨b, hb, by rw [e, mul_div_cancel₀ _ hb0]; exact x.2⟩
  choose den hden hmem using h
  refine ⟨∏ d ∈ P.support, den d, fun hm => ?_, fun d => ?_⟩
  · have := hq
    obtain ⟨d, -, hd⟩ := Ideal.IsPrime.prod_mem_iff.1 hm
    exact hden d hd
  · by_cases hd : d ∈ P.support
    · rw [← Finset.mul_prod_erase _ _ hd, Subalgebra.coe_mul, mul_comm ((den d : A) : K), mul_assoc]
      exact mul_mem (Subtype.prop _) (hmem d)
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero]; exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.CenterIdeal.mul_eval₂_mem {K₂ : Type u} [Field K₂] [Algebra k K₂] {σ : Type*} (ι : K →ₐ[k] K₂) (y : σ → K₂)
    (B : Subalgebra k K₂) (A : Subalgebra k K) (hA : ∀ a ∈ A, ι a ∈ B) (hy : ∀ i, y i ∈ B)
    (s : K) (P : MvPolynomial σ K) (hP : ∀ d, s * P.coeff d ∈ A) :
    ι s * MvPolynomial.eval₂ ι.toRingHom y P ∈ B := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun d _ => ?_
  rw [← mul_assoc]
  refine mul_mem ?_ (Subalgebra.prod_mem _ fun i _ => pow_mem (hy i) _)
  have := hA _ (hP d)
  simpa [map_mul] using this
end
end CenterIdeal

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (isUnitIn_mul isUnitIn_support_of_seminorm_ne_zero seminorm_mul)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.extensionSupportMemChartSpec (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : ExtensionSupportMemChartSpec Vp Λ kb := by
  intro red nt t KV _ _ _ j F FV V TD ek CD _hS P z _hz _hcz hPR H d₀ _hH hd₀ hh c hc Q' hres htilt hfr hv
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨_hξ, hRc, -⟩ := hres
  have hyR : ∀ s, freeFiberCoordValue CD s ∈ Q'.R := fun s => Exists.fst (htilt s)
  have hyv : ∀ s, Q'.seminorm (freeFiberCoordValue CD s) = Vp.v (c s) := fun s => PolydiscEvaluation.UnitTwist.seminorm_eq_of_isTiltAt Q' (htilt s)
  have hyU : ∀ s ∈ unitCoords CD, IsUnitIn Q'.R (freeFiberCoordValue CD s) := fun s hs =>
    isUnitIn_support_of_seminorm_ne_zero hC Q' (hyR s) (by rw [hyv s, hc s hs]; norm_num)
  have hP_le : CD.zc.A ≤ P.R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hPR
  have hιA : ∀ a ∈ CD.zc.A, TD.ι a ∈ Q'.R := fun a ha => by
    have h1 : a ∈ P.R := hP_le ha
    rw [hRc] at h1; exact h1
  have hB : CD.P.B₀ ≤ Q'.R := by
    rw [CD.P.hB₀, Algebra.adjoin_le_iff]
    rintro x (((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩)
    · exact hιA _ a.2
    · exact hyR (Sum.inl ⟨i, hi⟩)
    · exact (hyU (Sum.inl ⟨i, hi⟩) (by simp [unitCoords])).2.2
    · exact hyR (Sum.inr (Sum.inl ⟨i, hi⟩))
    · exact (hyU (Sum.inr (Sum.inl ⟨i, hi⟩)) (by simp [unitCoords])).2.2
    · exact hyR (Sum.inr (Sum.inr k))
  have hh0 : CD.P.h₀ ∈ Q'.R := hB CD.P.h₀B
  have hprod := CenterIdeal.prod_mem_support_seminorm_eq_one Q' d₀.support (fun s => freeFiberCoordValue CD s ^ d₀ s) (fun s hs =>
    CenterIdeal.pow_mem_support_seminorm_eq_one Q' (hyR s) (by rw [hyv s, hc s (hd₀ s hs)]; norm_num) _)
  have hv0 : Q'.seminorm CD.P.h₀ = 1 := by
    have e := congrArg Q'.seminorm hh
    rw [hv, seminorm_mul hC Q' hh0 hprod.1, hprod.2, mul_one] at e
    exact e
  have hh0U : IsUnitIn Q'.R CD.P.h₀ := isUnitIn_support_of_seminorm_ne_zero hC Q' hh0 (by rw [hv0]; norm_num)
  have hDR : CD.D.R ≤ Q'.R := by
    rw [CD.P.hR, Algebra.adjoin_le_iff]
    rintro x (hx | rfl)
    · exact hB hx
    · exact hh0U.2.2
  have hB0D : CD.P.B₀ ≤ CD.D.R := by
    rw [CD.P.hR]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hιD : ∀ a ∈ CD.zc.A, TD.ι a ∈ CD.D.R := fun a ha => hB0D (by
    rw [CD.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩))))
  have hyD : ∀ s, freeFiberCoordValue CD s ∈ CD.D.R := by
    rintro (i | i | k)
    · exact (CD.P.lam i.1).2
    · obtain ⟨x, hx, -⟩ := CD.P.unitX i.1 i.2
      show TD.coord i.1 ∈ CD.D.R
      rw [← hx]; exact x.2
    · exact (CD.P.phi k).2
  refine ⟨⟨CenterIdeal.centerIdeal Q' hDR, CenterIdeal.centerIdeal_isPrime hC Q' hDR,
    le_antisymm ?_ (CenterIdeal.localizationAt_centerIdeal_le Q' hDR)⟩, hv0⟩
  intro f hf
  obtain ⟨a, b, ha, hb, hbU, hfab⟩ := hfr f hf
  obtain ⟨q0, hq0, hPq⟩ := hPR
  obtain ⟨s1, hs1, hs1a⟩ := CenterIdeal.exists_common_denominator CD.zc.A q0 hq0 a (fun d => by rw [← hPq]; exact ha d)
  obtain ⟨s2, hs2, hs2b⟩ := CenterIdeal.exists_common_denominator CD.zc.A q0 hq0 b (fun d => by rw [← hPq]; exact hb d)
  have hs : s1 * s2 ∉ q0 := fun h => (hq0.mem_or_mem h).elim hs1 hs2
  have hsa : ∀ d, ((s1 * s2 : CD.zc.A) : KV) * a.coeff d ∈ CD.zc.A := fun d => by
    rw [Subalgebra.coe_mul, mul_comm (s1 : KV), mul_assoc]; exact mul_mem s2.2 (hs1a d)
  have hsb : ∀ d, ((s1 * s2 : CD.zc.A) : KV) * b.coeff d ∈ CD.zc.A := fun d => by
    rw [Subalgebra.coe_mul, mul_assoc]; exact mul_mem s1.2 (hs2b d)
  have hsU : IsUnitIn Q'.R (TD.ι ((s1 * s2 : CD.zc.A) : KV)) := by
    have hne : ((s1 * s2 : CD.zc.A) : KV) ≠ 0 := fun h =>
      hs (by rw [show s1 * s2 = 0 from Subtype.ext h]; exact zero_mem _)
    refine ⟨hιA _ (s1 * s2).2, (map_ne_zero _).2 hne, ?_⟩
    rw [← map_inv₀]
    have h1 : ((s1 * s2 : CD.zc.A) : KV)⁻¹ ∈ P.R := by
      rw [hPq]; exact Algebra.subset_adjoin (Or.inr ⟨_, hs, rfl⟩)
    rw [hRc] at h1; exact h1
  have hnum := CenterIdeal.mul_eval₂_mem TD.ι (freeFiberCoordValue CD) CD.D.R CD.zc.A hιD hyD _ a hsa
  have hden := CenterIdeal.mul_eval₂_mem TD.ι (freeFiberCoordValue CD) CD.D.R CD.zc.A hιD hyD _ b hsb
  have hdenU := isUnitIn_mul hsU hbU
  have hnq : (⟨_, hden⟩ : CD.D.R) ∉ CenterIdeal.centerIdeal Q' hDR := fun h =>
    (CenterIdeal.mem_centerIdeal_iff Q' hDR _).1 h hdenU
  have hfeq : f = (TD.ι ((s1 * s2 : CD.zc.A) : KV) * MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) a) /
      (TD.ι ((s1 * s2 : CD.zc.A) : KV) * MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) b) := by
    rw [eq_div_iff hdenU.2.1, ← hfab]; ring
  rw [hfeq, div_eq_mul_inv]
  exact mul_mem (Algebra.subset_adjoin (Or.inl hnum)) (Algebra.subset_adjoin (Or.inr ⟨_, hnq, rfl⟩))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
