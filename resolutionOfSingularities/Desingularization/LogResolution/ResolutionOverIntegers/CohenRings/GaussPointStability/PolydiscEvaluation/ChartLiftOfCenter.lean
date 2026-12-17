import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CompletedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLift
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PolydiscDataExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence (pos_of_boundaryIdeal_eq_span)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_isChartLift_of_isCentredAt (hI : IdealSheafProperties k) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (hext : PointExtendsToCompletedChart k) (F₀ : EquivariantBoundaryVariety k K 0)
    (c : ZariskiChart p F₀.π F₀.X) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) (w : LocalSeminorm k K) (hwR : w.R = comapBase P.R)
    (hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f)) (hw : w ∈ F₀.tube F₀.X) (hlt : idealNorm F₀.X F₀.π w < 1)
    (R₀ : Subalgebra k K) (hR₀ : R₀ ∈ F₀.X) (hc : w.IsCentredAt R₀) (hc₀ : R₀ ∈ spec c.A) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ := by
  have hAR : ∀ a ∈ c.A, a ∈ R₀ := by
    obtain ⟨q, -, e⟩ := hc₀
    intro a ha; rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ a ∈ c.A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1 := by
    intro a ha
    have h1 : a ∈ w.R := hc.1 (hAR a ha)
    rw [hwR] at h1
    refine ⟨h1, ?_⟩
    have := (hc.2 a (hAR a ha)).1
    rw [hwv] at this
    exact this
  obtain ⟨-, -, -, -, hN0, hN6, -⟩ := hCy P.ξ P.dist
  set mm : c.A := ∏ i, c.xA i ^ c.C.α i with hmm
  have hpi := c.pi R₀ hc₀
  have hmR : ((mm : c.A) : K) ∈ R₀ := hAR _ mm.2
  have hpos := pos_of_boundaryIdeal_eq_span hI F₀ hw hR₀ hc hmR hpi
  have hle := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm F₀ hR₀ hc (f := ((mm : c.A) : K)) (by rw [hpi]; exact Submodule.subset_span rfl)
  have hPm : P.seminorm (algebraMap K K' ((mm : c.A) : K)) < 1 := by rw [← hwv]; linarith
  obtain ⟨η, hFF, hηA⟩ := hext K K' p O V t F₀.π F₀.X c P hA hPm
  have hvη : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      (untiltRingNorm V P.ξ (η s) : ℝ) = P.seminorm (algebraMap K K' (a : K)) := by
    intro a s hs
    obtain ⟨h, hh⟩ := hηA a s hs
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
    rw [dif_pos h, ← hh, hN6]
  have hxα : Ideal.Quotient.mk _ c.C.monomial = c.fch.ι mm := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial c).symm
  have hgm : (untiltRingNorm V P.ξ (η c.C.monomial) : ℝ) = w.v ((mm : c.A) : K) := by rw [hvη mm _ hxα, hwv]
  have hgm0 : η c.C.monomial ≠ 0 := by
    intro h0
    have := hgm
    rw [h0, ← hN6, map_zero, (hN0 0).2 rfl] at this
    push_cast at this
    linarith
  have hti : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    apply hgm0
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, h0]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hlt' : untiltRingNorm V P.ξ (η (∏ i, c.C.coord i ^ c.C.α i)) < 1 := by
    have : (untiltRingNorm V P.ξ (η c.C.monomial) : ℝ) < 1 := by rw [hgm]; linarith
    exact_mod_cast this
  obtain ⟨j, τ, hlift, hmk, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.existsLiftOfPoint V c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  refine ⟨j, τ, hA, hlift, fun a s hs => ?_⟩
  obtain ⟨h, hh⟩ := hηA a s hs
  exact ⟨h, by rw [hmk s]; exact hh⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PolydiscDataExistence
