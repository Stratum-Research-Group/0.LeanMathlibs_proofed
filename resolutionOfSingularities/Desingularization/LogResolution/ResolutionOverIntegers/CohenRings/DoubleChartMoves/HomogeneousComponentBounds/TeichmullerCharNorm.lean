import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedComponentNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TorusCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

namespace HomogeneousIdealNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_coaction_eq_mul_prod_X_pow_cast (n m : ℕ) (h : m = 0 + n) (G : TorusGrading k K m) :
    ∃ c : K →ₐ[k] FractionRing (MvPolynomial (Fin n) K), ∀ (w : Fin m → ℤ) (f : K), f ∈ G.pc w →
      c f = algebraMap K _ f *
        ∏ i : Fin n, (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X i)) ^ (w (Fin.cast (h.trans (zero_add n)).symm i)) := by
  subst h
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsTorusCoaction k K 0 n G
  refine ⟨c, fun w f hf => ?_⟩
  rw [hc w f hf]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  exact Fin.ext (by simp)

theorem exists_coaction_eq_mul_prod_X_pow (n : ℕ) (G : TorusGrading k K n) :
    ∃ c : K →ₐ[k] FractionRing (MvPolynomial (Fin n) K), ∀ (w : Fin n → ℤ) (f : K), f ∈ G.pc w →
      c f = algebraMap K _ f * ∏ i : Fin n, (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X i)) ^ (w i) := by
  obtain ⟨c, hc⟩ := exists_coaction_eq_mul_prod_X_pow_cast n n (zero_add n).symm G
  refine ⟨c, fun w f hf => ?_⟩
  rw [hc w f hf]
  simp only [Fin.cast_eq_self]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem idealNorm_eq_sSup_image_of_le_one (hPt : ValuativePointProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {A : Subalgebra k K} (hAX : spec A ⊆ X)
    {I : IdealSheaf k K} {S : Set K} (hSA : S ⊆ A) (hI : ∀ R ∈ spec A, I R = spanIn R S) (w : LocalSeminorm k K)
    (hA : ∀ a ∈ A, a ∈ w.R ∧ w.v a ≤ 1) : idealNorm X I w = sSup (insert 0 (w.v '' S)) := by
  have hq := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal_isPrime w A hA
  have hRc : localizationAt A (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w A hA) ∈ spec A := ⟨_, hq, rfl⟩
  have hc := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_localizationAt_centerIdeal w A hA
  have hbdd : BddAbove (insert 0 (w.v '' S)) := ⟨1, by
    rintro t (rfl | ⟨s, hs, rfl⟩)
    · exact zero_le_one
    · exact (hA s (hSA hs)).2⟩
  have hM0 : 0 ≤ sSup (insert 0 (w.v '' S)) := le_csSup hbdd (Set.mem_insert _ _)
  have key : ∀ f ∈ Submodule.span (localizationAt A (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w A hA)) S,
      f ∈ localizationAt A (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w A hA) ∧ w.v f ≤ sSup (insert 0 (w.v '' S)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact ⟨le_localizationAt A _ (hSA hx), le_csSup hbdd (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.localSeminorm_apply_zero]; exact hM0⟩
    | add x y _ _ hx hy =>
        exact ⟨Subalgebra.add_mem _ hx.1 hy.1, (w.add x (hc.1 hx.1) y (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
    | smul a y _ hy =>
        refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact Subalgebra.mul_mem _ a.2 hy.1, ?_⟩
        rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hc.1 a.2) _ (hc.1 hy.1)]
        exact (mul_le_of_le_one_left (w.nonneg _) (hc.2 _ a.2).1).trans hy.2
  have hall : ∀ t ∈ {t | ∃ R ∈ X, w.IsCentredAt R ∧ ∃ f ∈ I R, t = w.v f}, t ≤ sSup (insert 0 (w.v '' S)) := by
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩
    have e : R = localizationAt A (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.centerIdeal w A hA) := hPt.cen_uniq hX hR (hAX hRc) hcR hc
    subst e
    rw [hI _ hRc] at hf
    exact (key f hf).2
  have hbdd' : BddAbove {t | ∃ R ∈ X, w.IsCentredAt R ∧ ∃ f ∈ I R, t = w.v f} := ⟨_, hall⟩
  apply le_antisymm
  · exact Real.sSup_le hall hM0
  · apply csSup_le ⟨0, Set.mem_insert _ _⟩
    rintro t (rfl | ⟨s, hs, rfl⟩)
    · refine le_csSup hbdd' ⟨_, hAX hRc, hc, 0, ?_, (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.localSeminorm_apply_zero w).symm⟩
      rw [hI _ hRc]
      exact Submodule.zero_mem _
    · refine le_csSup hbdd' ⟨_, hAX hRc, hc, s, ?_, rfl⟩
      rw [hI _ hRc]
      exact Submodule.subset_span hs

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem coe_prod_units_map_teichmuller_zpow {J : ℕ} (θ : Fin J → Oˣ) (l : Fin J → ℤ) :
    ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (θ k)) ^ l k : (WittVector p O)ˣ) :
      WittVector p O) = WittVector.teichmuller p ((∏ k, θ k ^ l k : Oˣ) : O) := by
  rw [← Units.coe_map (WittVector.teichmuller p : O →* WittVector p O), map_prod]
  simp only [map_zpow]

theorem untiltFieldNorm_teichmullerCharValue (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {J : ℕ} (θ : Fin J → Oˣ)
    (l : Fin J → ℤ) : untiltFieldNorm V ξ (teichmullerCharValue V ξ θ l) = 1 := by
  unfold teichmullerCharValue
  rw [coe_prod_units_map_teichmuller_zpow, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.2.2.2.2.1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).1,
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TeichmullerTorusLift.v_units_eq_one V _

end

end HomogeneousIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
