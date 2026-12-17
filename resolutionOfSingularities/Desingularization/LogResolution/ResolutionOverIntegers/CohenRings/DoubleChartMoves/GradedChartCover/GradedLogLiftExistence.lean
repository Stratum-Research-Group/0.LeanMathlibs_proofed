import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.HomogeneousUnitAdjoinInv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsGradedLogLiftAt (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsGradedLogLiftAt Λ p κ red s t φ := by
  classical
  intro _ K K' _ _ _ _ _ _ _ _ F₀ l X' V R D cB _hsnc h1 hcB hπR hxB hvB huniq
  have hU : UniqueMonomialExponents R D.c.C.xs (fun i => ((D.c.xA i : D.c.A) : K')) := huniq
  have hxB' : ∀ i : Fin cB.n, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
      w ∈ X'.F.G.pc (0 + -(∑ i', a i' • D.𝒢.wt i')) ∧ (i ∈ cB.C.xs →
        algebraMap K K' ((cB.xA i : cB.A) : K) =
          (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w) := by
    intro i
    by_cases hi : i ∈ cB.C.xs
    · obtain ⟨a, w, ha, hw, he⟩ := hxB i hi
      exact ⟨a, w, ha, hw, mem_piece_of_eq_mul X'.F.G (X'.deg0 _) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift.prod_pow_mem_piece X'.F.G D.c.C.xs _ D.𝒢.wt D.hwt a ha) (prod_pow_ne_zero hU a ha) he,
        fun _ => he⟩
    · refine ⟨0, 1, fun _ _ => rfl, isUnitIn_one R, ?_, fun h => absurd h hi⟩
      simpa using X'.F.G.one
  choose aB wB haB0 hwBU hwBd hwB using hxB'
  have hvB' : ∀ b : Fin l, ∃ (a : Fin D.c.n → ℕ) (w : K'), (∀ i' ∉ D.c.C.xs, a i' = 0) ∧ IsUnitIn R w ∧
      w ∈ X'.F.G.pc (Pi.single b 1 + -(∑ i', a i' • D.𝒢.wt i')) ∧
      X'.v b = (∏ i', ((D.c.xA i' : D.c.A) : K') ^ a i') * w := by
    intro b
    obtain ⟨a, w, ha, hw, he⟩ := hvB b
    exact ⟨a, w, ha, hw, mem_piece_of_eq_mul X'.F.G (X'.degv b) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLogLift.prod_pow_mem_piece X'.F.G D.c.C.xs _ D.𝒢.wt D.hwt a ha) (prod_pow_ne_zero hU a ha) he, he⟩
  choose av wv hav0 hwvU hwvd hwv using hvB'
  have hαe : (fun i' => ∑ i ∈ cB.C.xs, cB.C.α i * aB i i') = D.c.C.α := by
    refine exponent_eq_of_spanIn_eq_monomial_mul_unit hU D.c.C.α D.c.C.α_zero (algebraMap K K' (((∏ i, cB.xA i ^ cB.C.α i : cB.A)) : K)) ?_ _
      (fun i' hi' => Finset.sum_eq_zero (fun i _ => by rw [haB0 i i' hi', mul_zero]))
      (∏ i ∈ cB.C.xs, wB i ^ cB.C.α i) (isUnitIn_prod _ _ (fun i _ => isUnitIn_pow (hwBU i) _)) ?_
    · rw [← hπR, D.c.pi R D.mem, SubmonoidClass.coe_finsetProd]
      simp_rw [SubmonoidClass.coe_pow]
    · rw [SubmonoidClass.coe_finsetProd, map_prod]
      simp_rw [SubmonoidClass.coe_pow, map_pow]
      exact prod_pow_eq_monomial_mul_prod cB.C.xs cB.C.α cB.C.α_zero aB _ wB _ (fun i hi => hwB i hi)
  obtain ⟨f, d, hf, hu, hw⟩ := exists_homogeneous_isUnit_adjoinInv X'.F.G D.inv D.mem (Sum.elim wB wv)
    (Sum.elim (fun i => 0 + -(∑ i', aB i i' • D.𝒢.wt i')) (fun b => Pi.single b 1 + -(∑ i', av b i' • D.𝒢.wt i')))
    (by rintro (i | b); exacts [hwBU i, hwvU b]) (by rintro (i | b); exacts [hwBd i, hwvd b])
  choose ŵ hŵU hŵ using hw
  have h0 : (f : K') ≠ 0 := hu.2.1
  obtain ⟨S', _, C', E', θ, 𝒢', h, hxs, hα, ht, -, -, -, hE, hwt, -, hσ', -⟩ :=
    GradedChartAway.exists_gradedChartAway_of_dvd_logCoords X'.F.G D.c D.𝒢 D.hσ f h0 hf ∅ (by simp) (by simpa using D.c.C.xs_ne)
  rw [Finset.sdiff_empty] at hxs
  let D1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAt p X'.F V R :=
    { c := GradedChartAway.adjoinInvZariskiChart D.c f h0 ∅ (by simp) C' E' hα (fun i => by rw [ht]; exact (hE _ _ (D.c.hx i).symm).symm)
      mem := by
        show R ∈ spec (adjoinInv D.c.A (f : K'))
        rw [(isNormalAffineChart_adjoinInv_and_spec_eq D.c.chart f.2 h0).2]; exact ⟨D.mem, hu⟩
      inv := isHomogeneous_adjoinInv X'.F.G D.inv f.2 hf h0
      𝒢 := 𝒢'
      hwt := fun i hi => by rw [hwt]; exact D.hwt i (hxs ▸ hi)
      hσ := hσ'
      xsR := fun i hi => D.xsR i (hxs ▸ hi) }
  exact nonempty_gradedLogLiftAtPoint D1 cB (fun a ha => le_adjoinInv D.c.A _ (hcB a ha)) aB (fun i i' hi' => haB0 i i' (hxs ▸ hi'))
    (fun i => ŵ (Sum.inl i)) (fun i => hŵU _) (fun i => by
      show (ŵ (Sum.inl i) : K') ∈ X'.F.G.pc (0 + -(∑ i', aB i i' • 𝒢'.wt i'))
      rw [hŵ, hwt]; exact hwBd i)
    (fun i hi => (hwB i hi).trans (congrArg _ (hŵ (Sum.inl i)).symm))
    (fun i' => (congrFun hαe i').trans ((hα i').trans (if_neg (Finset.notMem_empty _))).symm) av (fun b i hi => hav0 b i (hxs ▸ hi))
    (fun b => ŵ (Sum.inr b)) (fun b => hŵU _) (fun b => (hwv b).trans (congrArg _ (hŵ (Sum.inr b)).symm))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
