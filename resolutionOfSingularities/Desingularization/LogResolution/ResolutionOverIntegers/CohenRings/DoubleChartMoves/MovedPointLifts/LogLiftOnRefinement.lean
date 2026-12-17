import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartLogLiftOfAssociatedMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartAwayOfDvdLogCoords
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity MvPolynomial
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsLogLiftOnRefinement (k : Type u) [CommRing k] [IsLocalRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsLogLiftOnRefinement k := by
  intro K _ _ _ p _ κ _ _ red e0 mt s0 t φ _ F₀ c' c RB hR' hR h1 hmono
  classical
  obtain ⟨q', hq', hR'eq⟩ := hR'
  subst hR'eq
  have : IsLocalRing (localizationAt c'.A q') := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt hq'
  choose! a w hwR hwU ha0 hxw using hmono
  set β : Fin c'.n → ℕ := fun l => ∑ i ∈ c.C.xs, c.C.α i * a i l with hβ
  set y' : Fin c'.n → K := fun l => ((c'.xA l : c'.A) : K) with hy'
  set X2 : K := (((∏ l, c'.xA l ^ c'.C.α l : c'.A)) : K) with hX2
  set Xa : K := (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) with hXa
  set W : K := ∏ i ∈ c.C.xs, w i ^ c.C.α i with hW
  have hXaW : Xa = (∏ l, y' l ^ β l) * W := by
    have : Xa = ∏ i, ((c.xA i : c.A) : K) ^ c.C.α i := by
      simp [Xa]
    rw [this]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a y' w _ hxw
  have hWU : IsUnitIn (localizationAt c'.A q') W :=
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_prod _ _ (fun i hi => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_pow (hwU i hi) _)
  have hπR := c.pi _ hR
  have hπR' := c'.pi _ ⟨q', hq', rfl⟩
  have hXamem : Xa ∈ F₀.π (localizationAt c'.A q') := by
    rw [hπR]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul Xa).symm⟩
  have hX2mem : X2 ∈ F₀.π (localizationAt c'.A q') := by
    rw [hπR']; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul X2).symm⟩
  obtain ⟨r0, hr0, er0⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_singleton_iff.1 (hπR' ▸ hXamem)
  obtain ⟨r3, hr3, er3⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_singleton_iff.1 (hπR ▸ hX2mem)
  have e1' : ∃ r ∈ localizationAt c'.A q', (∏ l, y' l ^ β l) = r * X2 := by
    refine ⟨W⁻¹ * r0, mul_mem hWU.2.2 hr0, ?_⟩
    rw [mul_assoc, ← er0, hXaW, mul_comm (∏ l, y' l ^ β l), ← mul_assoc, inv_mul_cancel₀ hWU.2.1, one_mul]
  have e2' : ∃ r ∈ localizationAt c'.A q', X2 = r * (∏ l, y' l ^ β l) :=
    ⟨r3 * W, mul_mem hr3 hWU.1, by rw [er3]; show r3 * Xa = _; rw [hXaW]; ring⟩
  obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := And.intro e1' e2'
  have hXaN : ¬ IsUnitIn (localizationAt c'.A q') Xa := by
    intro hu
    apply h1
    rw [hπR]
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_spanIn_singleton_iff.2 ⟨Xa⁻¹, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩
  have hX1N : ¬ IsUnitIn (localizationAt c'.A q') (∏ l, y' l ^ β l) := fun hu =>
    hXaN (by rw [hXaW]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_mul hu hWU)
  have hAR' : c.A ≤ localizationAt c'.A q' := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_of_mem_spec hR
  have hβxs : ∀ l, β l ≠ 0 → l ∈ c'.C.xs := by
    intro l hl
    obtain ⟨i, hi, hil⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hail : a i l ≠ 0 := fun h => hil (by rw [h, mul_zero])
    by_contra hn; exact hail (ha0 i hi l hn)
  obtain ⟨tA, htA⟩ := c.chart.1
  let T1 : Finset K := tA ∪ c.C.xs.image w ∪ c.C.xs.image (fun i => (w i)⁻¹) ∪ {r1, r2}
  have hT1mem : ∀ x, x ∈ T1 ↔ ((x ∈ tA ∨ (∃ i ∈ c.C.xs, w i = x)) ∨ (∃ i ∈ c.C.xs, (w i)⁻¹ = x)) ∨
      (x = r1 ∨ x = r2) := by
    intro x
    simp only [T1, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  have hT1R : Algebra.adjoin k (T1 : Set K) ≤ localizationAt c'.A q' := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases (hT1mem x).1 hx with ((hx | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl | rfl
    · exact hAR' (htA ▸ Algebra.subset_adjoin hx)
    · exact hwR i hi
    · exact (hwU i hi).2.2
    · exact hr1
    · exact hr2
  obtain ⟨f, hfA, hfU, hTf⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_isUnitIn_le_adjoinInv_of_fg (A := c'.A) ⟨q', hq', rfl⟩ ⟨T1, rfl⟩ hT1R
  have hf0 : f ≠ 0 := hfU.2.1
  have hT1A1 : ∀ x, x ∈ T1 → x ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := fun x hx => hTf (Algebra.subset_adjoin hx)
  have hAA1 : c.A ≤ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := by
    rw [← htA]; exact Algebra.adjoin_le (fun x hx => hT1A1 x ((hT1mem x).2 (Or.inl (Or.inl (Or.inl hx)))))
  have hwA1 : ∀ i ∈ c.C.xs, w i ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := fun i hi =>
    hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
  have hwiA1 : ∀ i ∈ c.C.xs, (w i)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := fun i hi =>
    hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
  have hr1A1 : r1 ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := hT1A1 _ ((hT1mem _).2 (Or.inr (Or.inl rfl)))
  have hr2A1 : r2 ∈ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := hT1A1 _ ((hT1mem _).2 (Or.inr (Or.inr rfl)))
  have hA1c := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isNormalAffineChart_adjoinInv_and_spec_eq c'.chart hfA hf0
  obtain ⟨fS, hfS⟩ := Ideal.Quotient.mk_surjective (c'.fch.ι ⟨f, hfA⟩)
  obtain ⟨S1, _, C1, E1, θ, hxs, hα, ht, -, -, -, hE, -, hs, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.exists_chartAway_of_dvd_logCoords c' ⟨f, hfA⟩ hf0 fS hfS ∅ (by simp) (by simpa using c'.C.xs_ne)
  rw [Finset.sdiff_empty] at hxs
  have hα' : ∀ l, C1.α l = c'.C.α l := fun l => (hα l).trans (if_neg (Finset.notMem_empty _))
  let y : Fin c'.n → Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f := fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv c'.A f (c'.xA l)
  have hyE : ∀ l, E1.ι (y l) = Ideal.Quotient.mk _ (C1.coord l) := fun l => by rw [ht]; exact (hE _ _ (c'.hx l).symm).symm
  have hyK : ∀ e : Fin c'.n → ℕ, ((∏ l, y l ^ e l : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f) : K) = ∏ l, y' l ^ e l := fun e => by
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]; rfl
  have hX2K : ((∏ l, y l ^ C1.α l : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f) : K) = X2 := by
    rw [hyK, hX2]; simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hα']; rfl
  obtain ⟨C'', E'', L, hxs'', hα'', ht'', hE1, hL⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LogLiftRefinement.exists_chart_logLift_of_monomial_associated c.C C1 c.fch c.hx E1 hyE
    (Subalgebra.inclusion hAA1).toRingHom a (fun i => if h : i ∈ c.C.xs then ⟨w i, hwA1 i h⟩ else 1)
    (fun i hi => by
      rw [dif_pos hi]
      exact IsUnit.of_mul_eq_one ⟨_, hwiA1 i hi⟩ (Subtype.ext (mul_inv_cancel₀ (hwU i hi).2.1)))
    (fun i hi => Subtype.ext (by rw [dif_pos hi, MulMemClass.coe_mul, hyK]; exact hxw i hi))
    β (fun _ => rfl) (fun l hl => hxs ▸ hβxs l hl)
    (by
      by_contra hn
      push Not at hn
      apply hX1N
      simp only [hn, pow_zero, Finset.prod_const_one]
      exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩)
    ⟨r1, hr1A1⟩ ⟨r2, hr2A1⟩ (Subtype.ext (by rw [MulMemClass.coe_mul, hyK, hX2K]; exact e1))
    (Subtype.ext (by rw [MulMemClass.coe_mul, hyK β, hX2K]; exact e2))
  let c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X :=
    { n := c'.n, S := S1, C := C'', A := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f, chart := hA1c.1
      sub := fun R2 hR2 => c'.sub (by rw [hA1c.2] at hR2; exact hR2.1)
      xA := y, fch := E''
      hx := fun l => by rw [ht'']; exact (hE1 _ _ (hyE l).symm).symm
      pi := fun R2 hR2 => by
        have hle : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f ≤ R2 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_of_mem_spec hR2
        rw [hA1c.2] at hR2
        rw [c'.pi R2 hR2.1, hyK, hα'']
        exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.spanIn_singleton_eq_of_mul_eq_of_mul_eq (hle hr1A1) (hle hr2A1) e1 e2 }
  refine ⟨c'', θ, Equiv.refl _, L, ⟨f, hfA⟩, fS, ⟨fun l => (ht'' l).trans (ht l), fun l hl => hxs ▸ hxs'' l hl⟩, ?_, hfU,
    hfS, fun a s₁ h => ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.toAdjoinInv c'.A f a, rfl, (hE1 _ _ (hE a s₁ h)).symm⟩,
    fun a s₂ h => ⟨_, rfl, (hL a s₂ h).symm⟩, fun x hx => ?_, fun z => ?_⟩
  · show _ ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c'.A f)
    rw [hA1c.2]; exact ⟨⟨q', hq', rfl⟩, hfU⟩
  · obtain ⟨m, hm⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff hfA hf0).1 hx
    exact ⟨⟨_, hm⟩, m, mul_comm _ _⟩
  · obtain ⟨s, n, h⟩ := hs 1 z
    rw [pow_one, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast, mul_comm] at h
    exact ⟨s, n, h⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
