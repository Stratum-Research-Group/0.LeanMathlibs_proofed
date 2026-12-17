import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.InverseOfDominating

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart 

namespace MoveInvariantSeminorm

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.idealSheaf_subset {X : PointSpace k K} {j : ℕ} {G : TorusGrading k K j} (hinv : G.IsCoveredByHomogeneousCharts X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨A, hA, -, hRA, hAX⟩ := hinv R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAX
  rw [hS R hRA]
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact le_of_mem_spec hRA (hSA hy)
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul c y _ hy => exact R.mul_mem c.2 hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.point_v_zero (w : LocalSeminorm k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 fun hu => hu.2.1 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.idealNorm_boundaryIdeal_pos_of_mem_tube {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} (hw : w ∈ F.tube F.X) : 0 < idealNorm F.X F.π w := by
  obtain ⟨hwX, h1, R₀, hR₀, hc⟩ := hw
  obtain ⟨A, hA, -, hR₀A, hAX⟩ := F.inv R₀ hR₀
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A hA hAX
  have hloc : IsLocalRing w.R := by
    obtain ⟨⟨s, -, -, -, hXs⟩, -⟩ := F.var
    rw [hXs] at hwX
    obtain ⟨A', -, ⟨p', hp', he⟩⟩ := Set.mem_iUnion₂.1 hwX
    rw [he]; exact isLocalRing_localizationAt hp'
  have hAw : A ≤ w.R := (le_of_mem_spec hR₀A).trans hc.1
  set q : Ideal A := (IsLocalRing.maximalIdeal w.R).comap (Subalgebra.inclusion hAw) with hq
  have hqp : q.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨O, hO, dO⟩ := exists_valuation_subalgebra_dominates (R := w.R)
  have hbinv : ∀ b : A, b ∉ q → (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ w.R := by
    intro b hb
    have hu : IsUnit (Subalgebra.inclusion hAw b) := by
      by_contra hn; exact hb ((IsLocalRing.mem_maximalIdeal _).2 hn)
    have := (isUnitIn_coe_iff (Subalgebra.inclusion hAw b)).2 hu
    exact ⟨this.2.1, this.2.2⟩
  have hR'O : localizationAt A q ≤ O := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact dO.1 (hAw hx)
    · exact dO.1 (hbinv b hb).2
  have dR' : Dominates O (localizationAt A q) := by
    refine ⟨hR'O, ?_⟩
    rintro x ⟨hx, hxn⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hqp).1 hx
    have ha : a ∈ q := by
      by_contra ha; exact hxn (isUnitIn_localizationAt_div hqp ha hb)
    have haw : (a : K) ∈ nonUnitsIn w.R := by
      refine ⟨hAw a.2, fun hu => ?_⟩
      have : IsUnit (Subalgebra.inclusion hAw a) := (isUnitIn_coe_iff (Subalgebra.inclusion hAw a)).1 hu
      exact (IsLocalRing.mem_maximalIdeal _).1 ha this
    have haO := dO.2 haw
    refine ⟨hR'O hx, fun hu => haO.2 ⟨haO.1, ?_, ?_⟩⟩
    · exact fun h0 => hu.2.1 (by rw [h0, zero_div])
    · have e : ((a : K) / b)⁻¹ * (b : K)⁻¹ = (a : K)⁻¹ := by
        rw [inv_div, div_eq_mul_inv, mul_comm (b : K), mul_assoc, mul_inv_cancel₀ (hbinv b hb).1, mul_one]
      rw [← e]; exact O.mul_mem hu.2.2 (dO.1 (hbinv b hb).2)
  have hwA : w.R ∈ spec A := by
    have := F.var.2 _ (hAX ⟨q, hqp, rfl⟩) _ hwX O hO dR' dO
    rw [← this]; exact ⟨q, hqp, rfl⟩
  have hpos : ∃ s ∈ S, w.v s ≠ 0 := by
    by_contra hall
    push Not at hall
    have key : ∀ f ∈ spanIn w.R S, f ∈ w.R ∧ w.v f = 0 := by
      intro f hf
      change f ∈ Submodule.span w.R S at hf
      induction hf using Submodule.span_induction with
      | mem y hy => exact ⟨hAw (hSA hy), hall y hy⟩
      | zero => exact ⟨w.R.zero_mem, point_v_zero w⟩
      | add y z _ _ hy hz =>
        refine ⟨w.R.add_mem hy.1 hz.1, le_antisymm ?_ (w.nonneg _)⟩
        have := w.add y hy.1 z hz.1
        rw [hy.2, hz.2, max_self] at this; exact this
      | smul c y _ hy =>
        change (c : K) * y ∈ w.R ∧ w.v ((c : K) * y) = 0
        exact ⟨w.R.mul_mem c.2 hy.1, by rw [w.mul _ c.2 _ hy.1, hy.2, mul_zero]⟩
    have h1' : (1 : K) ∈ spanIn w.R S := by rw [← hS w.R hwA]; exact h1
    have := (key 1 h1').2
    rw [w.one] at this; exact one_ne_zero this
  obtain ⟨s, hs, hs0⟩ := hpos
  have hsR : s ∈ F.π R₀ := by rw [hS R₀ hR₀A]; exact Submodule.subset_span hs
  have hbdd : BddAbove {t | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ F.π R, t = w.v f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, hR, hc', f, hf, rfl⟩
    exact (hc'.2 f (idealSheaf_subset F.inv F.idl hR hf)).1
  exact lt_of_lt_of_le (lt_of_le_of_ne (w.nonneg s) (Ne.symm hs0)) (le_csSup hbdd ⟨R₀, hR₀, hc, s, hsR, rfl⟩)

end MoveInvariantSeminorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
