import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnitDifferenceCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization (exists_mul_eq_of_mem_localizationAt le_localizationAt)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit.dominates_trans {R0 R1 R2 : Subalgebra k K} (h1 : Dominates R2 R1) (h0 : Dominates R1 R0) :
    Dominates R2 R0 :=
  ⟨h0.1.trans h1.1, h0.2.trans h1.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit.spanIn_mono {R R' : Subalgebra k K} (hR : R ≤ R') {S S' : Set K} (hS : S ⊆ spanIn R' S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  show x ∈ Submodule.span R' S'
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have e : r • a = (⟨(r : K), hR r.2⟩ : R') • a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit.pullback_pullback_subset (W X : PointSpace k K) (J : IdealSheaf k K) (z : Subalgebra k K) :
    pullback W (pullback X J) z ⊆ pullback X J z := by
  apply spanIn_mono le_rfl
  rintro f ⟨R, _, hzR, hf⟩
  refine spanIn_mono hzR.1 ?_ hf
  rintro g ⟨R0, hR0, hRR0, hg⟩
  exact Submodule.subset_span ⟨R0, hR0, dominates_trans hzR hRR0, hg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit.exists_isUnitIn_mul_eq_of_isUnitIn_div (A : Subalgebra k K) (z : Subalgebra k K) (hz : z ∈ spec A) (x x' : K) (hy : IsUnitIn z (x' / x)) :
    ∃ s d : A, IsUnitIn z ((d : A) : K) ∧ IsUnitIn z ((s : A) : K) ∧ ((s : A) : K) * x' = x * ((d : A) : K) := by
  obtain ⟨P, hP, rfl⟩ := hz
  obtain ⟨hym, hy0, hyi⟩ := hy
  obtain ⟨s, d, hb, e⟩ := exists_mul_eq_of_mem_localizationAt A P hP hyi
  have hx : x ≠ 0 := by rintro rfl; simp at hy0
  have hx' : x' ≠ 0 := by rintro rfl; simp at hy0
  have hb0 : ((d : A) : K) ≠ 0 := fun h => hb (by
    have : d = 0 := Subtype.ext h
    rw [this]; exact P.zero_mem)
  have hbinv : ((d : A) : K)⁻¹ ∈ localizationAt A P := Algebra.subset_adjoin (Or.inr ⟨d, hb, rfl⟩)
  have hbmem : ((d : A) : K) ∈ localizationAt A P := le_localizationAt A P d.2
  have ea : ((s : A) : K) = x / x' * ((d : A) : K) := by rw [← e, inv_div]
  refine ⟨s, d, ⟨hbmem, hb0, hbinv⟩, ⟨s.2 |> le_localizationAt A P, ?_, ?_⟩, ?_⟩
  · rw [ea]; exact mul_ne_zero (div_ne_zero hx hx') hb0
  · have : ((s : A) : K)⁻¹ = x' / x * ((d : A) : K)⁻¹ := by rw [ea, mul_inv, inv_div]
    rw [this]; exact Subalgebra.mul_mem _ hym hbinv
  · rw [ea]; field_simp
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit.componentEquationsDifferByUnitOfCompatible (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations.ComponentEquationsDifferByUnitOfCompatible Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hLab
    i i' Rz hz hz' h1z k
  have hA : ∀ a, (G.L a).tauData.c.A = (G.L a).doubleChart.zc.A := fun a => (G.L a).hA
  have hzi : Rz ∈ spec (G.L i).doubleChart.zc.A := by rw [← hA i]; exact hz
  have hzi' : Rz ∈ spec (G.L i').doubleChart.zc.A := by rw [← hA i']; exact hz'
  have hpull : (1 : KV) ∉ pullback FV.X FV.π Rz := by
    intro h
    rw [h5] at h
    exact h1z (pullback_pullback_subset _ _ _ _ h)
  have hU := hLab i i' Rz hzi hzi' hpull k
  obtain ⟨s, d, hd, hs, e⟩ := exists_isUnitIn_mul_eq_of_isUnitIn_div _ Rz hzi _ _ hU
  exact ⟨s, d, hd, hs, e⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquationsUpToUnit
