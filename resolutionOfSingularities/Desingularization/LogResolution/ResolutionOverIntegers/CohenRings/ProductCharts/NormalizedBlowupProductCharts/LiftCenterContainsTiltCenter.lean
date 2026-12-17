import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives.RestrictedVariables

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.liftCenterContainsTiltCenter : LiftCenterContainsTiltCenter.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy ζ z τ wb hζ hzζ hzτ hτw Rb hRbX hcb
    R'' hR'' hc x hx
  obtain ⟨i, hi⟩ := yy.D.cover R'' hR''
  have hv : ∀ y, wb.v y = ζ.v (yy.ib y) := toFun_eq_toFun_comp_of_isRestriction yy.ib ζ z.1 τ wb hzζ hzτ hτw
  have hBR : ∀ b ∈ (yy.prod.tiltChart i).Rb, yy.ib b ∈ R'' := by
    intro b hb
    refine le_of_mem_spec hi ?_
    rw [yy.prod.A_eq i]
    unfold productChart
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨b, hb, rfl⟩))
  have hζR : ∀ y ∈ R'', y ∈ ζ.R := fun y hy => hc.1 hy
  have h0 : ζ.v 0 < 1 := ((hc.2 0 R''.zero_mem).2).2 (fun h => h.2.1 rfl)
  let P : Ideal (yy.prod.tiltChart i).Rb :=
    { carrier := {b | wb.v (b : yy.tiltData.Kb) < 1}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, hv, Subalgebra.coe_add, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (ζ.add _ (hζR _ (hBR _ a.2)) _ (hζR _ (hBR _ b.2))) (max_lt ha hb)
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, hv, ZeroMemClass.coe_zero, map_zero]; exact h0
      smul_mem' := by
        intro c b hb
        simp only [Set.mem_ofPred_eq, hv, smul_eq_mul, Subalgebra.coe_mul, map_mul] at hb ⊢
        rw [ζ.mul _ (hζR _ (hBR _ c.2)) _ (hζR _ (hBR _ b.2))]
        have h1 := (hc.2 _ (hBR _ c.2)).1
        nlinarith [ζ.nonneg (yy.ib c), ζ.nonneg (yy.ib b)] }
  have hPmem : ∀ b : (yy.prod.tiltChart i).Rb, b ∈ P ↔ wb.v (b : yy.tiltData.Kb) < 1 := fun b => Iff.rfl
  have hle1 : ∀ b : (yy.prod.tiltChart i).Rb, wb.v (b : yy.tiltData.Kb) ≤ 1 := fun b => by
    rw [hv]; exact (hc.2 _ (hBR _ b.2)).1
  have hP : P.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
    · intro h
      have h1 : (1 : (yy.prod.tiltChart i).Rb) ∈ P := h ▸ Submodule.mem_top
      rw [hPmem, hv] at h1
      simp only [OneMemClass.coe_one, map_one, ζ.one] at h1
      exact lt_irrefl _ h1
    · intro a b hab
      rw [hPmem, hPmem]
      rw [hPmem, hv, Subalgebra.coe_mul, map_mul, ζ.mul _ (hζR _ (hBR _ a.2)) _ (hζR _ (hBR _ b.2))] at hab
      have ha := hle1 a
      have hb := hle1 b
      rw [hv] at ha hb ⊢
      rw [hv]
      by_contra hn
      push Not at hn
      nlinarith [hn.1, hn.2]
  have hRb'spec : localizationAt (yy.prod.tiltChart i).Rb P ∈ spec (yy.prod.tiltChart i).Rb := ⟨P, hP, rfl⟩
  have hRb'X := (yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem i)).2.1 hRb'spec
  have hbU : ∀ b : (yy.prod.tiltChart i).Rb, b ∉ P → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R'' (yy.ib b) := by
    intro b hb
    by_contra hn
    exact hb ((hPmem b).2 (by rw [hv]; exact ((hc.2 _ (hBR _ b.2)).2).2 hn))
  have hmap : ∀ y ∈ localizationAt (yy.prod.tiltChart i).Rb P, yy.ib y ∈ R'' := by
    intro y hy
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP).1 hy
    rw [map_div₀, div_eq_mul_inv]
    exact R''.mul_mem (hBR _ a.2) (hbU b hb).2.2
  have hcb' : wb.IsCentredAt (localizationAt (yy.prod.tiltChart i).Rb P) := by
    refine ⟨fun y hy => ?_, fun f hf => ⟨?_, ?_⟩⟩
    · rw [hτw.1, hzτ.1, Subalgebra.mem_comap, ← hzζ.1]
      exact hζR _ (hmap y hy)
    · rw [hv]; exact (hc.2 _ (hmap f hf)).1
    constructor
    · rintro hlt ⟨-, hf0, hfi⟩
      have h1 := (hc.2 _ (hmap _ hfi)).1
      rw [hv] at hlt
      have e : ζ.v (yy.ib f * yy.ib f⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel₀ hf0, map_one, ζ.one]
      rw [ζ.mul _ (hζR _ (hmap _ hf)) _ (hζR _ (hmap _ hfi))] at e
      nlinarith [ζ.nonneg (yy.ib f⁻¹), ζ.nonneg (yy.ib f)]
    · intro hnU
      by_contra hge
      push Not at hge
      apply hnU
      have hf' := hf
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP).1 hf'
      have hb0 : (b : yy.tiltData.Kb) ≠ 0 := coe_ne_zero_of_notMem hb
      have hvb : wb.v b = 1 := le_antisymm (hle1 b) (not_lt.1 hb)
      have hvf : wb.v ((a : yy.tiltData.Kb) / b) = 1 := le_antisymm (by rw [hv]; exact (hc.2 _ (hmap _ hf)).1) hge
      have e : yy.ib (a : yy.tiltData.Kb) = yy.ib ((a : yy.tiltData.Kb) / b) * yy.ib b := by
        rw [← map_mul, div_mul_cancel₀ _ hb0]
      have hva : wb.v a = 1 := by
        rw [hv, e, ζ.mul _ (hζR _ (hmap _ hf)) _ (hζR _ (hBR _ b.2)), ← hv, ← hv, hvb, hvf, one_mul]
      have ha : a ∉ P := by rw [hPmem, hva]; exact lt_irrefl 1
      refine ⟨hf, div_ne_zero (coe_ne_zero_of_notMem ha) hb0, ?_⟩
      rw [inv_div]
      exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP).2 ⟨b, a, ha, rfl⟩
  have heq := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.eq_of_isCentredAt yy.tiltData.T.Fb.var hRbX hRb'X hcb hcb'
  rw [heq] at hx
  exact hmap x hx

end BallRepresentatives.RestrictedVariables

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
