import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LiftCenterContainsTiltCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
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

namespace BallRepresentatives.RestrictedVariables.ContractionDescent

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.tiltPointMemSpecChart : TiltPointMemSpecChart.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy l Rb hRbX R'' hR'' hmap hloc
  have hBR : ∀ b ∈ (yy.prod.tiltChart l).Rb, yy.ib b ∈ R'' := by
    intro b hb
    refine le_of_mem_spec hR'' ?_
    rw [yy.prod.A_eq l]
    unfold productChart
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨b, hb, rfl⟩))
  obtain ⟨P0, hP0, hR''eq⟩ := hR''
  have hLoc : IsLocalSubalgebra R'' := by
    have h := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt (A := yy.D.A l) hP0
    rw [hR''eq]; exact h
  obtain ⟨Ov, hOv, hdom⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.exists_isValuationSubalgebra_dominates kb hLoc
  have hOvL : IsLocalSubalgebra Ov := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra kb hOv).1
  have hRO : ∀ b ∈ (yy.prod.tiltChart l).Rb, yy.ib b ∈ Ov := fun b hb => hdom.1 (hBR b hb)
  have hUb : ∀ x : yy.tiltData.Kb, IsUnitIn Ov (yy.ib x) ↔ (yy.ib x ∈ Ov ∧ x ≠ 0 ∧ yy.ib x⁻¹ ∈ Ov) := by
    intro x
    simp only [IsUnitIn, map_inv₀, ne_eq, map_eq_zero]
  let Ob : Subalgebra kb yy.tiltData.Kb := Ov.comap yy.ib
  have hObm : ∀ x, x ∈ Ob ↔ yy.ib x ∈ Ov := fun x => Iff.rfl
  have hObV : ∀ x : yy.tiltData.Kb, x ∈ Ob ∨ x⁻¹ ∈ Ob := by
    intro x
    rcases hOv (yy.ib x) with h | h
    · exact Or.inl h
    · right; rw [hObm, map_inv₀]; exact h
  have hObU : ∀ x, IsUnitIn Ob x ↔ IsUnitIn Ov (yy.ib x) := by
    intro x; rw [hUb]; rfl
  have hdomRb : Dominates Ob Rb := by
    refine ⟨fun x hx => hdom.1 (hmap x hx), ?_⟩
    rintro x ⟨hx, hnu⟩
    refine ⟨hdom.1 (hmap x hx), fun hu => ?_⟩
    have h1 : yy.ib x ∈ nonUnitsIn Ov := hdom.2 ⟨hmap x hx, hloc x hx hnu⟩
    exact h1.2 ((hObU x).1 hu)
  have hmul : ∀ {a b : yy.A.K}, IsUnitIn Ov a → IsUnitIn Ov b → IsUnitIn Ov (a * b) := fun ha hb =>
    ⟨Ov.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact Ov.mul_mem ha.2.2 hb.2.2⟩
  let P : Ideal (yy.prod.tiltChart l).Rb :=
    { carrier := {b | yy.ib (b : yy.tiltData.Kb) ∈ nonUnitsIn Ov}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at ha hb ⊢
        rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hOvL]
        exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]
        exact ⟨Ov.zero_mem, fun h => h.2.1 rfl⟩
      smul_mem' := by
        intro c b hb
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at hb ⊢
        rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hOvL]
        have : yy.ib (c : yy.tiltData.Kb) • yy.ib (b : yy.tiltData.Kb) ∈ Submodule.span Ov (nonUnitsIn Ov) :=
          Submodule.smul_mem (M := yy.A.K) _ (⟨yy.ib c, hRO c c.2⟩ : Ov) (Submodule.subset_span hb)
        exact this }
  have hPmem : ∀ b : (yy.prod.tiltChart l).Rb, b ∈ P ↔ yy.ib (b : yy.tiltData.Kb) ∈ nonUnitsIn Ov := fun b => Iff.rfl
  have hnP : ∀ b : (yy.prod.tiltChart l).Rb, b ∉ P → IsUnitIn Ov (yy.ib (b : yy.tiltData.Kb)) := by
    intro b hb
    by_contra h
    exact hb ((hPmem b).2 ⟨hRO b b.2, h⟩)
  have hP : P.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
    · intro h
      have h1 : (1 : (yy.prod.tiltChart l).Rb) ∈ P := h ▸ Submodule.mem_top
      rw [hPmem] at h1
      apply h1.2
      simp only [OneMemClass.coe_one, map_one]
      exact ⟨Ov.one_mem, one_ne_zero, by rw [inv_one]; exact Ov.one_mem⟩
    · intro a b hab
      by_contra hn
      push Not at hn
      have hu := hmul (hnP a hn.1) (hnP b hn.2)
      rw [hPmem, Subalgebra.coe_mul, map_mul] at hab
      exact hab.2 hu
  have hRb'spec : localizationAt (yy.prod.tiltChart l).Rb P ∈ spec (yy.prod.tiltChart l).Rb := ⟨P, hP, rfl⟩
  have hRb'X := (yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem l)).2.1 hRb'spec
  have hdomRb' : Dominates Ob (localizationAt (yy.prod.tiltChart l).Rb P) := by
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 hy
      rw [hObm, map_div₀, div_eq_mul_inv]
      exact Ov.mul_mem (hRO a a.2) (hnP b hb).2.2
    · rintro x ⟨hx, hnu⟩
      have hxO : x ∈ Ob := by
        obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 hx
        rw [hObm, map_div₀, div_eq_mul_inv]
        exact Ov.mul_mem (hRO a a.2) (hnP b hb).2.2
      refine ⟨hxO, fun hu => hnu ?_⟩
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 hx
      have hbU := hnP b hb
      have hb0 : (b : yy.tiltData.Kb) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_ne_zero_of_notMem hb
      have hxU := (hObU _).1 hu
      have haU : IsUnitIn Ov (yy.ib (a : yy.tiltData.Kb)) := by
        have e : yy.ib (a : yy.tiltData.Kb) = yy.ib ((a : yy.tiltData.Kb) / b) * yy.ib b := by
          rw [← map_mul, div_mul_cancel₀ _ hb0]
        rw [e]; exact hmul hxU hbU
      have ha : a ∉ P := fun h => ((hPmem a).1 h).2 haU
      refine ⟨hx, div_ne_zero (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_ne_zero_of_notMem ha) hb0, ?_⟩
      rw [inv_div]
      exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).2 ⟨b, a, ha, rfl⟩
  have heq := yy.tiltData.T.Fb.var.2 Rb hRbX _ hRb'X Ob hObV hdomRb hdomRb'
  exact ⟨P, hP, heq⟩

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
