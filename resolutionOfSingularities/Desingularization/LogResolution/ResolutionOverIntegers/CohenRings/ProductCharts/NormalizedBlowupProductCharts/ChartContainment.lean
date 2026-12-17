import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionChartHypotheses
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.chartContainment : ChartLeValuationRing.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy l O' hO' hin hβ hπ
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  have : IsLocalRing O' := hB.loc_iff.1 (hB.val hO').1
  obtain ⟨P, hPc, hPe, c, hc, hcc⟩ := yy.prod.hh_pol l
  obtain ⟨P', hP'⟩ : P ∈ Set.range (MvPolynomial.map (yy.prod.tiltChart l).Rb.val.toRingHom) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hPc d⟩, rfl⟩
  let f0 : (yy.prod.tiltChart l).Rb →+* O' :=
    { toFun := fun y => ⟨yy.ib y, hin y y.2⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  let φ : MvPolynomial (Fin yy.prod.N1) (yy.prod.tiltChart l).Rb →+* O' :=
    MvPolynomial.eval₂Hom f0 (fun b => ⟨yy.prod.β b, (hβ b).1⟩)
  have hφ : ∀ Q, (φ Q : yy.A.K) =
      MvPolynomial.eval₂ (yy.ib.toRingHom.comp (yy.prod.tiltChart l).Rb.val.toRingHom) yy.prod.β Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ, f0]
    | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, ← ha, ← hb]; rfl
    | mul_X a b ha => rw [map_mul, MvPolynomial.eval₂_mul, ← ha, MvPolynomial.eval₂_X]; simp [φ]
  have hhh : yy.prod.hh l = (φ P' : yy.A.K) := by
    rw [hφ, ← hPe, ← hP', MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
    rfl
  let mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O')
  have hext : mk.comp φ = (mk.comp φ).comp (MvPolynomial.C.comp MvPolynomial.constantCoeff) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show mk (φ (MvPolynomial.C a)) = mk (φ (MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.C a))))
      rw [MvPolynomial.constantCoeff_C]
    · intro b
      show mk (φ (MvPolynomial.X b)) = mk (φ (MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.X b))))
      rw [MvPolynomial.constantCoeff_X, map_zero, map_zero, map_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply (hβ b).2
      have := (hB.isU_iff (⟨yy.prod.β b, (hβ b).1⟩ : O')).2
      simp only [φ, MvPolynomial.eval₂Hom_X'] at hu
      exact this hu
  have hcP : MvPolynomial.constantCoeff P' = 1 + (yy.prod.tiltChart l).πRb * ⟨c, hc⟩ := by
    apply Subtype.ext
    have := congrArg MvPolynomial.constantCoeff hP'
    rw [MvPolynomial.constantCoeff_map] at this
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one]
    rw [← hcc]
    exact this
  have hmk : mk (φ P') = 1 := by
    have h1 := congrArg (fun g => g P') hext
    simp only [RingHom.coe_comp, Function.comp_apply] at h1
    rw [h1, hcP]
    simp only [map_add, map_one, map_mul, φ, MvPolynomial.eval₂Hom_C]
    have h2 : mk (f0 (yy.prod.tiltChart l).πRb) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hπ.2 ((hB.isU_iff _).2 hu)
    rw [h2, zero_mul, add_zero]
  have hU : IsUnit (φ P') := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hm
    have := (Ideal.Quotient.eq_zero_iff_mem.2 hm : mk (φ P') = 0)
    rw [hmk] at this
    exact one_ne_zero this
  have hhU := (hB.isU_iff (φ P')).2 hU
  rw [← hhh] at hhU
  rw [yy.prod.A_eq l]
  unfold productChart
  rw [Algebra.adjoin_le_iff]
  rintro x ((⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | rfl)
  · exact hin y hy
  · exact (hβ b).1
  · exact hhU.2.2

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
