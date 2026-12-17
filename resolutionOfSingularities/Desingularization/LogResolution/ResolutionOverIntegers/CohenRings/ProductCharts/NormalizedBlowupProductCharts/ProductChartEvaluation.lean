import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.HomogeneousPiecePowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltPointLift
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

universe u

namespace TorusGaussPoint

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.exists_mul_pow_eq_evalVarsAlgHom_of_mem_productChart (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (h : K) (h0 : h ≠ 0)
    (P0r : MvPolynomial (Fin N) Rb) (hP0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb P0r = h) {s : K} (hs : s ∈ productChart ib β Rb h) :
    ∃ (n : ℕ) (Q : MvPolynomial (Fin N) Rb), s * h ^ n = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb Q := by
  unfold productChart at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | hx
    · exact ⟨0, MvPolynomial.C ⟨y, hy⟩, by rw [pow_zero, mul_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_C]⟩
    · exact ⟨0, MvPolynomial.X b, by rw [pow_zero, mul_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_X]⟩
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨1, 1, by rw [hx, pow_one, inv_mul_cancel₀ h0, map_one]⟩
  | algebraMap c =>
    exact ⟨0, algebraMap kb _ c, by rw [pow_zero, mul_one, AlgHom.commutes]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, Q, hQ⟩ := hx
    obtain ⟨m, Q', hQ'⟩ := hy
    refine ⟨n + m, Q * P0r ^ m + Q' * P0r ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hP0, ← hQ, ← hQ']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, Q, hQ⟩ := hx
    obtain ⟨m, Q', hQ'⟩ := hy
    refine ⟨n + m, Q * Q', ?_⟩
    rw [map_mul, ← hQ, ← hQ']
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.evalVarsAlgHom_mem_productChart (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (h : K) (Q : MvPolynomial (Fin N) Rb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb Q ∈ productChart ib β Rb h := by
  induction Q using MvPolynomial.induction_on with
  | C y =>
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_C]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, y.2, rfl⟩))
  | add P Q hP hQ => rw [map_add]; exact Subalgebra.add_mem _ hP hQ
  | mul_X P b hP =>
    rw [map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_X]; exact Subalgebra.mul_mem _ hP (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩)))

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.seminorm_evalVarsAlgHom_eq_coeff_zero (Vp : PerfectCompleteValuation p O) (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (z : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) (hres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction ib z τ) (hRb : Rb ≤ τ.R) (hmem : ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb Q ∈ z.R)
    (hβ0 : ∀ b, z.seminorm (β b) = 0) (Q : MvPolynomial (Fin N) Rb) :
    z.seminorm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb Q) = τ.seminorm ((MvPolynomial.coeff 0 Q : Rb) : Kb) := by
  let f1 : MvPolynomial (Fin N) Rb →+* FractionRing O :=
    z.η.comp ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb).codRestrict z.R hmem).toRingHom
  let f2 : MvPolynomial (Fin N) Rb →+* FractionRing O :=
    τ.η.comp ((Subalgebra.inclusion hRb).toRingHom.comp MvPolynomial.constantCoeff)
  have hf : f1 = f2 := by
    apply MvPolynomial.ringHom_ext
    · intro y
      have e1 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb).codRestrict z.R hmem (MvPolynomial.C y)) = ⟨ib y, by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_C]; exact hmem _⟩ :=
        Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_C ib β Rb y)
      simp only [f1, f2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e1,
        MvPolynomial.constantCoeff_C]
      exact (hres.2 y (hRb y.2) _).symm
    · intro b
      have e1 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb).codRestrict z.R hmem (MvPolynomial.X b)) = ⟨β b, by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_X ib β Rb]; exact hmem _⟩ :=
        Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_X ib β Rb b)
      simp only [f1, f2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e1,
        MvPolynomial.constantCoeff_X, map_zero]
      have h0 := hβ0 b
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm at h0
      rw [dif_pos (show β b ∈ z.R by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom_X ib β Rb]; exact hmem _)] at h0
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_zero_iff Vp _).1 (by exact_mod_cast h0)
  have e := congrArg (fun f => f Q) hf
  simp only [f1, f2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at e
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
  rw [dif_pos (hmem Q), dif_pos (hRb (MvPolynomial.coeff 0 Q).2)]
  have e2 : ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb).codRestrict z.R hmem Q) = ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVarsAlgHom ib β Rb Q, hmem Q⟩ := rfl
  rw [e2] at e
  rw [e]
  rfl

end

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
