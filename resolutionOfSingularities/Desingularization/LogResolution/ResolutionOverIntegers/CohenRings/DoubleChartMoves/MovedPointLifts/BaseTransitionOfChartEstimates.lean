import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.NearnessOfRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivationsExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.TransitionMatrixOfLogLiftComp
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsBaseTransitionOfChartEstimates (k : Type u) [CommRing k] [IsLocalRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsBaseTransitionOfChartEstimates k := by
  intro hBP hBM hLLR hEA hJb hCJ K K' _ _ _ _ _ _ _ _ p _ κ _ _ red mt t F₀ N l X' V O _ _ _ Vp hN hp hOK hloc hAC hStd
    r₁ r₂ R₁ R₂ R D₁ D₂ hR₁ hR₂ h1
  obtain ⟨RB, hRB₁, hRB₂, hRBπ, hRBR, -⟩ :=
    hBP K K' p κ red t F₀ X' V hloc R₁ R₂ R D₁.toNaturalChartAtPoint.toGradedChartAtPoint D₂.toNaturalChartAtPoint.toGradedChartAtPoint hR₁ hR₂ h1
  obtain ⟨_, _, eB, sB, φB, hW⟩ := hloc
  have hsnc : ∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R := by unfold Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase at hOK; exact hOK.2
  have hmono := hBM K p κ red eB mt sB t φB hW F₀ hsnc D₁.cB D₂.cB RB hRB₁ hRB₂ hRBπ
  obtain ⟨c'', ι, e, Ψ, fA, fS, hRef, hRB'', hfU, hf, hσι, hσΨ, hloc'', hcc⟩ :=
    hLLR K p κ red eB mt sB t φB hW F₀ D₁.cB D₂.cB RB hRB₁ hRB₂ hRBπ hmono
  obtain ⟨D, hD⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsUniquePartialDerivations p c''.n c''.S c''.C).1
  have hx : (((∏ m, D₁.cB.xA m ^ D₁.cB.C.α m : D₁.cB.A)) : K) ∈ F₀.π RB := by
    rw [D₁.cB.pi RB hRB₁]; exact Submodule.subset_span (Set.mem_singleton _)
  rw [c''.pi RB hRB''] at hx
  obtain ⟨r₀, hr₀⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨q'', hq'', hRq⟩ := id hRB''
  obtain ⟨a, b, hb, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hq'').1 (hRq ▸ r₀.2 : (r₀ : K) ∈ localizationAt c''.A q'')
  have hbU : IsUnitIn RB (b : K) := by rw [hRq]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hb
  obtain ⟨x₁, hx₁, hx₁ι⟩ := hσι _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent D₁.cB).symm
  have hrel : b * x₁ = a * ∏ m, c''.xA m ^ c''.C.α m := Subtype.ext (by
    show (b : K) * (x₁ : K) = (a : K) * (((∏ m, c''.xA m ^ c''.C.α m : c''.A)) : K)
    rw [hx₁, ← hr₀, Subalgebra.smul_def, smul_eq_mul, hab, ← mul_assoc, mul_div_cancel₀ _ hbU.2.1])
  obtain ⟨a₁, n, ha₁⟩ := hloc'' b b.2
  obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (D₁.cB.fch.ι a₁)
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (c''.fch.ι a)
  obtain ⟨a₁'', h1'', h2''⟩ := hσι a₁ s₁ hs₁
  obtain ⟨f'', hf1, hf2⟩ := hσι fA fS hf
  obtain ⟨wi, hwi⟩ := Ψ.wπ_unit.exists_right_inv
  have hkey : Ideal.Quotient.mk (Ideal.span {c''.C.definingEquation p}) (ι s₁ * ι (∏ m, D₁.cB.C.coord m ^ D₁.cB.C.α m)) =
      Ideal.Quotient.mk _ (sa * wi * ι fS ^ n * Ψ.Φ (∏ m, D₂.cB.C.coord m ^ D₂.cB.C.α m)) := by
    have e1 : a₁'' = b * f'' ^ n := Subtype.ext (by
      show (a₁'' : K) = (b : K) * (f'' : K) ^ n
      rw [h1'', hf1, ha₁])
    have e2 : sa * wi * ι fS ^ n * Ψ.Φ (∏ m, D₂.cB.C.coord m ^ D₂.cB.C.α m) =
        sa * ι fS ^ n * ∏ m, c''.C.coord m ^ c''.C.α m := by
      rw [Ψ.hπ]; linear_combination (sa * ι fS ^ n * ∏ m, c''.C.coord m ^ c''.C.α m) * hwi
    rw [e2, map_mul, map_mul, map_mul, map_pow, ← h2'', ← hx₁ι, hsa, ← hf2, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c'', ← map_pow,
      ← map_mul, ← map_mul, ← map_mul, e1]
    congr 1
    linear_combination (f'' ^ n) * hrel
  let Y : Matrix (Fin D₂.cB.n) (Fin c''.n) c''.S := fun i l =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := D₁.cB.C) (C'' := c''.C) ι e l * (sa * wi * ι fS ^ n) ^ N
  obtain ⟨h0, Jb', h', hA', hh, hh', hh'U, hJbeq⟩ := hJb K p D₁.cB c'' ι fA fS RB hRB₁ hfU hf hcc Y
  have ha₁U : IsUnitIn RB (a₁ : K) := by
    rw [← ha₁]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnitIn_mul hbU (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_pow hfU n)
  refine ⟨h0 * s₁ ^ N, fA * hA' * a₁ ^ N, fun i m => Jb' i (e.symm m), 1, ?_, ?_, ?_⟩
  · refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.reductionModPMonomial_eq_mk D₁.cB ?_).symm
    rw [hh, map_mul, map_mul, map_pow, hf, hh', hs₁, map_mul, map_mul, map_pow]
  · refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnitIn_algebraMap_of_forall_mem hRBR ?_
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnitIn_mul hfU hh'U) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_pow ha₁U N)
  intro hAC' P jP₁ τ₁ jP₂ τ₂ ϖ hP₁ hP₂ hU hϖ β β' hcong jb jb' hm₁ hm₂ hd₁ hd₂ Q τb j₂Q τQ hQ₁ hQ₂
  rw [map_mul] at hU
  have hU0 : IsUnit (jP₁ h0) := isUnit_of_mul_isUnit_left hU
  have hU1 : IsUnit (jP₁ (s₁ ^ N)) := isUnit_of_mul_isUnit_right hU
  have hfP : IsUnit (jP₁ fS) := by
    rw [hh, map_mul] at hU0; exact isUnit_of_mul_isUnit_left hU0
  obtain ⟨j'', hj''P, hj''ι, hj''v⟩ :=
    hEA K K' p O Vp t (IsScalarTower.toAlgHom k K K') D₁.cB c'' ι e fA fS hRef hf hσι hloc'' P jP₁ τ₁ hP₁ hfP
  subst hj''ι
  have hfQ : IsUnit (jb fS) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isUnit_of_isNear Vp hm₁.1 hd₁ hfP
  obtain ⟨jbb, hjbbQ, hjbbι, -⟩ :=
    hEA K K p O Vp t (AlgHom.id k K) D₁.cB c'' ι e fA fS hRef hf hσι hloc'' Q jb τb hQ₁ hfQ
  subst hjbbι
  have hd'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ c''.C j'' _ hj''P.2.1
  have hdb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ c''.C jbb _ hjbbQ.2.1
  have hFFι : ι (D₁.cB.C.definingEquation p) ∈ Ideal.span {c''.C.definingEquation p} := by
    obtain ⟨z, hz1, hz2⟩ := hσι 0 (D₁.cB.C.definingEquation p) (by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hz2, show z = 0 from Subtype.ext hz1, map_zero]
  have hsc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.isNear_refinement_of_isNear D₁.cB.C c''.C ι fS hFFι hcc j'' jbb hP₁.2.1 hQ₁.2.1 hjbbQ.2.1 hm₁.1 hfQ
  refine hCJ p O Vp D₁.cB.n D₂.cB.n c''.n D₁.cB.S D₂.cB.S c''.S hAC' D₁.cB.C D₂.cB.C c''.C ι e hRef Ψ D hD N
    j'' jbb jP₂ jb' j₂Q (jbb.comp ι) (τ₁ ∘ e) (τb ∘ e) τ₂ τQ β β' ϖ (ι (s₁ ^ N)) Y hN
    hj''P.2.1 hd'' hP₂.2.1 ?_ ?_ hU1 (hϖ.trans hj''v.symm) τ₁ hP₁.2.1 hϖ.symm ?_ (fun _ => Vp.le_one _)
    (fun _ => Vp.le_one _) hm₁ hm₂ hd₂ hjbbQ.2.1 hdb rfl hsc hQ₂.2.1 ?_
  · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.sub_logLift_mem_span_definingEquation D₂.cB c'' Ψ hσΨ _ P jP₂ j'' τ₂ _ hP₂ hj''P
  · intro i l
    have h2 := congrArg (· ^ N) hkey
    simp only [← map_pow] at h2
    rw [eq_comm, Ideal.Quotient.eq] at h2
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.prod_pow_mul_eq_prod_pow_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.prod_pow_mul_eq_prod_pow_pow, map_pow, map_pow, map_pow]
    convert Ideal.mul_mem_left _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.normalizedLogJacobian Ψ D i l *
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.refinementCoordFactor (C₁ := D₁.cB.C) (C'' := c''.C) ι e l) h2 using 1
    simp only [Y, mul_pow, map_pow]
    ring
  · intro i
    have h3 := hcong i
    rw [pow_one, ← Equiv.sum_comp e] at h3
    simp only [Equiv.symm_apply_apply, RingHom.comp_apply] at h3
    have hmod : ∀ z ∈ Ideal.span {(p : c''.S), ι D₁.cB.C.monomial}, WittVector.constantCoeff (j'' z) ∈ Ideal.span {ϖ} := by
      intro z hz
      obtain ⟨W, -, hW'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hP₁.2.1
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 hz
      obtain ⟨d, hd⟩ := Vp.dvd_of_le _ ϖ hϖ.ge
      rw [map_add, map_mul, map_mul, show j'' (ι D₁.cB.C.monomial) = _ from hW', map_natCast, map_add, map_mul, map_mul,
        map_natCast, CharP.cast_eq_zero, mul_zero, zero_add, map_mul,
        show WittVector.constantCoeff (WittVector.teichmuller p (∏ i, τ₁ i ^ D₁.cB.C.α i)) = _ from
          WittVector.teichmuller_coeff_zero p _, hd]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
    refine (Ideal.unit_mul_mem_iff_mem _ (hU0.map WittVector.constantCoeff)).1 ?_
    have h4 := Ideal.sum_mem (Ideal.span {ϖ}) (t := Finset.univ)
      (fun l _ => Ideal.mul_mem_right (β (e l)) _ (hmod _ (hJbeq i l)))
    convert Ideal.add_mem _ h3 h4 using 1
    simp only [RingHom.comp_apply, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.NearnessEstimates.sub_logLift_mem_span_definingEquation D₂.cB c'' Ψ hσΨ (AlgHom.id k K) Q j₂Q jbb τQ _ hQ₂ hjbbQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
