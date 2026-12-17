import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RestrictVars
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SeminormPointLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyCharts
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace BallRepresentatives.RestrictedVariables

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_inv {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn R F)
    (hu : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (constantCoeff F)) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn R F⁻¹ := by
  classical
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs
    · exact hu.2.2
    · refine R.mul_mem (R.neg_mem hu.2.2) (Subalgebra.sum_mem _ fun x _ => ?_)
      split_ifs with h
      · exact R.mul_mem (hF x.1) (ih x.2 h)
      · exact R.zero_mem

theorem preservesSubalgebra_localizationAt {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K)
    (hA : ∀ a ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ a)) : q.PreservesSubalgebra (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P) := by
  intro f hf
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SeminormPoints.mem_localizationAt_iff hP).1 hf
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
  have hAR : ∀ x ∈ A, x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P :=
    fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hbinv : (b : K)⁻¹ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P :=
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩)
  have hc0 : constantCoeff (q.τ b) = b := q.id0 b
  have hinv : q.τ ((b : K)⁻¹) = (q.τ b)⁻¹ := by
    have h1 : q.τ ((b : K)⁻¹) * q.τ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
    have h2 : q.τ b * (q.τ b)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [hc0]; exact hb0)
    calc q.τ ((b : K)⁻¹) = q.τ ((b : K)⁻¹) * (q.τ b * (q.τ b)⁻¹) := by rw [h2, mul_one]
      _ = (q.τ b)⁻¹ := by rw [← mul_assoc, h1, one_mul]
  have hu : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P) (constantCoeff (q.τ b)) := by
    rw [hc0]; exact ⟨hAR _ b.2, hb0, hbinv⟩
  have hcb : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P) (q.τ b) := fun d => hAR _ (hA _ b.2 d)
  have hca : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P) (q.τ a) := fun d => hAR _ (hA _ a.2 d)
  have hci := hasCoeffsIn_inv hcb hu
  intro d
  rw [div_eq_mul_inv, map_mul, hinv, coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hca x.1) (hci x.2)

end BallRepresentatives.RestrictedVariables

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
