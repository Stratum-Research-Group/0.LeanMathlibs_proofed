import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormFunctionTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TubePointToTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.localSeminorm_algebraMap_eq_one_of_ne_zero {kf Kf : Type u} [Field kf] [Field Kf] [Algebra kf Kf]
    (w : LocalSeminorm kf Kf) (a : kf) (ha : a ≠ 0) : w.v (algebraMap kf Kf a) = 1 := by
  have hx := w.R.algebraMap_mem a
  have hy := w.R.algebraMap_mem a⁻¹
  have hm := w.mul _ hx _ hy
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, w.one] at hm
  have t1 := w.triv a
  have t2 := w.triv a⁻¹
  rcases t1.lt_or_eq with h | h
  · nlinarith [mul_le_mul_of_nonneg_left t2 (w.nonneg (algebraMap kf Kf a))]
  · exact h
end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_prime_eq_uniformizer_mul (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) : ∃ z : D.R, ((p : ℕ) : K) = ((D.πR : D.R) : K) * (z : K) := by
  set X : D.S := D.C.monomial with hX
  have hFF : Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (D.C.definingEquation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hp : D.ι (p : D.R) = Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) (X * D.C.g) := by
    rw [map_natCast]
    have : D.C.definingEquation p = (p : D.S) - X * D.C.g := rfl
    rw [this, map_sub, sub_eq_zero, map_natCast] at hFF
    exact hFF
  obtain ⟨x, y, hxy⟩ := (D.modπ 1).1 D.C.g
  have e1 : D.ι ((p : D.R) - D.πR * x) = Ideal.Quotient.mk _ (X ^ 1 * (X * y)) := by
    rw [map_sub, map_mul, hp, D.hπ, ← hX]
    have : D.ι x = Ideal.Quotient.mk _ D.C.g - Ideal.Quotient.mk _ (X ^ 1 * y) := by rw [← hxy]; ring
    rw [this]; simp only [map_mul, map_pow]; ring
  obtain ⟨z, hz⟩ := (D.modπ 1).2 _ ⟨X * y, e1⟩
  refine ⟨x + z, ?_⟩
  have : (p : D.R) = D.πR * (x + z) := by rw [pow_one] at hz; linear_combination hz
  have := congrArg (fun r : D.R => (r : K)) this
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_eq_uniformizer_mul_of_not_isUnit (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (c : Λ) (hc : ¬ IsUnit c) :
    ∃ z : D.R, algebraMap Λ K c = ((D.πR : D.R) : K) * (z : K) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (D.algebraMap_mem_span_uniformizer_of_not_isUnit c hc)
  refine ⟨z, ?_⟩
  have := congrArg (fun r : D.R => (r : K)) hz
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at this
  rw [← this, mul_comm]

end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field kb] [CharP kb p] [Field Kb]
  [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_param_eq_uniformizer_mul {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (i : Fin m) :
    ∃ z : D.R, algebraMap Λ K (t i) = ((D.πR : D.R) : K) * (z : K) := by
  refine exists_eq_uniformizer_mul_of_not_isUnit D (t i) fun hu => ?_
  have hmem : t i ∈ IsLocalRing.maximalIdeal Λ := by
    rw [hB.maxl]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact (IsLocalRing.mem_maximalIdeal _).1 hmem hu
end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_zero (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  unfold untiltNorm
  refine le_antisymm ?_ bot_le
  exact csInf_le (OrderBot.bddBelow _) ⟨0, show (0 : WittVector p O) ∈
    Ideal.span ({WittVector.teichmuller p 0, ξ} : Set (WittVector p O)) from Ideal.zero_mem _, map_zero _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.chartDistance_self (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j = 0 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  simp only [sub_self, untiltNorm_zero, zero_div]
  exact Finset.sup_bot _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.isNear_self (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j :=
  ⟨0, by rw [V.v.map_zero]; exact zero_lt_one, fun s => by
    rw [RingHom.comp_apply, sub_self]; exact Ideal.zero_mem _⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
