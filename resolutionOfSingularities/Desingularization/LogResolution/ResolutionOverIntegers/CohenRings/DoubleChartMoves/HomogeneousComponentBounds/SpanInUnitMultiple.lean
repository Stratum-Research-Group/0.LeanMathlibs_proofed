import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.GeneratorsUpToUnit

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  IsLocalRing

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.GeneratorsUpToUnit.ne_mul_of_linearIndependent_toCotangent {A : Type u} [CommRing A] [IsLocalRing A] {ι : Type*} (v : ι → maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun l => (maximalIdeal A).toCotangent (v l)))
    {i l : ι} (hil : l ≠ i) (c : A) (h : (v l : A) = c * v i) : False := by
  classical
  have e1 : v l = c • v i := Subtype.ext (by simpa [smul_eq_mul] using h)
  have e2 : (maximalIdeal A).toCotangent (v l) =
      (algebraMap A (ResidueField A) c) • (maximalIdeal A).toCotangent (v i) := by
    rw [e1, map_smul, algebraMap_smul]
  have key := linearIndependent_iff'.1 hli {l, i}
    (fun x => if x = l then 1 else - algebraMap A (ResidueField A) c) (by
      rw [Finset.sum_pair hil]
      simp [if_neg (Ne.symm hil), e2])
    l (Finset.mem_insert_self _ _)
  simp at key

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.GeneratorsUpToUnit.exists_isUnitIn_eq_mul_of_spanIn_eq (R : Subalgebra k K) {y z : K} (hy : y ≠ 0) (h : spanIn R {y} = spanIn R {z}) :
    ∃ u : K, IsUnitIn R u ∧ y = u * z := by
  have hy' : y ∈ spanIn R {z} := by rw [← h]; exact Submodule.subset_span rfl
  have hz' : z ∈ spanIn R {y} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy'
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz'
  change (a : K) * z = y at ha
  change (b : K) * y = z at hb
  have hab : (a : K) * b = 1 := by
    have hm : (a : K) * b * y = 1 * y := by rw [one_mul, mul_assoc, hb, ha]
    exact mul_right_cancel₀ hy hm
  have ha0 : (a : K) ≠ 0 := left_ne_zero_of_mul_eq_one hab
  refine ⟨a, ⟨a.2, ha0, ?_⟩, ha.symm⟩
  have hinv : (a : K)⁻¹ = b := inv_eq_of_mul_eq_one_right hab
  rw [hinv]
  exact b.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.GeneratorsUpToUnit
