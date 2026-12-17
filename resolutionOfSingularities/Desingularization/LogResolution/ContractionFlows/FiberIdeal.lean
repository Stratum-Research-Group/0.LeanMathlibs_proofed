import Desingularization.LogResolution.ContractionFlows.BasisCoefficientsOfOne
open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma basisCoeffs_zero : basisCoeffs hB (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
  hB.basisCoeffs_eq_of_eq_sum (fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero) (by simp [hB.subst_zero])

lemma basisCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    basisCoeffs hB (∑ i ∈ s, f i) = ∑ i ∈ s, basisCoeffs hB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB.basisCoeffs_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hB.basisCoeffs_add (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

lemma basisCoeffs_mul_eq_sum {u x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs u) (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) (i : Fin d) :
    basisCoeffs hB (u * x) i = ∑ l, basisCoeffs hB x l * basisCoeffs hB (u * bas l) i := by
  have hbl : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (u * bas l) := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hu ⟨1, hB.int l⟩
  have key : u * x = ∑ l, subst w (basisCoeffs hB x l) * (u * bas l) := by
    conv_lhs => rw [hB.eq_sum_subst_basisCoeffs_mul hx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [key, hB.basisCoeffs_sum _ _ (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst (hB.hasBoundedCoeffs_basisCoeffs x l)) (hbl l)),
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hB.basisCoeffs_subst_mul (hB.hasBoundedCoeffs_basisCoeffs x l) (hbl l)]

end IsOrthonormalBasis

variable (w) in
def fiberIdealGenerators (z : Fin j → P) : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  {x | ∃ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c ∧ (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w c ∧ Desingularization.NonarchimedeanAnalysis.evalTsum z c = 0}

variable (w) in
noncomputable def fiberIdeal (z : Fin j → P) : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := Ideal.span (fiberIdealGenerators w z)

lemma evalTsum_sum_of_inOpenUnitPolydisc {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma evalTsum_basisCoeffs_mul_eq_zero {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {u x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs u) (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (h : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB x i) = 0) (i : Fin d) : Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (u * x) i) = 0 := by
  rw [hB.basisCoeffs_mul_eq_sum hu hx,
    evalTsum_sum_of_inOpenUnitPolydisc hz _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_basisCoeffs _ _) (hB.hasBoundedCoeffs_basisCoeffs _ _)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hB.hasBoundedCoeffs_basisCoeffs _ _) (hB.hasBoundedCoeffs_basisCoeffs _ _), h l, zero_mul]

lemma evalTsum_basisCoeffs_eq_zero_of_mem_fiberIdeal {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P} (hx : x ∈ fiberIdeal w z) (i : Fin d) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) = 0 := by
  induction hx using Submodule.span_induction generalizing i with
  | mem x hx =>
    obtain ⟨c, hc, hxc, hcz⟩ := hx
    rw [hxc, ← mul_one (subst w c), hB.basisCoeffs_subst_mul hc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz hc (hB.hasBoundedCoeffs_basisCoeffs _ _), hcz, zero_mul]
  | zero => simp [hB.basisCoeffs_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, hB.basisCoeffs_add x.2 y.2, Pi.add_apply,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hB.hasBoundedCoeffs_basisCoeffs _ _) (hB.hasBoundedCoeffs_basisCoeffs _ _), hx, hy, add_zero]
  | smul r x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact hB.evalTsum_basisCoeffs_mul_eq_zero hz r.2 x.2 hx i

lemma subst_sub_algebraMap_mem_fiberIdeal {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    (⟨subst w c, hB.hasBoundedCoeffs_subst hc⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ (Desingularization.NonarchimedeanAnalysis.evalTsum z c) ∈ fiberIdeal w z := by
  refine Ideal.subset_span ⟨c - C (Desingularization.NonarchimedeanAnalysis.evalTsum z c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), ?_, ?_⟩
  · rw [hB.subst_sub hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), hB.subst_C]
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_self]

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber
