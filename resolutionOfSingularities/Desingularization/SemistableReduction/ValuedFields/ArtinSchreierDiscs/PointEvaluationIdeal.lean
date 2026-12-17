import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.BasisExpansion
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P}

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

lemma coeff_zero : coeff hB (0 : series j P) = 0 :=
  hB.coeff_eq (fun _ => hasBoundedCoeffs_zero) (by simp [hB.map_zero])

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → series j P) (hf : ∀ i, IsBounded (f i)) :
    coeff hB (∑ i ∈ s, f i) = ∑ i ∈ s, coeff hB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB.coeff_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hB.coeff_add (hf a) (hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

lemma coeff_mul_eq_sum {u x : series j P} (hu : IsBounded u) (hx : IsBounded x) (i : Fin d) :
    coeff hB (u * x) i = ∑ l, coeff hB x l * coeff hB (u * bas l) i := by
  have hbl : ∀ l, IsBounded (u * bas l) := fun l => hasBoundedCoeffs_mul hu ⟨1, hB.int l⟩
  have key : u * x = ∑ l, subst w (coeff hB x l) * (u * bas l) := by
    conv_lhs => rw [hB.coeff_spec hx]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [key, hB.coeff_sum _ _ (fun l => hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_map (hB.coeff_bounded x l)) (hbl l)),
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hB.coeff_map_mul (hB.coeff_bounded x l) (hbl l)]

end IntegralBasis

variable (w) in
def generators (z : Fin j → P) : Set (bounded (Fin j) P) :=
  {x | ∃ c : series j P, IsBounded c ∧ (x : series j P) = subst w c ∧ evalAt z c = 0}

variable (w) in
noncomputable def vanishingIdeal (z : Fin j → P) : Ideal (bounded (Fin j) P) := Ideal.span (generators w z)

lemma evalAt_sum {z : Fin j → P} (hz : IsInDomain z) {ι : Type*} (s : Finset ι) (f : ι → series j P)
    (hf : ∀ i, IsBounded (f i)) : evalAt z (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      eval_add hz (hf a) (hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

namespace IntegralBasis
variable (hB : IntegralBasis w d bas)
include hB

lemma evalHom_mul {z : Fin j → P} (hz : IsInDomain z) {u x : series j P} (hu : IsBounded u) (hx : IsBounded x)
    (h : ∀ i, evalAt z (coeff hB x i) = 0) (i : Fin d) : evalAt z (coeff hB (u * x) i) = 0 := by
  rw [hB.coeff_mul_eq_sum hu hx,
    evalAt_sum hz _ _ fun l => hasBoundedCoeffs_mul (hB.coeff_bounded _ _) (hB.coeff_bounded _ _)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [eval_mul hz (hB.coeff_bounded _ _) (hB.coeff_bounded _ _), h l, zero_mul]

lemma evalHom_of_mem {z : Fin j → P} (hz : IsInDomain z) {x : bounded (Fin j) P} (hx : x ∈ vanishingIdeal w z) (i : Fin d) :
    evalAt z (coeff hB (x : series j P) i) = 0 := by
  induction hx using Submodule.span_induction generalizing i with
  | mem x hx =>
    obtain ⟨c, hc, hxc, hcz⟩ := hx
    rw [hxc, ← mul_one (subst w c), hB.coeff_map_mul hc hasBoundedCoeffs_one,
      eval_mul hz hc (hB.coeff_bounded _ _), hcz, zero_mul]
  | zero => simp [hB.coeff_zero, eval_zero]
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, hB.coeff_add x.2 y.2, Pi.add_apply,
      eval_add hz (hB.coeff_bounded _ _) (hB.coeff_bounded _ _), hx, hy, add_zero]
  | smul r x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact hB.evalHom_mul hz r.2 x.2 hx i

lemma sub_mem_vanishingIdeal {z : Fin j → P} (hz : IsInDomain z) {c : series j P} (hc : IsBounded c) :
    (⟨subst w c, hB.hasBoundedCoeffs_map hc⟩ : bounded (Fin j) P) - algebraMap P _ (evalAt z c) ∈ vanishingIdeal w z := by
  refine Ideal.subset_span ⟨c - C (evalAt z c), hasBoundedCoeffs_sub hc (hasBoundedCoeffs_C _), ?_, ?_⟩
  · rw [hB.map_sub hc (hasBoundedCoeffs_C _), hB.map_C]
    simp [algebraMap_powerSeries]
  · rw [eval_sub hz hc (hasBoundedCoeffs_C _), eval_C, sub_self]

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
