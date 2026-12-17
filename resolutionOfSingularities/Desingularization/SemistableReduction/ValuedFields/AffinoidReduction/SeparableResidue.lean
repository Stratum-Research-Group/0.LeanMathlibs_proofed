import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ResidueSubfield
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def valuationSubringInclusion : stalk P →+* P where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

lemma valuationSubringInclusion_apply (a : stalk P) : valuationSubringInclusion a = (a : P) := rfl

lemma separable_mem_residueSubfield {K' L : Subfield P}
    (hprim : ∀ x ∈ L, ∀ g : Polynomial P, (∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) →
      ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ K', ‖x - c‖ < 1)
    (z : stalk P) (hz : (z : P) ∈ L) (hs : IsSeparable (restrictedSubring K') (restriction z)) : restriction z ∈ restrictedSubring K' := by
  classical
  set f := minpoly (restrictedSubring K') (restriction z) with hf
  have hc : ∀ i, ∃ a : stalk P, (a : P) ∈ K' ∧ restriction a = (f.coeff i : IsLocalRing.ResidueField (stalk P)) :=
    fun i => (f.coeff i).2
  choose a haK ha using hc
  let gO : Polynomial (stalk P) := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (a i)
  have hcoef : ∀ i, gO.coeff i = if i ∈ Finset.range (f.natDegree + 1) then a i else 0 := by
    intro i
    simp only [gO, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
  have hgO : gO.map (IsLocalRing.residue (stalk P)) =
      f.map (algebraMap (restrictedSubring K') (IsLocalRing.ResidueField (stalk P))) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hcoef]
    split_ifs with hi
    · exact ha i
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
      simp only [Finset.mem_range, not_lt] at hi
      omega
  let g : Polynomial P := gO.map valuationSubringInclusion
  have hgc : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, norm_le_one _⟩
    rw [hcoef]; split_ifs
    · exact haK i
    · exact K'.zero_mem
  have hev : ∀ q : Polynomial (stalk P), (q.map valuationSubringInclusion).eval (z : P) = ((q.eval z : stalk P) : P) := by
    intro q
    rw [Polynomial.eval_map, show (z : P) = valuationSubringInclusion z from rfl, Polynomial.eval₂_at_apply]; rfl
  have hres : ∀ q : Polynomial (stalk P), restriction (q.eval z) = (q.map (IsLocalRing.residue (stalk P))).eval (restriction z) := by
    intro q
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have h1 : ‖g.eval (z : P)‖ < 1 := by
    rw [hev, ← residue_eq_zero_iff, hres, hgO, Polynomial.eval_map_algebraMap, hf, minpoly.aeval]
  have h2 : ‖(Polynomial.derivative g).eval (z : P)‖ = 1 := by
    rw [Polynomial.derivative_map, hev, ← residue_ne_zero_iff]
    change restriction _ ≠ 0
    rw [hres, ← Polynomial.derivative_map, hgO, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨c, hcK, hzc⟩ := hprim _ hz g hgc (norm_le_one z) h1 h2
  have hc1 : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - (z : P)) (z : P)
    rw [sub_add_cancel, norm_sub_rev] at this
    exact this.trans (max_le hzc.le (norm_le_one z))
  have : restriction z = restriction (⟨c, mem_integers.2 hc1⟩ : stalk P) := (residue_eq_iff _ _).2 hzc
  rw [this]; exact residue_mem_residueSubfield _ hcK

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
