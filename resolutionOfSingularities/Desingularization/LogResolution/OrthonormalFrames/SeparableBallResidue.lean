import Desingularization.LogResolution.OrthonormalFrames.BallResidue
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBallInclusion : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* P where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

lemma unitBallInclusion_apply (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : unitBallInclusion a = (a : P) := rfl

lemma ballResidue_mem_residueSubfield_of_isSeparable {K' L : Subfield P}
    (hprim : ∀ x ∈ L, ∀ g : Polynomial P, (∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) →
      ‖x‖ ≤ 1 → ‖g.eval x‖ < 1 → ‖(Polynomial.derivative g).eval x‖ = 1 → ∃ c ∈ K', ‖x - c‖ < 1)
    (z : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (hz : (z : P) ∈ L) (hs : IsSeparable (residueSubfield K') (ballResidue z)) : ballResidue z ∈ residueSubfield K' := by
  classical
  set f := minpoly (residueSubfield K') (ballResidue z) with hf
  have hc : ∀ i, ∃ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P, (a : P) ∈ K' ∧ ballResidue a = (f.coeff i : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
    fun i => (f.coeff i).2
  choose a haK ha using hc
  let gO : Polynomial (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (a i)
  have hcoef : ∀ i, gO.coeff i = if i ∈ Finset.range (f.natDegree + 1) then a i else 0 := by
    intro i
    simp only [gO, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
  have hgO : gO.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) =
      f.map (algebraMap (residueSubfield K') (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hcoef]
    split_ifs with hi
    · exact ha i
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
      simp only [Finset.mem_range, not_lt] at hi
      omega
  let g : Polynomial P := gO.map unitBallInclusion
  have hgc : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, norm_coe_le_one _⟩
    rw [hcoef]; split_ifs
    · exact haK i
    · exact K'.zero_mem
  have hev : ∀ q : Polynomial (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), (q.map unitBallInclusion).eval (z : P) = ((q.eval z : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) := by
    intro q
    rw [Polynomial.eval_map, show (z : P) = unitBallInclusion z from rfl, Polynomial.eval₂_at_apply]; rfl
  have hres : ∀ q : Polynomial (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P),
      ballResidue (q.eval z) = (q.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))).eval (ballResidue z) := by
    intro q
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have h1 : ‖g.eval (z : P)‖ < 1 := by
    rw [hev, ← ballResidue_eq_zero_iff, hres, hgO, Polynomial.eval_map_algebraMap, hf, minpoly.aeval]
  have h2 : ‖(Polynomial.derivative g).eval (z : P)‖ = 1 := by
    rw [Polynomial.derivative_map, hev, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one]
    change ballResidue _ ≠ 0
    rw [hres, ← Polynomial.derivative_map, hgO, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨c, hcK, hzc⟩ := hprim _ hz g hgc (norm_coe_le_one z) h1 h2
  have hc1 : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - (z : P)) (z : P)
    rw [sub_add_cancel, norm_sub_rev] at this
    exact this.trans (max_le hzc.le (norm_coe_le_one z))
  have : ballResidue z = ballResidue (⟨c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hc1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := (ballResidue_eq_iff _ _).2 hzc
  rw [this]; exact ballResidue_mem_residueSubfield _ hcK

end Desingularization.LogResolution.DeckTransformations.BallResidues
