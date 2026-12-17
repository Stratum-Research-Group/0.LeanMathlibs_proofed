import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

namespace Reparametrization
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := by
  by_cases h : (0 : K) ∈ w.R
  · exact (w.supp 0 h).2 (fun hu => hu.2.1 rfl)
  · exact absurd w.R.zero_mem h

theorem bddAbove_range_toFun_coeff {σ : Type} (w : SeminormPoint vk K) (R : Subalgebra vk.integer K) (hc : w.HasCenter R) (F : MvPowerSeries σ K)
    (hF : HasCoeffsIn (R : Set K) F) : BddAbove (Set.range fun d => w.v (coeff d F)) :=
  ⟨1, by rintro _ ⟨d, rfl⟩; exact (hc.2 _ (hF d)).1⟩

theorem gaussNorm_nonneg {σ : Type} (w : SeminormPoint vk K) (R : Subalgebra vk.integer K) (hc : w.HasCenter R) (F : MvPowerSeries σ K)
    (hF : HasCoeffsIn (R : Set K) F) : 0 ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F :=
  le_trans (w.nonneg (coeff 0 F)) (le_ciSup (bddAbove_range_toFun_coeff w R hc F hF) 0)

theorem mem_and_toFun_le_gaussNorm_of_mem_span {σ : Type} (w : SeminormPoint vk K) (R : Subalgebra vk.integer K) (hc : w.HasCenter R) (F : MvPowerSeries σ K)
    (hF : HasCoeffsIn (R : Set K) F) :
    ∀ x ∈ span R (Set.range fun d' => coeff d' F), x ∈ R ∧ w.v x ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F := by
  intro x hx
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d, rfl⟩ := hy
    exact ⟨hF d, le_ciSup (bddAbove_range_toFun_coeff w R hc F hF) d⟩
  | zero => exact ⟨R.zero_mem, by rw [toFun_zero]; exact gaussNorm_nonneg w R hc F hF⟩
  | add y z _ _ hy hz =>
    refine ⟨R.add_mem hy.1 hz.1, le_trans (w.add y (hc.1 hy.1) z (hc.1 hz.1)) (max_le hy.2 hz.2)⟩
  | smul r y _ hy =>
    have e : r • y = (r : K) * y := rfl
    rw [e]
    refine ⟨R.mul_mem r.2 hy.1, ?_⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hy.1)]
    have h1 := (hc.2 _ r.2).1
    have h2 := w.nonneg y
    nlinarith [hy.2]

end Reparametrization

namespace Reparametrization
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem linearCoeffMatrix_mul_eq_one_of_subst_subst (hA : CoeffSpanProperties vk) {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
    (cc : σ → MvPowerSeries σ' K) (c' : σ' → MvPowerSeries σ K)
    (h0 : ∀ j, constantCoeff (c' j) = 0) (hcc : ∀ i, constantCoeff (cc i) = 0)
    (hinv : ∀ F : MvPowerSeries σ K, subst c' (subst cc F) = F) :
    (Matrix.of fun i j => coeff (Finsupp.single j 1) (cc i) : Matrix σ σ' K) *
      (Matrix.of fun j m => coeff (Finsupp.single m 1) (c' j) : Matrix σ' σ K) = 1 := by
  ext i m
  have hs : HasSubst cc := ⟨fun s => by rw [hcc s]; exact IsNilpotent.zero, fun d => Set.toFinite _⟩
  have e1 : subst c' (cc i) = X i := by
    have := hinv (X i)
    rwa [subst_X hs] at this
  have e2 := (hA.subst_lin (K := K) (c := c') (cc i) m h0).2
  rw [e1, coeff_X] at e2
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [← e2]
  by_cases hm : i = m
  · subst hm; simp
  · rw [if_neg hm, if_neg]
    intro hh
    exact hm ((Finsupp.single_left_inj one_ne_zero).1 hh).symm

end Reparametrization

open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.Reparametrization in
theorem gaussNormCoeffSpanOfSubstReparam_of_gaussNormProperties {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk)
    (hS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.GaussNormCoeffSpanOfSubstReparam vk := by
  intro K _ _ R w hc σ σ' _ _ _ _ cc F hcc hF
  have hnc : HasCoeffsInWithoutConstant (R : Set K) cc := hcc
  have hspan : HasCoeffsIn (span R (Set.range fun d' => coeff d' F)) (subst cc F) :=
    hA.coefIn_subst hnc (fun d => Submodule.subset_span ⟨d, rfl⟩)
  refine ⟨?_, hspan, ?_⟩
  · have : Nonempty (σ' →₀ ℕ) := ⟨0⟩
    exact ciSup_le fun d => (mem_and_toFun_le_gaussNorm_of_mem_span w R hc F hF _ (hspan d)).2
  · rintro ⟨-, h, hdet⟩
    obtain ⟨c', hc', hinv⟩ := hS.inv (R := R) cc h.symm hnc hdet
    refine ⟨c', ⟨hc', h.symm, ?_⟩, fun G _ => hinv G⟩
    have hPQ := linearCoeffMatrix_mul_eq_one_of_subst_subst hA cc c' (fun j => (hc' j).2) (fun i => (hcc i).2) hinv
    set M : Matrix σ σ K := Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (cc i) with hM
    set N : Matrix σ σ K := (Matrix.of fun j m => coeff (Finsupp.single m 1) (c' j) : Matrix σ' σ K).submatrix h.symm id
    have hMN : M * N = 1 := by
      have : M = (Matrix.of fun i j => coeff (Finsupp.single j 1) (cc i) : Matrix σ σ' K).submatrix id h.symm := by
        ext i l; rfl
      rw [this, Matrix.submatrix_mul_equiv, hPQ]
      ext i l; simp [Matrix.one_apply]
    have hdN : Matrix.det N = (Matrix.of fun i l : σ' => coeff (Finsupp.single (h.symm.symm l) 1) (c' i)).det := by
      rw [← Matrix.det_submatrix_equiv_self h.symm]
      congr 1
      ext i l; simp [N]
    have hd1 : Matrix.det M * Matrix.det N = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    have hdN' : Matrix.det N = (Matrix.det M)⁻¹ := eq_inv_of_mul_eq_one_right hd1
    rw [← hdN, hdN']
    exact ⟨hdet.2.2, inv_ne_zero hdet.2.1, by rw [inv_inv]; exact hdet.1⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
