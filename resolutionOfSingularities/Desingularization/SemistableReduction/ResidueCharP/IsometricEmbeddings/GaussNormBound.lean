import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type u} [Field κ]

theorem zero_coeff (h01 : ZeroAndOneEqSingle.{u}) (g : ℝ) : (0 : RealHahnSeriesField κ).coeff g = 0 := by
  rw [(h01 κ).1]; rfl

theorem coeff_finset_sum_of_coeff_eq_zero_below (hA : CoeffAddOfCoeffEqZeroBelow.{u}) (h01 : ZeroAndOneEqSingle.{u}) {ι : Type*} (s : Finset ι) (c : ι → RealHahnSeriesField κ) (l : ℝ)
    (hc : ∀ i ∈ s, ∀ h < l, (c i).coeff h = 0) :
    (∀ h < l, (∑ i ∈ s, c i).coeff h = 0) ∧ (∑ i ∈ s, c i).coeff l = ∑ i ∈ s, (c i).coeff l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun h _ => zero_coeff h01 h, zero_coeff h01 l⟩
  | insert i s hi ih =>
    have ih' := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have key := hA κ (c i) (∑ j ∈ s, c j) l (hc i (Finset.mem_insert_self _ _)) ih'.1
    exact ⟨key.1, by rw [key.2, ih'.2]⟩

theorem single_pow (h01 : ZeroAndOneEqSingle.{u}) (hS : SingleMulSingle.{u}) (g : ℝ) (a : κ) (n : ℕ) :
    (single g a : RealHahnSeriesField κ) ^ n = single ((n : ℝ) * g) (a ^ n) := by
  induction n with
  | zero => simp [(h01 κ).2]
  | succ n ih =>
    rw [pow_succ, ih, (hS κ), pow_succ]
    congr 1
    push_cast; ring

theorem prod_single (h01 : ZeroAndOneEqSingle.{u}) (hS : SingleMulSingle.{u}) {ι : Type*} (s : Finset ι) (G : ι → ℝ) (A : ι → κ) :
    ∏ i ∈ s, (single (G i) (A i) : RealHahnSeriesField κ) = single (∑ i ∈ s, G i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(h01 κ).2]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, (hS κ), Finset.sum_insert hi, Finset.prod_insert hi]

end

theorem gaussNormBoundOfAlgebraicIndependent_of_singleMulCoeffAdd (hA : CoeffAddOfCoeffEqZeroBelow.{u}) (h01 : ZeroAndOneEqSingle.{u}) (hS : SingleMulSingle.{u}) (hSingleMulCoeffAdd : SingleMulCoeffAdd.{u})
    (hne : NormCoefficientProperties.CoeffOrdNeZero.{u}) (hexp : NormCoefficientProperties.ExpNegLeNormOfCoeffNeZero.{u}) : GaussNormBoundOfAlgebraicIndependent.{u} := by
  intro κ _ L κ₁ hL m a g ha f I
  classical
  by_cases hI : f.coeff I = 0
  · rw [hI]; simp
  set wt : (Fin m →₀ ℕ) → ℝ := fun J => ∑ i, (J i : ℝ) * g i with hwt
  set F : (Fin m →₀ ℕ) → RealHahnSeriesField κ := fun J => ((f.coeff J : L) : RealHahnSeriesField κ) with hF
  set lev : (Fin m →₀ ℕ) → ℝ := fun J => (F J).order + wt J with hlev
  have hsupp : f.support.Nonempty := ⟨I, MvPolynomial.mem_support_iff.2 hI⟩
  obtain ⟨J₀, hJ₀, hmin⟩ := Finset.exists_min_image f.support lev hsupp
  set l := lev J₀ with hl
  have hmon : ∀ J : Fin m →₀ ℕ, ∏ i, (single (g i) (a i) : RealHahnSeriesField κ) ^ J i = single (wt J) (∏ i, a i ^ J i) := by
    intro J
    rw [← prod_single h01 hS]
    exact Finset.prod_congr rfl fun i _ => single_pow h01 hS _ _ _
  have hae : MvPolynomial.aeval (fun i => (single (g i) (a i) : RealHahnSeriesField κ)) f
      = ∑ J ∈ f.support, single (wt J) (∏ i, a i ^ J i) * F J := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hmon, mul_comm]; rfl
  have hcoef : ∀ J h, (single (wt J) (∏ i, a i ^ J i) * F J).coeff h
      = (∏ i, a i ^ J i) * (F J).coeff (h - wt J) := by
    intro J h
    have key := hSingleMulCoeffAdd κ (wt J) (h - wt J) (∏ i, a i ^ J i) (F J)
    rwa [add_sub_cancel] at key
  have hbelow : ∀ (x : RealHahnSeriesField κ) (h : ℝ), h < x.order → x.coeff h = 0 := fun x h hh =>
    RealHahnSeriesField.coeff_eq_zero_of_lt_order hh
  have hlow : ∀ J ∈ f.support, ∀ h < l, (single (wt J) (∏ i, a i ^ J i) * F J).coeff h = 0 := by
    intro J hJ h hh
    have h1 := hmin J hJ
    rw [hcoef, hbelow _ _ (by simp only [hlev] at h1 hl ⊢; linarith), mul_zero]
  have hd : ∀ J, (F J).coeff (l - wt J) ∈ κ₁ := by
    intro J
    by_cases hJ : J ∈ f.support
    · have h1 : l ≤ (F J).order + wt J := hmin J hJ
      rcases h1.lt_or_eq with h2 | h2
      · rw [hbelow _ _ (by linarith)]; exact κ₁.zero_mem
      · rw [show l - wt J = (F J).order by linarith]
        exact hL _ (f.coeff J).2
    · have hz : F J = 0 := by
        simp only [hF]; rw [MvPolynomial.notMem_support_iff.1 hJ]; rfl
      rw [hz, zero_coeff h01]; exact κ₁.zero_mem
  set P : MvPolynomial (Fin m) κ₁ :=
    ∑ J ∈ f.support, MvPolynomial.monomial J ⟨(F J).coeff (l - wt J), hd J⟩ with hP
  have hFJ₀ : F J₀ ≠ 0 := by
    intro h
    exact MvPolynomial.mem_support_iff.1 hJ₀ (Subtype.ext h)
  have hPne : P ≠ 0 := by
    intro h
    have h1 : P.coeff J₀ = ⟨(F J₀).coeff (l - wt J₀), hd J₀⟩ := by
      rw [hP, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' f.support J₀, if_pos hJ₀]
    rw [h, MvPolynomial.coeff_zero_apply] at h1
    have h2 : (F J₀).coeff (l - wt J₀) = 0 := (congrArg Subtype.val h1).symm
    rw [show l - wt J₀ = (F J₀).order by simp only [hl, hlev]; ring] at h2
    exact hne κ (F J₀) hFJ₀ h2
  have hPa : MvPolynomial.aeval a P
      = ∑ J ∈ f.support, (∏ i, a i ^ J i) * (F J).coeff (l - wt J) := by
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_comm]
    rfl
  have hsum := coeff_finset_sum_of_coeff_eq_zero_below hA h01 f.support
    (fun J => single (wt J) (∏ i, a i ^ J i) * F J) l hlow
  have hcl : (MvPolynomial.aeval (fun i => (single (g i) (a i) : RealHahnSeriesField κ)) f).coeff l ≠ 0 := by
    rw [hae, hsum.2]
    simp only [hcoef]
    rw [← hPa]
    exact fun h => hPne (algebraicIndependent_iff.1 ha P h)
  have h3 := hexp κ _ l hcl
  refine le_trans ?_ h3
  have hFI : F I ≠ 0 := fun h => hI (Subtype.ext h)
  have h4 : ‖F I‖ = Real.exp (-(F I).order) := by rw [RealHahnSeriesField.norm_def, if_neg hFI]
  change ‖F I‖ * Real.exp (-(wt I)) ≤ _
  rw [h4, ← Real.exp_add, Real.exp_le_exp]
  have hm := hmin I (MvPolynomial.mem_support_iff.2 hI)
  simp only [hlev] at hm hl
  linarith

theorem gaussNormBoundOfAlgebraicIndependent : GaussNormBoundOfAlgebraicIndependent.{u} :=
  gaussNormBoundOfAlgebraicIndependent_of_singleMulCoeffAdd coeffAddOfCoeffEqZeroBelow zeroAndOneEqSingle singleMulSingle singleMulCoeffAdd
    NormCoefficientProperties.coeffOrdNeZero NormCoefficientProperties.expNegLeNormOfCoeffNeZero

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
