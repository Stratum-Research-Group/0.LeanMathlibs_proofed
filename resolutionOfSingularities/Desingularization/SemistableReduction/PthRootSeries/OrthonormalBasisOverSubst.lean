import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.CoefficientCloseness
import Desingularization.SemistableReduction.TaylorPolydiscs.IsometricCoefficientMap
import Desingularization.SemistableReduction.PthRootSeries.BaseEmbedding
import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTowerDefinitions
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_inv_le [DecidableEq σ] {f : MvPowerSeries σ P} (h0 : constantCoeff f ≠ 0)
    (hf : ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖) (n : σ →₀ ℕ) :
    ‖coeff n f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv]
    · rw [norm_mul, norm_neg, norm_inv]
      have hc : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 h0
      refine mul_le_of_le_one_right (inv_nonneg.2 hc.le) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
      split_ifs with hx2
      · rw [norm_mul]
        calc ‖coeff x.1 f‖ * ‖coeff x.2 f⁻¹‖ ≤ ‖constantCoeff f‖ * ‖constantCoeff f‖⁻¹ :=
              mul_le_mul (hf _) (ih _ hx2) (norm_nonneg _) hc.le
          _ = 1 := mul_inv_cancel₀ hc.ne'
      · simp

lemma isBounded_inv_and_mul_inv_of_hasConstantNorm {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f⁻¹ ∧ f * f⁻¹ = 1 := by
  classical
  exact ⟨⟨_, norm_coeff_inv_le hf.1 hf.2⟩, MvPowerSeries.mul_inv_cancel _ hf.1⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

structure IsOrthonormalBasisOverSubst (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : ℕ) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  w0 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0
  int : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)
  span : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    f = ∑ i, subst w (c i) * bas i
  orth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
    Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i')

lemma exists_isOrthonormalBasisOverSubst_of_isQuotient {p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) :
    ∃ (d : ℕ) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsOrthonormalBasisOverSubst w d bas := by
  obtain ⟨h1, -, ⟨d, bas, hi, hs, ho⟩, -⟩ := h
  exact ⟨d, bas, ⟨h1, hi, hs, ho⟩⟩

namespace IsOrthonormalBasisOverSubst
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB : IsOrthonormalBasisOverSubst w d bas)
include hB

lemma admissible_zero : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.admissible_zero_iff.2 hB.w0

lemma subst_eq_comp (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst w f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w f :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hB.w0 m).2) f).symm

lemma isBounded_subst {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w f) := by
  rw [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hB.admissible_zero le_rfl zero_le_one hf

lemma supNorm_subst_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (subst w f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hB.admissible_zero le_rfl zero_le_one hf

lemma subst_C (a : P) : subst w (C a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C a := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma subst_one : subst w (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]

lemma subst_zero : subst w (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

lemma subst_X (m : Fin j) : subst w (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = w m := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

variable [CompleteSpace P]

lemma subst_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    subst w (f + g) = subst w f + subst w g := by
  simp only [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hB.admissible_zero le_rfl zero_lt_one hf hg

lemma subst_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    subst w (f * g) = subst w f * subst w g := by
  simp only [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hB.admissible_zero le_rfl zero_lt_one hf hg

lemma subst_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : subst w (-f) = -subst w f := by
  have := hB.subst_add hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf)
  rw [add_neg_cancel, hB.subst_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma subst_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    subst w (f - g) = subst w f - subst w g := by
  rw [sub_eq_add_neg, hB.subst_add hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hg), hB.subst_neg hg, ← sub_eq_add_neg]

lemma subst_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) : subst w (f ^ n) = subst w f ^ n := by
  induction n with
  | zero => simp [hB.subst_one]
  | succ n ih => rw [pow_succ, hB.subst_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma constantCoeff_subst (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (subst w f) = constantCoeff f := by
  rw [hB.subst_eq_comp, Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian.constantCoeff_comp_eq_evalAt]
  simp only [(hB.w0 _).2]
  exact Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions.evalAt_zero f

lemma eq_of_sum_subst_mul_eq {c c' : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) (hc' : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c' i))
    (h : ∑ i, subst w (c i) * bas i = ∑ i, subst w (c' i) * bas i) : c = c' := by
  funext i
  have hd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i - c' i) := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hc i) (hc' i)
  have h0 : ∑ i', subst w (c i' - c' i') * bas i' = 0 := by
    simp only [hB.subst_sub (hc _) (hc' _), sub_mul, Finset.sum_sub_distrib, h, sub_self]
  have := hB.orth _ hd i
  rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hd i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)))

end IsOrthonormalBasisOverSubst

open Classical in
noncomputable def basisCoeffs {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB : IsOrthonormalBasisOverSubst w d bas)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f then (hB.span f h).choose else 0

namespace IsOrthonormalBasisOverSubst
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB : IsOrthonormalBasisOverSubst w d bas)
include hB

lemma isBounded_basisCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin d) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (basisCoeffs hB f i) := by
  unfold basisCoeffs; split_ifs with h
  · exact (hB.span f h).choose_spec.1 i
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero

lemma eq_sum_basisCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : f = ∑ i, subst w (basisCoeffs hB f i) * bas i := by
  unfold basisCoeffs; rw [dif_pos hf]; exact (hB.span f hf).choose_spec.2

variable [CompleteSpace P]

lemma basisCoeffs_eq_of_eq_sum {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i))
    (h : f = ∑ i, subst w (c i) * bas i) : basisCoeffs hB f = c := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
    rw [h]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.isBounded_subst (hc i)) ⟨1, hB.int i⟩
  exact hB.eq_of_sum_subst_mul_eq (hB.isBounded_basisCoeffs f) hc ((hB.eq_sum_basisCoeffs hf).symm.trans h)

lemma basisCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    basisCoeffs hB (f + g) = basisCoeffs hB f + basisCoeffs hB g := by
  refine hB.basisCoeffs_eq_of_eq_sum (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hB.isBounded_basisCoeffs f i) (hB.isBounded_basisCoeffs g i)) ?_
  conv_lhs => rw [hB.eq_sum_basisCoeffs hf, hB.eq_sum_basisCoeffs hg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, hB.subst_add (hB.isBounded_basisCoeffs f i) (hB.isBounded_basisCoeffs g i), add_mul]

lemma basisCoeffs_subst_mul {g f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    basisCoeffs hB (subst w g * f) = fun i => g * basisCoeffs hB f i := by
  refine hB.basisCoeffs_eq_of_eq_sum (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg (hB.isBounded_basisCoeffs f i)) ?_
  conv_lhs => rw [hB.eq_sum_basisCoeffs hf]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.subst_mul hg (hB.isBounded_basisCoeffs f i), mul_assoc]

lemma basisCoeffs_basis (l : Fin d) : basisCoeffs hB (bas l) = fun i => if i = l then 1 else 0 := by
  refine hB.basisCoeffs_eq_of_eq_sum (fun i => by split_ifs; exacts [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]) ?_
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [if_neg hi, hB.subst_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ l) h), if_pos rfl, hB.subst_one, one_mul]

end IsOrthonormalBasisOverSubst
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
