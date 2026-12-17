import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeries
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientMap
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RestrictToVars
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TwistedTowers
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber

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

lemma norm_inv_const {j : ℕ} {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : IsBounded f⁻¹ ∧ f * f⁻¹ = 1 := by
  classical
  exact ⟨⟨_, norm_coeff_inv_le hf.1 hf.2⟩, MvPowerSeries.mul_inv_cancel _ hf.1⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

structure IntegralBasis (w : Fin j → series j P) (d : ℕ) (bas : Fin d → series j P) : Prop where
  w0 : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0
  int : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (bas i)
  span : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
    f = ∑ i, subst w (c i) * bas i
  orth : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
    supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i')

lemma basis_of_isQuotient {p : ℕ} {w : Fin j → series j P} (h : IsQuotient p w) :
    ∃ (d : ℕ) (bas : Fin d → series j P), IntegralBasis w d bas := by
  obtain ⟨h1, -, ⟨d, bas, hi, hs, ho⟩, -⟩ := h
  exact ⟨d, bas, ⟨h1, hi, hs, ho⟩⟩

namespace IntegralBasis
variable {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P} (hB : IntegralBasis w d bas)
include hB

lemma isAdmissible : IsAdmissible 0 w := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_zero_iff.2 hB.w0

lemma subst_eq (f : series j P) : subst w f = comparison w f :=
  (comp_eq_subst (fun m => (hB.w0 m).2) f).symm

lemma hasBoundedCoeffs_map {f : series j P} (hf : IsBounded f) : IsBounded (subst w f) := by
  rw [hB.subst_eq]; exact hasBoundedCoeffs_comp hB.isAdmissible le_rfl zero_le_one hf

lemma supNorm_map_le {f : series j P} (hf : IsBounded f) : supNorm (subst w f) ≤ supNorm f := by
  rw [hB.subst_eq]; exact supNorm_comp_le hB.isAdmissible le_rfl zero_le_one hf

lemma map_C (a : P) : subst w (C a : series j P) = C a := by rw [hB.subst_eq, comp_C]

lemma map_one : subst w (1 : series j P) = 1 := by rw [hB.subst_eq, comp_one]

lemma map_zero : subst w (0 : series j P) = 0 := by rw [hB.subst_eq, comp_zero]

lemma map_X (m : Fin j) : subst w (X m : series j P) = w m := by rw [hB.subst_eq, comp_X]

variable [CompleteSpace P]

lemma map_add {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) :
    subst w (f + g) = subst w f + subst w g := by
  simp only [hB.subst_eq]; exact comp_add hB.isAdmissible le_rfl zero_lt_one hf hg

lemma map_mul {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) :
    subst w (f * g) = subst w f * subst w g := by
  simp only [hB.subst_eq]; exact comp_mul hB.isAdmissible le_rfl zero_lt_one hf hg

lemma map_neg {f : series j P} (hf : IsBounded f) : subst w (-f) = -subst w f := by
  have := hB.map_add hf (hasBoundedCoeffs_neg hf)
  rw [add_neg_cancel, hB.map_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma map_sub {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) :
    subst w (f - g) = subst w f - subst w g := by
  rw [sub_eq_add_neg, hB.map_add hf (hasBoundedCoeffs_neg hg), hB.map_neg hg, ← sub_eq_add_neg]

lemma map_pow {f : series j P} (hf : IsBounded f) (n : ℕ) : subst w (f ^ n) = subst w f ^ n := by
  induction n with
  | zero => simp [hB.map_one]
  | succ n ih => rw [pow_succ, hB.map_mul (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma map_isConstant (f : series j P) : constantCoeff (subst w f) = constantCoeff f := by
  rw [hB.subst_eq, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse.constantCoeff_comp]
  simp only [(hB.w0 _).2]
  exact Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility.evalAt_zero f

lemma unique {c c' : Fin d → series j P} (hc : ∀ i, IsBounded (c i)) (hc' : ∀ i, IsBounded (c' i))
    (h : ∑ i, subst w (c i) * bas i = ∑ i, subst w (c' i) * bas i) : c = c' := by
  funext i
  have hd : ∀ i, IsBounded (c i - c' i) := fun i => hasBoundedCoeffs_sub (hc i) (hc' i)
  have h0 : ∑ i', subst w (c i' - c' i') * bas i' = 0 := by
    simp only [hB.map_sub (hc _) (hc' _), sub_mul, Finset.sum_sub_distrib, h, sub_self]
  have := hB.orth _ hd i
  rw [h0, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hd i) (le_antisymm this (supNorm_nonneg _)))

end IntegralBasis

open Classical in
noncomputable def coeff {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P} (hB : IntegralBasis w d bas)
    (f : series j P) : Fin d → series j P :=
  if h : IsBounded f then (hB.span f h).choose else 0

namespace IntegralBasis
variable {w : Fin j → series j P} {d : ℕ} {bas : Fin d → series j P} (hB : IntegralBasis w d bas)
include hB

lemma coeff_bounded (f : series j P) (i : Fin d) : IsBounded (coeff hB f i) := by
  unfold coeff; split_ifs with h
  · exact (hB.span f h).choose_spec.1 i
  · exact hasBoundedCoeffs_zero

lemma coeff_spec {f : series j P} (hf : IsBounded f) : f = ∑ i, subst w (coeff hB f i) * bas i := by
  unfold coeff; rw [dif_pos hf]; exact (hB.span f hf).choose_spec.2

variable [CompleteSpace P]

lemma coeff_eq {f : series j P} {c : Fin d → series j P} (hc : ∀ i, IsBounded (c i))
    (h : f = ∑ i, subst w (c i) * bas i) : coeff hB f = c := by
  have hf : IsBounded f := by
    rw [h]; exact hasBoundedCoeffs_sum _ _ fun i _ => hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_map (hc i)) ⟨1, hB.int i⟩
  exact hB.unique (hB.coeff_bounded f) hc ((hB.coeff_spec hf).symm.trans h)

lemma coeff_add {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) :
    coeff hB (f + g) = coeff hB f + coeff hB g := by
  refine hB.coeff_eq (fun i => hasBoundedCoeffs_add (hB.coeff_bounded f i) (hB.coeff_bounded g i)) ?_
  conv_lhs => rw [hB.coeff_spec hf, hB.coeff_spec hg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, hB.map_add (hB.coeff_bounded f i) (hB.coeff_bounded g i), add_mul]

lemma coeff_map_mul {g f : series j P} (hg : IsBounded g) (hf : IsBounded f) :
    coeff hB (subst w g * f) = fun i => g * coeff hB f i := by
  refine hB.coeff_eq (fun i => hasBoundedCoeffs_mul hg (hB.coeff_bounded f i)) ?_
  conv_lhs => rw [hB.coeff_spec hf]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.map_mul hg (hB.coeff_bounded f i), mul_assoc]

lemma coeff_basis (l : Fin d) : coeff hB (bas l) = fun i => if i = l then 1 else 0 := by
  refine hB.coeff_eq (fun i => by split_ifs; exacts [hasBoundedCoeffs_one, hasBoundedCoeffs_zero]) ?_
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [if_neg hi, hB.map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ l) h), if_pos rfl, hB.map_one, one_mul]

end IntegralBasis
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ConstantFiber
