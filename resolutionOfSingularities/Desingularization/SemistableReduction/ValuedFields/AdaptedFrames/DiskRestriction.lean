import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable {P : Type u} [NormedField P] {n j : ℕ}

def IsInDisk (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableIsInDisk (I : Fin n →₀ ℕ) : Decidable (IsInDisk j I) := by unfold IsInDisk; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restriction (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

lemma restrict_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restriction hj I m = I (Fin.castLE hj m) := rfl

lemma map_restrict (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsInDisk j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restriction hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrict_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : restriction hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m; rw [restrict_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma mem_range_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsInDisk j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at this
  obtain ⟨a, _, rfl⟩ := this
  exact a.2

lemma prod_X_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e) =
      MvPowerSeries.monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih,
      Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_shift (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_shift (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) :
    coeff I (chartLift hj f) = if IsInDisk j I then coeff (restriction hj I) f else 0 := by
  classical
  unfold chartLift
  rw [coeff_subst (hasSubst_shift hj)]
  have hterm : ∀ d : Fin j →₀ ℕ,
      coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE, coeff_monomial]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restriction hj I)]
    · rw [if_pos (map_restrict hj hI)]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, restrict_map]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; rintro rfl; exact hI (mem_range_map hj d)

lemma coeff_shift_map (hj : j ≤ n) (f : series j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (chartLift hj f) = coeff d f := by
  rw [coeff_shift, if_pos (mem_range_map hj d), restrict_map]

noncomputable def liftHom (hj : j ≤ n) : series j P →ₐ[P] series n P := substAlgHom (hasSubst_shift (P := P) hj)

lemma liftHom_apply (hj : j ≤ n) (f : series j P) : liftHom hj f = chartLift hj f := by
  rw [liftHom, coe_substAlgHom]; rfl

lemma constantCoeff_shift (hj : j ≤ n) (f : series j P) : constantCoeff (chartLift hj f) = constantCoeff f := by
  have := coeff_shift_map (P := P) hj f 0
  simpa using this

lemma norm_coeff_shift_le (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (chartLift hj f)‖ ≤ C := by
  rw [coeff_shift]; split_ifs
  · exact hf _
  · simpa using hC

lemma hasBoundedCoeffs_shift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : IsBounded (chartLift hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_shift_le hj f I _ (le_max_right _ _)
    fun d => (hC d).trans (le_max_left _ _)⟩

lemma supNorm_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  apply le_antisymm
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_shift_le hj f I _ (SeriesComposition.supNorm_nonneg f) fun d => SeriesComposition.norm_coeff_le_supNorm hf d
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_shift_map hj f d]; exact SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_shift hj hf) _

lemma coeff_variableChange (hj : j ≤ n) (F : series n P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (coordinateValuation hj F I) =
      coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma eq_shift_of_vars_subset (hj : j ≤ n) {F : series n P} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) :
    F = chartLift hj (coordinateValuation hj F 0) := by
  ext I
  rw [coeff_shift]
  split_ifs with hI
  · rw [coeff_variableChange, Finsupp.mapDomain_zero, add_zero, map_restrict hj hI]
  · by_contra hne
    exact hI fun m hm => hF I hne m hm

lemma mem_range_add_single (hj : j ≤ n) (I : Fin n →₀ ℕ) {m : Fin n} (hm : (m : ℕ) < j) :
    IsInDisk j (I + Finsupp.single m 1) ↔ IsInDisk j I := by
  classical
  constructor
  · intro h a ha
    apply h a
    rw [Finsupp.mem_support_iff] at ha ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]; omega
  · intro h a ha
    rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at ha
    by_cases hI : I a = 0
    · rw [hI, zero_add, Finsupp.single_apply] at ha
      split_ifs at ha with e
      · rw [← e]; exact hm
      · exact absurd rfl ha
    · exact h a (Finsupp.mem_support_iff.2 hI)

lemma not_mem_range_add_single (I : Fin n →₀ ℕ) {m : Fin n} (hm : ¬ (m : ℕ) < j) :
    ¬ IsInDisk j (I + Finsupp.single m 1) := fun h =>
  hm (h m (by rw [Finsupp.mem_support_iff]; simp))

lemma restrict_add_single (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) :
    restriction hj (I + Finsupp.single (Fin.castLE hj m) 1) = restriction hj I + Finsupp.single m 1 := by
  classical
  ext a
  simp only [restrict_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  congr 1
  by_cases h : m = a
  · subst h; simp
  · rw [if_neg (fun e => h (castLE_injective hj e)), if_neg h]

lemma partialDerivative_shift (hj : j ≤ n) (f : series j P) (m : Fin n) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (chartLift hj f) = if h : (m : ℕ) < j then chartLift hj (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing ⟨m, h⟩ f) else 0 := by
  ext I
  split_ifs with h
  · have hm : Fin.castLE hj ⟨m, h⟩ = m := Fin.ext rfl
    show ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) (chartLift hj f) =
      coeff I (chartLift hj (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing ⟨m, h⟩ f))
    rw [coeff_shift, coeff_shift]
    by_cases hI : IsInDisk j I
    · rw [if_pos ((mem_range_add_single hj I h).2 hI), if_pos hI]
      conv_lhs => rw [← hm, restrict_add_single]
      show _ = ((restriction hj I ⟨m, h⟩ + 1 : ℕ) : P) * coeff (restriction hj I + Finsupp.single ⟨m, h⟩ 1) f
      rw [restrict_apply, hm]
    · rw [if_neg (fun h' => hI ((mem_range_add_single hj I h).1 h')), if_neg hI, mul_zero]
  · show ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) (chartLift hj f) = coeff I 0
    rw [coeff_shift, if_neg (not_mem_range_add_single I h)]; simp

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
