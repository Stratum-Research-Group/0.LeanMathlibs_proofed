import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Subextensions
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def MemSubring (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (MemSubring j I) := by unfold MemSubring; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrict (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

noncomputable def restrictValuation (I : Fin n →₀ ℕ) : valuationVector n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma restrict_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrict hj I m = I (Fin.castLE hj m) := rfl

lemma restrictValuation_apply (I : Fin n →₀ ℕ) (m : valuationVector n j) : restrictValuation I m = I m.1 := rfl

lemma mapBounded_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

lemma mapValuation_apply (e : valuationVector n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : valuationVector n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

lemma decompose_eq (hj : j ≤ n) (I : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Fin.castLE hj) (restrict hj I) + Finsupp.mapDomain Subtype.val (restrictValuation (j := j) I) = I := by
  ext x
  rw [Finsupp.add_apply, mapBounded_apply, mapValuation_apply]
  by_cases h : (x : ℕ) < j
  · rw [dif_pos h, dif_neg (by omega), add_zero, restrict_apply]; rfl
  · rw [dif_neg h, dif_pos (by omega), zero_add, restrictValuation_apply]

lemma map_restrict (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : MemSubring j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrict hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrict_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrict hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m; rw [restrict_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma mem_subring_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : MemSubring j (Finsupp.mapDomain (Fin.castLE hj) d) := by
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
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_lift (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_lift (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) :
    coeff I (chartLift hj f) = if MemSubring j I then coeff (restrict hj I) f else 0 := by
  classical
  unfold chartLift
  rw [coeff_subst (hasSubst_lift hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE, coeff_monomial]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrict hj I)]
    · rw [if_pos (map_restrict hj hI)]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, restrict_map]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; rintro rfl; exact hI (mem_subring_map hj d)

lemma coeff_lift_map (hj : j ≤ n) (f : series j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (chartLift hj f) = coeff d f := by
  rw [coeff_lift, if_pos (mem_subring_map hj d), restrict_map]

noncomputable def liftHom (hj : j ≤ n) : series j P →ₐ[P] series n P := substAlgHom (hasSubst_lift (P := P) hj)

lemma liftHom_apply (hj : j ≤ n) (f : series j P) : liftHom hj f = chartLift hj f := by
  rw [liftHom, coe_substAlgHom]; rfl

lemma lift_sub (hj : j ≤ n) (f g : series j P) : chartLift hj (f - g) = chartLift hj f - chartLift hj g := by
  rw [← liftHom_apply, map_sub, liftHom_apply, liftHom_apply]

lemma norm_coeff_lift_le (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (chartLift hj f)‖ ≤ C := by
  rw [coeff_lift]; split_ifs
  · exact hf _
  · simpa using hC

lemma hasBoundedCoeffs_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : IsBounded (chartLift hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_lift_le hj f I _ (le_max_right _ _) fun d => (hC d).trans (le_max_left _ _)⟩

lemma coeff_rescale (hj : j ≤ n) (F : series n P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (coordinateValuation hj F I) = coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma lift_coeffValuation (hj : j ≤ n) {F : series n P} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) :
    chartLift hj (coordinateValuation hj F 0) = F := by
  ext I
  rw [coeff_lift]
  split_ifs with hI
  · rw [coeff_rescale, Finsupp.mapDomain_zero, add_zero, map_restrict hj hI]
  · by_contra h
    apply hI
    intro m hm
    exact hF I (Ne.symm h) m hm

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
