import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalExtension
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

variable {P : Type u} [NormedField P] {n j : ℕ}

def IsInRange (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (IsInRange j I) := by unfold IsInRange; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def residue (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

lemma restriction_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : residue hj I m = I (Fin.castLE hj m) := rfl

lemma map_restrict (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsInRange j I) :
    Finsupp.mapDomain (Fin.castLE hj) (residue hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restriction_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : residue hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m; rw [restriction_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma mem_range_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsInRange j (Finsupp.mapDomain (Fin.castLE hj) d) := by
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

lemma hasSubst_embed (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_embed (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) :
    coeff I (chartLift hj f) = if IsInRange j I then coeff (residue hj I) f else 0 := by
  classical
  unfold chartLift
  rw [coeff_subst (hasSubst_embed hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE, coeff_monomial]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (residue hj I)]
    · rw [if_pos (map_restrict hj hI)]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, restriction_map]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; rintro rfl; exact hI (mem_range_map hj d)

lemma coeff_embed_map (hj : j ≤ n) (f : series j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (chartLift hj f) = coeff d f := by
  rw [coeff_embed, if_pos (mem_range_map hj d), restriction_map]

noncomputable def liftHom (hj : j ≤ n) : series j P →ₐ[P] series n P := substAlgHom (hasSubst_embed (P := P) hj)

lemma liftHom_apply (hj : j ≤ n) (f : series j P) : liftHom hj f = chartLift hj f := by
  rw [liftHom, coe_substAlgHom]; rfl

lemma constantCoeff_embed (hj : j ≤ n) (f : series j P) : constantCoeff (chartLift hj f) = constantCoeff f := by
  have := coeff_embed_map (P := P) hj f 0
  simpa using this

lemma norm_coeff_embed_le (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (chartLift hj f)‖ ≤ C := by
  rw [coeff_embed]; split_ifs
  · exact hf _
  · simpa using hC

lemma isBounded_embed (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : IsBounded (chartLift hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_embed_le hj f I _ (le_max_right _ _) fun d => (hC d).trans (le_max_left _ _)⟩

lemma supNorm_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  apply le_antisymm
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_embed_le hj f I _ (SeriesComposition.supNorm_nonneg f) fun d => SeriesComposition.norm_coeff_le_supNorm hf d
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_embed_map hj f d]; exact SeriesComposition.norm_coeff_le_supNorm (isBounded_embed hj hf) _

lemma coeff_varChange (hj : j ≤ n) (F : series n P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (coordinateValuation hj F I) = coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma eq_embed_of_varsIn (hj : j ≤ n) {F : series n P} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) :
    F = chartLift hj (coordinateValuation hj F 0) := by
  ext I
  rw [coeff_embed]
  split_ifs with hI
  · rw [coeff_varChange, Finsupp.mapDomain_zero, add_zero, map_restrict hj hI]
  · by_contra hne
    exact hI fun m hm => hF I hne m hm

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
