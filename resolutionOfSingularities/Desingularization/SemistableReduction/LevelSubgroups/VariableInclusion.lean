import Desingularization.SemistableReduction.LevelSubgroups.IsometricDeckExtensions
import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

variable {P : Type u} [NormedField P] {n j : ℕ}

def IsSupportedBelow (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (IsSupportedBelow j I) := by unfold IsSupportedBelow; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrictBase (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

lemma restrictBase_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrictBase hj I m = I (Fin.castLE hj m) := rfl

lemma mapDomain_restrictBase (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsSupportedBelow j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrictBase_mapDomain (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m
  rw [restrictBase_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma isSupportedBelow_mapDomain (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsSupportedBelow j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have h := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at h
  obtain ⟨a, _, rfl⟩ := h
  exact a.2

lemma prod_X_castLE_pow (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih,
      Finsupp.prod_single_index (by simp), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_X_castLE (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (extendVars hj f) = if IsSupportedBelow j I then coeff (restrictBase hj I) f else 0 := by
  classical
  unfold extendVars
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ,
      coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
        = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE_pow, coeff_monomial]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrictBase hj I)]
    · rw [if_pos (mapDomain_restrictBase hj hI)]
    · intro d hd
      rw [if_neg]
      intro h
      apply hd
      rw [← h, restrictBase_mapDomain]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    rintro rfl
    exact hI (isSupportedBelow_mapDomain hj d)

lemma coeff_extendVars_mapDomain (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (extendVars hj f) = coeff d f := by
  rw [coeff_extendVars, if_pos (isSupportedBelow_mapDomain hj d), restrictBase_mapDomain]

noncomputable def includeVarsAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := substAlgHom (hasSubst_X_castLE (P := P) hj)

lemma includeVarsAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : includeVarsAlgHom hj f = extendVars hj f := by
  rw [includeVarsAlgHom, coe_substAlgHom]; rfl

lemma constantCoeff_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (extendVars hj f) = constantCoeff f := by
  have h := coeff_extendVars_mapDomain (P := P) hj f 0
  simpa using h

lemma norm_coeff_extendVars_le (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (extendVars hj f)‖ ≤ C := by
  rw [coeff_extendVars]
  split_ifs
  · exact hf _
  · simpa using hC

lemma isBdd_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_extendVars_le hj f I _ (le_max_right _ _)
    fun d => (hC d).trans (le_max_left _ _)⟩

lemma supN_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_extendVars_le hj f I _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_extendVars_mapDomain hj f d]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_extendVars hj hf) _

lemma coeff_fiberCoeff_eq_coeff_add (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (frameCoeff hj F I) =
      coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma eq_extendVars_of_varsSubset_lt (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    F = extendVars hj (frameCoeff hj F 0) := by
  ext I
  rw [coeff_extendVars]
  split_ifs with hI
  · rw [coeff_fiberCoeff_eq_coeff_add, Finsupp.mapDomain_zero, add_zero, mapDomain_restrictBase hj hI]
  · by_contra hne
    exact hI fun m hm => hF I hne m hm

end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
