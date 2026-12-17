import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable {P : Type u} [NormedField P] {n j : ℕ}

def IsSupportedBelow (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (IsSupportedBelow j I) := by unfold IsSupportedBelow; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrictBase (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

lemma restrictBase_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrictBase hj I m = I (Fin.castLE hj m) := rfl

lemma mapDomain_castLE_restrictBase (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsSupportedBelow j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrictBase_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m
  rw [restrictBase_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma isSupportedBelow_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsSupportedBelow j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have h := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at h
  obtain ⟨a, _, rfl⟩ := h
  exact a.2

lemma prod_X_castLE_pow_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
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

lemma coeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (baseToAll hj f) = if IsSupportedBelow j I then coeff (restrictBase hj I) f else 0 := by
  classical
  unfold baseToAll
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ,
      coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
        = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE_pow_eq_monomial, coeff_monomial]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrictBase hj I)]
    · rw [if_pos (mapDomain_castLE_restrictBase hj hI)]
    · intro d hd
      rw [if_neg]
      intro h
      apply hd
      rw [← h, restrictBase_mapDomain_castLE]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    rintro rfl
    exact hI (isSupportedBelow_mapDomain_castLE hj d)

lemma coeff_mapDomain_castLE_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (baseToAll hj f) = coeff d f := by
  rw [coeff_baseToAll, if_pos (isSupportedBelow_mapDomain_castLE hj d), restrictBase_mapDomain_castLE]

noncomputable def includeBaseAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := substAlgHom (hasSubst_X_castLE (P := P) hj)

lemma baseToAllHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : includeBaseAlgHom hj f = baseToAll hj f := by
  rw [includeBaseAlgHom, coe_substAlgHom]; rfl

lemma constantCoeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (baseToAll hj f) = constantCoeff f := by
  have h := coeff_mapDomain_castLE_baseToAll (P := P) hj f 0
  simpa using h

lemma norm_coeff_baseToAll_le (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (baseToAll hj f)‖ ≤ C := by
  rw [coeff_baseToAll]
  split_ifs
  · exact hf _
  · simpa using hC

lemma hasBoundedCoeffs_baseToAll (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_baseToAll_le hj f I _ (le_max_right _ _)
    fun d => (hC d).trans (le_max_left _ _)⟩

lemma supNorm_baseToAll (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_baseToAll_le hj f I _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_mapDomain_castLE_baseToAll hj f d]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_baseToAll hj hf) _

lemma coeff_fiberCoeff (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (fiberCoeff hj F I) =
      coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma eq_baseToAll_fiberCoeff_of_varsSubset (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    F = baseToAll hj (fiberCoeff hj F 0) := by
  ext I
  rw [coeff_baseToAll]
  split_ifs with hI
  · rw [coeff_fiberCoeff, Finsupp.mapDomain_zero, add_zero, mapDomain_castLE_restrictBase hj hI]
  · by_contra hne
    exact hI fun m hm => hF I hne m hm

lemma isSupportedBelow_add_single_iff (hj : j ≤ n) (I : Fin n →₀ ℕ) {m : Fin n} (hm : (m : ℕ) < j) :
    IsSupportedBelow j (I + Finsupp.single m 1) ↔ IsSupportedBelow j I := by
  classical
  constructor
  · intro h a ha
    apply h a
    rw [Finsupp.mem_support_iff] at ha ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  · intro h a ha
    rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at ha
    by_cases hI : I a = 0
    · rw [hI, zero_add, Finsupp.single_apply] at ha
      split_ifs at ha with e
      · rw [← e]; exact hm
      · exact absurd rfl ha
    · exact h a (Finsupp.mem_support_iff.2 hI)

lemma not_isSupportedBelow_add_single (I : Fin n →₀ ℕ) {m : Fin n} (hm : ¬ (m : ℕ) < j) :
    ¬ IsSupportedBelow j (I + Finsupp.single m 1) := fun h =>
  hm (h m (by rw [Finsupp.mem_support_iff]; simp))

lemma restrictBase_add_single (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) :
    restrictBase hj (I + Finsupp.single (Fin.castLE hj m) 1) = restrictBase hj I + Finsupp.single m 1 := by
  classical
  ext a
  simp only [restrictBase_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  congr 1
  by_cases h : m = a
  · subst h; simp
  · rw [if_neg (fun e => h (castLE_injective hj e)), if_neg h]

lemma formalPartialDeriv_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin n) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (baseToAll hj f) = if h : (m : ℕ) < j then baseToAll hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv ⟨m, h⟩ f) else 0 := by
  ext I
  split_ifs with h
  · have hm : Fin.castLE hj ⟨m, h⟩ = m := Fin.ext rfl
    show ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) (baseToAll hj f) =
      coeff I (baseToAll hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv ⟨m, h⟩ f))
    rw [coeff_baseToAll, coeff_baseToAll]
    by_cases hI : IsSupportedBelow j I
    · rw [if_pos ((isSupportedBelow_add_single_iff hj I h).2 hI), if_pos hI]
      conv_lhs => rw [← hm, restrictBase_add_single]
      show _ = ((restrictBase hj I ⟨m, h⟩ + 1 : ℕ) : P) * coeff (restrictBase hj I + Finsupp.single ⟨m, h⟩ 1) f
      rw [restrictBase_apply, hm]
    · rw [if_neg (fun h' => hI ((isSupportedBelow_add_single_iff hj I h).1 h')), if_neg hI, mul_zero]
  · show ((I m + 1 : ℕ) : P) * coeff (I + Finsupp.single m 1) (baseToAll hj f) = coeff I 0
    rw [coeff_baseToAll, if_neg (not_isSupportedBelow_add_single I h)]
    simp

end Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
