import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def SupportInBase (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (SupportInBase j I) := by unfold SupportInBase; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrictBase (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

noncomputable def restrictFrameIndex (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma restrictBase_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrictBase hj I m = I (Fin.castLE hj m) := rfl

lemma restrictFrameIndex_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : restrictFrameIndex I m = I m.1 := rfl

lemma mapDomain_castLE_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

lemma mapDomain_val_apply (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

lemma mapDomain_restrictBase_add_mapDomain_restrictFrameIndex (hj : j ≤ n) (I : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) + Finsupp.mapDomain Subtype.val (restrictFrameIndex (j := j) I) = I := by
  ext x
  rw [Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_val_apply]
  by_cases h : (x : ℕ) < j
  · rw [dif_pos h, dif_neg (by omega), add_zero, restrictBase_apply]; rfl
  · rw [dif_neg h, dif_pos (by omega), zero_add, restrictFrameIndex_apply]

lemma mapDomain_castLE_restrictBase (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : SupportInBase j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrictBase_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m; rw [restrictBase_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma supportInBase_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : SupportInBase j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at this
  obtain ⟨a, _, rfl⟩ := this
  exact a.2

lemma prod_X_castLE_pow_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_X_castLE (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (extendVars hj f) = if SupportInBase j I then coeff (restrictBase hj I) f else 0 := by
  classical
  unfold extendVars
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE_pow_eq_monomial, coeff_monomial]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrictBase hj I)]
    · rw [if_pos (mapDomain_castLE_restrictBase hj hI)]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, restrictBase_mapDomain_castLE]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; rintro rfl; exact hI (supportInBase_mapDomain_castLE hj d)

lemma coeff_mapDomain_castLE_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (extendVars hj f) = coeff d f := by
  rw [coeff_extendVars, if_pos (supportInBase_mapDomain_castLE hj d), restrictBase_mapDomain_castLE]

noncomputable def extendVarsAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := substAlgHom (hasSubst_X_castLE (P := P) hj)

lemma extendVarsAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVarsAlgHom hj f = extendVars hj f := by
  rw [extendVarsAlgHom, coe_substAlgHom]; rfl

lemma extendVars_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f * g) = extendVars hj f * extendVars hj g := by
  rw [← extendVarsAlgHom_apply, map_mul, extendVarsAlgHom_apply, extendVarsAlgHom_apply]

lemma extendVars_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f + g) = extendVars hj f + extendVars hj g := by
  rw [← extendVarsAlgHom_apply, map_add, extendVarsAlgHom_apply, extendVarsAlgHom_apply]

lemma extendVars_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f - g) = extendVars hj f - extendVars hj g := by
  rw [← extendVarsAlgHom_apply, map_sub, extendVarsAlgHom_apply, extendVarsAlgHom_apply]

lemma extendVars_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    extendVars hj (∑ i ∈ s, f i) = ∑ i ∈ s, extendVars hj (f i) := by
  rw [← extendVarsAlgHom_apply, map_sum]; simp only [extendVarsAlgHom_apply]

lemma extendVars_one (hj : j ≤ n) : extendVars hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  rw [← extendVarsAlgHom_apply, map_one]

lemma extendVars_zero (hj : j ≤ n) : extendVars hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← extendVarsAlgHom_apply, map_zero]

lemma norm_coeff_extendVars_le (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (extendVars hj f)‖ ≤ C := by
  rw [coeff_extendVars]; split_ifs
  · exact hf _
  · simpa using hC

lemma isBdd_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_extendVars_le hj f I _ (le_max_right _ _) fun d => (hC d).trans (le_max_left _ _)⟩

lemma supN_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_extendVars_le hj f I _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_mapDomain_castLE_extendVars hj f d]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_extendVars hj hf) _

lemma coeff_fiberCoeff_eq_coeff_add (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (frameCoeff hj F I) = coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma mapDomain_castLE_apply_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain (Fin.castLE hj) d (Fin.castLE hj m) = d m :=
  Finsupp.mapDomain_apply_of_injective (castLE_injective hj) d m

lemma mapDomain_val_apply_castLE (hj : j ≤ n) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain Subtype.val e (Fin.castLE hj m) = 0 := by
  rw [mapDomain_val_apply, dif_neg]; simp

lemma mapDomain_castLE_apply_frameIndex (hj : j ≤ n) (d : Fin j →₀ ℕ) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    Finsupp.mapDomain (Fin.castLE hj) d y.1 = 0 := by
  rw [mapDomain_castLE_apply, dif_neg]; have := y.2; omega

lemma mapDomain_val_apply_frameIndex (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : Finsupp.mapDomain Subtype.val e y.1 = e y :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective e y

lemma ext_of_eq_on_castLE_of_eq_on_frameIndex (hj : j ≤ n) {F G : Fin n →₀ ℕ} (h1 : ∀ m : Fin j, F (Fin.castLE hj m) = G (Fin.castLE hj m))
    (h2 : ∀ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, F y.1 = G y.1) : F = G := by
  ext x
  by_cases hx : (x : ℕ) < j
  · have : x = Fin.castLE hj ⟨x, hx⟩ := Fin.ext rfl
    rw [this]; exact h1 _
  · exact h2 ⟨x, by omega⟩

lemma apply_frameIndex_eq_zero_of_supportInBase {I : Fin n →₀ ℕ} (hI : SupportInBase j I) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : I y.1 = 0 := by
  by_contra h
  have := hI y.1 (Finsupp.mem_support_iff.2 h)
  have := y.2; omega

lemma fiberCoeff_extendVars_mul_eq_mul (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    frameCoeff hj (extendVars hj f * G) I = f * frameCoeff hj G I := by
  classical
  ext J
  rw [coeff_fiberCoeff_eq_coeff_add, coeff_mul, coeff_mul]
  set K := Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I with hK
  let φ : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) → (Fin n →₀ ℕ) × (Fin n →₀ ℕ) :=
    fun p => (Finsupp.mapDomain (Fin.castLE hj) p.1,
      Finsupp.mapDomain (Fin.castLE hj) p.2 + Finsupp.mapDomain Subtype.val I)
  have hφ : Set.InjOn φ ↑(Finset.HasAntidiagonal.antidiagonal J) := by
    intro p _ q _ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext (Finsupp.mapDomain_injective (castLE_injective hj) h.1)
      (Finsupp.mapDomain_injective (castLE_injective hj) (add_right_cancel h.2))
  have hsub : (Finset.HasAntidiagonal.antidiagonal J).image φ ⊆ Finset.HasAntidiagonal.antidiagonal K := by
    intro q hq
    simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [φ, hK, ← hp, Finsupp.mapDomain_add]; abel
  rw [← Finset.sum_subset hsub ?_, Finset.sum_image hφ]
  · apply Finset.sum_congr rfl; intro p _; simp only [φ]; rw [coeff_mapDomain_castLE_extendVars]; rfl
  · intro q hq hq'
    rw [coeff_extendVars]
    split_ifs with hR
    · exfalso; apply hq'
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hqc : ∀ m : Fin j, q.1 (Fin.castLE hj m) + q.2 (Fin.castLE hj m) = J m := fun m => by
        have := congrArg (fun F => F (Fin.castLE hj m)) hq
        simpa [hK, mapDomain_castLE_apply_castLE, mapDomain_val_apply_castLE] using this
      have hqy : ∀ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, q.2 y.1 = I y := fun y => by
        have := congrArg (fun F => F y.1) hq
        simp only [Finsupp.add_apply, hK, mapDomain_castLE_apply_frameIndex, mapDomain_val_apply_frameIndex, apply_frameIndex_eq_zero_of_supportInBase hR, zero_add] at this
        exact this
      rw [Finset.mem_image]
      refine ⟨(restrictBase hj q.1, J - restrictBase hj q.1), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]; ext m
        have := hqc m
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, restrictBase_apply]; omega
      · simp only [φ]
        refine Prod.ext (mapDomain_castLE_restrictBase hj hR) (ext_of_eq_on_castLE_of_eq_on_frameIndex hj (fun m => ?_) (fun y => ?_))
        · have := hqc m
          simp only [Finsupp.add_apply, mapDomain_castLE_apply_castLE, mapDomain_val_apply_castLE, Finsupp.tsub_apply, restrictBase_apply]; omega
        · simp only [Finsupp.add_apply, mapDomain_castLE_apply_frameIndex, mapDomain_val_apply_frameIndex, zero_add, hqy]
    · rw [zero_mul]

noncomputable def linearMapFiberCoeff (hj : j ≤ n) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P →ₗ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun F := frameCoeff hj F I
  map_add' F G := by ext J; simp only [coeff_fiberCoeff_eq_coeff_add, map_add]
  map_smul' c F := by ext J; simp only [coeff_fiberCoeff_eq_coeff_add, coeff_smul, RingHom.id_apply]

lemma linearMapFiberCoeff_apply (hj : j ≤ n) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : linearMapFiberCoeff hj I F = frameCoeff hj F I := rfl

lemma norm_coeff_fiberCoeff_le_supNorm (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    ‖coeff J (frameCoeff hj F I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
  rw [coeff_fiberCoeff_eq_coeff_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF _

lemma hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj F I) :=
  ⟨_, norm_coeff_fiberCoeff_le_supNorm hj hF I⟩

lemma supNorm_fiberCoeff_le_supNorm (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj F I) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (norm_coeff_fiberCoeff_le_supNorm hj hF I)

lemma coeff_eq_coeff_restrictBase_fiberCoeff (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ) :
    coeff K F = coeff (restrictBase hj K) (frameCoeff hj F (restrictFrameIndex K)) := by
  rw [coeff_fiberCoeff_eq_coeff_add, mapDomain_restrictBase_add_mapDomain_restrictFrameIndex]

lemma coeff_fiberAt_eq_evalTsum_fiberCoeff (hj : j ≤ n) (a : Fin j → P) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictFiberAt hj a F) = Desingularization.NonarchimedeanAnalysis.evalTsum a (frameCoeff hj F I) := rfl

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
