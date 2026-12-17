import Desingularization.LogResolution.AdditivePolynomials.ClosureExtensionEquiv
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def IsSupportedBelow (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (IsSupportedBelow j I) := by unfold IsSupportedBelow; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrictBase (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

noncomputable def restrictFiber (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

lemma restrictBase_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrictBase hj I m = I (Fin.castLE hj m) := rfl

lemma restrictFiber_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : restrictFiber I m = I m.1 := rfl

lemma mapDomain_castLE_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩
    exact h y.2

lemma mapDomain_val_apply (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩
    exact h y.2

lemma mapDomain_restrictBase_add_mapDomain_val (hj : j ≤ n) (I : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) + Finsupp.mapDomain Subtype.val (restrictFiber (j := j) I) = I := by
  ext x
  rw [Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_val_apply]
  by_cases h : (x : ℕ) < j
  · rw [dif_pos h, dif_neg (by omega), add_zero, restrictBase_apply]; rfl
  · rw [dif_neg h, dif_pos (by omega), zero_add, restrictFiber_apply]

lemma mapDomain_restrictBase (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsSupportedBelow j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrictBase_mapDomain (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m
  rw [restrictBase_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma isSupportedBelow_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsSupportedBelow j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at this
  obtain ⟨a, _, rfl⟩ := this
  exact a.2

lemma prod_X_castLE_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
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

lemma coeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (baseToAll hj f) = if IsSupportedBelow j I then coeff (restrictBase hj I) f else 0 := by
  classical
  unfold baseToAll
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
      = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE_eq_monomial, coeff_monomial]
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
    exact hI (isSupportedBelow_mapDomain_castLE hj d)

lemma coeff_mapDomain_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (baseToAll hj f) = coeff d f := by
  rw [coeff_baseToAll, if_pos (isSupportedBelow_mapDomain_castLE hj d), restrictBase_mapDomain]

noncomputable def baseInclusionAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := substAlgHom (hasSubst_X_castLE (P := P) hj)

lemma baseInclusionAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseInclusionAlgHom hj f = baseToAll hj f := by
  rw [baseInclusionAlgHom, coe_substAlgHom]; rfl

lemma baseToAll_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f * g) = baseToAll hj f * baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, map_mul, baseInclusionAlgHom_apply, baseInclusionAlgHom_apply]

lemma baseToAll_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f + g) = baseToAll hj f + baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, map_add, baseInclusionAlgHom_apply, baseInclusionAlgHom_apply]

lemma baseToAll_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f - g) = baseToAll hj f - baseToAll hj g := by
  rw [← baseInclusionAlgHom_apply, map_sub, baseInclusionAlgHom_apply, baseInclusionAlgHom_apply]

lemma baseToAll_C (hj : j ≤ n) (c : P) : baseToAll hj (C c) = C c := by
  rw [← baseInclusionAlgHom_apply]
  have : (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c := rfl
  rw [this, AlgHom.commutes]; rfl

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
      rw [← coeff_mapDomain_baseToAll hj f d]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_baseToAll hj hf) _

lemma coeff_eq_coeff_mapDomain_add_mapDomain (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (fiberCoeff hj F I) = coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) F :=
  rfl

lemma fiberCoeff_baseToAll_zero (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : fiberCoeff hj (baseToAll hj f) 0 = f := by
  ext J
  rw [coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero, coeff_mapDomain_baseToAll]

lemma baseToAll_fiberCoeff_zero_of_varsSubset (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) :
    baseToAll hj (fiberCoeff hj F 0) = F := by
  ext I
  rw [coeff_baseToAll]
  split_ifs with hI
  · rw [coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero, mapDomain_restrictBase hj hI]
  · by_contra h
    apply hI
    intro m hm
    exact hF I (Ne.symm h) m hm

lemma eq_of_baseToAll_eq (hj : j ≤ n) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : baseToAll hj f = baseToAll hj g) : f = g := by
  rw [← fiberCoeff_baseToAll_zero hj f, ← fiberCoeff_baseToAll_zero hj g, h]

lemma fiberCoeff_add (hj : j ≤ n) (F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (F + G) I = fiberCoeff hj F I + fiberCoeff hj G I := by
  ext J
  simp [coeff_eq_coeff_mapDomain_add_mapDomain]

lemma fiberCoeff_C_zero (hj : j ≤ n) (c : P) : fiberCoeff hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) 0 = C c := by
  rw [← baseToAll_C hj c, fiberCoeff_baseToAll_zero]

lemma fiberCoeff_X_castLE_zero (hj : j ≤ n) (m : Fin j) : fiberCoeff hj (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) 0 = X m := by
  have : (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (X m) := by
    unfold baseToAll
    rw [subst_X (hasSubst_X_castLE hj)]
  rw [this, fiberCoeff_baseToAll_zero]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
