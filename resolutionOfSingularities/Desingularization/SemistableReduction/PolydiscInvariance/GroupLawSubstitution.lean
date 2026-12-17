import Desingularization.SemistableReduction.PolydiscInvariance.CoeffsNormLeOne
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤)

include hR in
theorem map_mem_boundedAlgebraicSeries (Θ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K) (hinj : Function.Injective Θ)
    (hpoly : (polynomialSubalgebra (⊤ : Subalgebra k K) σ).map Θ ≤ boundedAlgebraicSeriesAlgebra η σ')
    (hbd : ∀ F t, 0 ≤ t → (∀ d, η.v (coeff d F) ≤ t) → ∀ e, η.v (coeff e (Θ F)) ≤ t)
    {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) : Θ F ∈ boundedAlgebraicSeries η σ' := by
  obtain ⟨⟨t, -, hb⟩, G, hG0, hGc, hGe⟩ := hF
  have hb' : ∀ d, η.v (coeff d F) ≤ t := fun d => by
    have := hb d
    rwa [GaussNormIsometries.radiusPow_one, mul_one] at this
  have ht0 : 0 ≤ t := (η.nonneg _).trans (hb' 0)
  refine GaussNormIsometries.mem_boundedAlgebraicSeries_of_isBoundedOnPolydisc (t := t) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩ ?_
  · rw [GaussNormIsometries.radiusPow_one, mul_one]
    exact hbd F t ht0 hb' d
  set B := polynomialSubalgebra (⊤ : Subalgebra k K) σ'
  set A := Subalgebra.algebraicClosure B (MvPowerSeries σ' K)
  have hGl : G.map Θ.toRingHom ∈ Polynomial.lifts (algebraMap A (MvPowerSeries σ' K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, boundedAlgebraicSeriesAlgebra_le_algebraicClosure η (hpoly ⟨_, hGc n, rfl⟩)⟩, rfl⟩
  obtain ⟨q, hq⟩ := hGl
  rw [Polynomial.coe_mapRingHom] at hq
  have hA : IsAlgebraic A (Θ F) := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      apply hG0
      rw [Polynomial.map_zero] at hq
      exact (Polynomial.map_eq_zero_iff (f := Θ.toRingHom) hinj).1 hq.symm
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map]
      have := Polynomial.eval₂_at_apply (p := G) Θ.toRingHom F
      exact this.trans (by rw [hGe, map_zero])
  exact hA.restrictScalars B

include hR in
theorem map_mem_boundedAlgebraicSeriesAlgebra (Θ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K) (hinj : Function.Injective Θ)
    (hpoly : (polynomialSubalgebra (⊤ : Subalgebra k K) σ).map Θ ≤ boundedAlgebraicSeriesAlgebra η σ')
    (hbd : ∀ F t, 0 ≤ t → (∀ d, η.v (coeff d F) ≤ t) → ∀ e, η.v (coeff e (Θ F)) ≤ t)
    {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : Θ F ∈ boundedAlgebraicSeriesAlgebra η σ' := by
  have : boundedAlgebraicSeriesAlgebra η σ ≤ (boundedAlgebraicSeriesAlgebra η σ').comap Θ :=
    Algebra.adjoin_le fun G hG => Algebra.subset_adjoin (map_mem_boundedAlgebraicSeries hR Θ hinj hpoly hbd hG)
  exact this hF
end

noncomputable def groupLaw (T : K) (ε : σ → Bool) (i : σ) : MvPowerSeries (σ ⊕ σ) K :=
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_groupLaw (T : K) (ε : σ → Bool) (i : σ) : constantCoeff (groupLaw T ε i) = 0 := by
  unfold groupLaw; split_ifs <;> simp

theorem hasSubst_groupLaw [Finite σ] (T : K) (ε : σ → Bool) : HasSubst (groupLaw T ε) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_groupLaw T ε)

noncomputable def setSecondBlockZero : σ ⊕ σ → MvPowerSeries σ K := Sum.elim X (fun _ => 0)

theorem hasSubst_setSecondBlockZero [Finite σ] : HasSubst (setSecondBlockZero (σ := σ) (K := K)) :=
  hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp [setSecondBlockZero])

theorem subst_setSecondBlockZero_groupLaw [Finite σ] (T : K) (ε : σ → Bool) (i : σ) : subst (setSecondBlockZero (K := K)) (groupLaw T ε i) = (X i : MvPowerSeries σ K) := by
  have hz := hasSubst_setSecondBlockZero (σ := σ) (K := K)
  unfold groupLaw
  rw [subst_add hz, subst_add hz, subst_X hz, subst_X hz]
  split_ifs
  · rw [subst_mul hz, subst_mul hz, subst_C, subst_X hz, subst_X hz]; simp [setSecondBlockZero]
  · rw [← coe_substAlgHom hz, map_zero]; simp [setSecondBlockZero]

theorem subst_setSecondBlockZero_subst_groupLaw [Finite σ] (T : K) (ε : σ → Bool) (F : MvPowerSeries σ K) :
    subst (setSecondBlockZero (K := K)) (subst (groupLaw T ε) F) = F := by
  rw [subst_comp_subst_apply (hasSubst_groupLaw T ε) hasSubst_setSecondBlockZero]
  have : (fun s => subst setSecondBlockZero (groupLaw T ε s)) = (X : σ → MvPowerSeries σ K) := funext (subst_setSecondBlockZero_groupLaw T ε)
  rw [this, subst_self]; rfl

section
variable [Finite σ] {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) (T : K) (hT : η.v T ≤ 1) (ε : σ → Bool)

noncomputable def substGroupLaw : MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ σ) K :=
  (substAlgHom (hasSubst_groupLaw T ε)).restrictScalars k

theorem substGroupLaw_apply (F : MvPowerSeries σ K) : substGroupLaw (k := k) T ε F = subst (groupLaw T ε) F := by
  simp [substGroupLaw]

theorem substGroupLaw_injective : Function.Injective (substGroupLaw (k := k) T ε) := by
  intro F G h
  rw [substGroupLaw_apply, substGroupLaw_apply] at h
  rw [← subst_setSecondBlockZero_subst_groupLaw T ε F, ← subst_setSecondBlockZero_subst_groupLaw T ε G, h]

include hR hT in
theorem coeffsNormLeOne_groupLaw (i : σ) : CoeffsNormLeOne η (groupLaw T ε i) := by
  unfold groupLaw
  refine coeffsNormLeOne_add hR (coeffsNormLeOne_add hR (coeffsNormLeOne_X _) (coeffsNormLeOne_X _)) ?_
  split_ifs
  · exact coeffsNormLeOne_mul hR (coeffsNormLeOne_mul hR (coeffsNormLeOne_C hT) (coeffsNormLeOne_X _)) (coeffsNormLeOne_X _)
  · exact coeffsNormLeOne_zero

include hR in
theorem coeffsNormLeOne_setSecondBlockZero (s : σ ⊕ σ) : CoeffsNormLeOne η (setSecondBlockZero (K := K) s) := by
  cases s
  · exact coeffsNormLeOne_X _
  · exact coeffsNormLeOne_zero

include hR hT in
theorem toFun_coeff_substGroupLaw_le (F : MvPowerSeries σ K) (t : ℝ) (ht : 0 ≤ t) (hF : ∀ d, η.v (coeff d F) ≤ t) (e) :
    η.v (coeff e (substGroupLaw (k := k) T ε F)) ≤ t := by
  rw [substGroupLaw_apply]; exact toFun_coeff_subst_le hR (hasSubst_groupLaw T ε) (coeffsNormLeOne_groupLaw hR T hT ε) ht hF e

include hR hT in
theorem gaussNorm_substGroupLaw {F : MvPowerSeries σ K} (hb : GaussNormIsometries.BoundedCoeffs η F) : gaussNorm η (substGroupLaw (k := k) T ε F) = gaussNorm η F := by
  obtain ⟨t, ht0, ht⟩ := hb
  have hbS : GaussNormIsometries.BoundedCoeffs η (substGroupLaw (k := k) T ε F) := ⟨t, ht0, toFun_coeff_substGroupLaw_le hR T hT ε F t ht0 ht⟩
  have hg0 : 0 ≤ gaussNorm η F := GaussNormIsometries.gaussNorm_nonneg F
  refine le_antisymm (GaussNormIsometries.gaussNorm_le fun e => ?_) (GaussNormIsometries.gaussNorm_le fun d => ?_)
  · exact toFun_coeff_substGroupLaw_le hR T hT ε F _ hg0 (GaussNormIsometries.le_gaussNorm ⟨t, ht0, ht⟩) e
  · calc η.v (coeff d F) = η.v (coeff d (subst (setSecondBlockZero (K := K)) (substGroupLaw (k := k) T ε F))) := by
          rw [substGroupLaw_apply, subst_setSecondBlockZero_subst_groupLaw]
      _ ≤ _ := toFun_coeff_subst_le hR hasSubst_setSecondBlockZero (coeffsNormLeOne_setSecondBlockZero hR) (GaussNormIsometries.gaussNorm_nonneg _) (GaussNormIsometries.le_gaussNorm hbS) d

include hR in
theorem polynomialSubalgebra_map_substGroupLaw_le : (polynomialSubalgebra (⊤ : Subalgebra k K) σ).map (substGroupLaw (k := k) T ε) ≤ boundedAlgebraicSeriesAlgebra η (σ ⊕ σ) := by
  rw [polynomialSubalgebra, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, (⟨y, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
  · rw [substGroupLaw_apply, subst_C]; exact BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR y
  · rw [substGroupLaw_apply, subst_X (hasSubst_groupLaw T ε)]
    unfold groupLaw
    have hX := fun j => BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra (η := η) (k := k) hR (σ := σ ⊕ σ) j
    refine add_mem (add_mem (hX _) (hX _)) ?_
    split_ifs
    · exact mul_mem (mul_mem (BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR T) (hX _)) (hX _)
    · exact zero_mem _

include hR hT in
theorem substGroupLaw_mem_boundedAlgebraicSeriesAlgebra {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : substGroupLaw (k := k) T ε F ∈ boundedAlgebraicSeriesAlgebra η (σ ⊕ σ) :=
  map_mem_boundedAlgebraicSeriesAlgebra hR (substGroupLaw (k := k) T ε) (substGroupLaw_injective T ε) (polynomialSubalgebra_map_substGroupLaw_le hR T ε) (toFun_coeff_substGroupLaw_le hR T hT ε) hF

noncomputable def groupLawOnBoundedSeries : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] boundedAlgebraicSeriesAlgebra η (σ ⊕ σ) :=
  ((substGroupLaw (k := k) T ε).comp (boundedAlgebraicSeriesAlgebra η σ).val).codRestrict _ fun x => substGroupLaw_mem_boundedAlgebraicSeriesAlgebra hR T hT ε x.2

theorem coe_groupLawOnBoundedSeries (F : boundedAlgebraicSeriesAlgebra η σ) : (groupLawOnBoundedSeries hR T hT ε F : MvPowerSeries (σ ⊕ σ) K) = substGroupLaw (k := k) T ε F.1 := rfl
end

end Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
