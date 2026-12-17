import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffNormLeOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

section
variable {η : SeminormPoint vk K} (hR : η.R = ⊤)

include hR in
theorem map_mem_boundedAlgebraicSeries (Θ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K) (hinj : Function.Injective Θ)
    (hpoly : (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ).map (AlgHom.restrictScalars vk.integer Θ) ≤
      (boundedAlgebraicSeriesAlgebra η σ').restrictScalars vk.integer)
    (hbd : ∀ F t, 0 ≤ t → (∀ d, η.v (coeff d F) ≤ t) → ∀ e, η.v (coeff e (Θ F)) ≤ t)
    {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) : Θ F ∈ boundedAlgebraicSeries η σ' := by
  obtain ⟨⟨t, -, hb⟩, G, hG0, hGc, hGe⟩ := hF
  have hb' : ∀ d, η.v (coeff d F) ≤ t := fun d => by
    have := hb d
    rwa [IsometricAutomorphisms.radiusPow_one, mul_one] at this
  have ht0 : 0 ≤ t := (η.nonneg _).trans (hb' 0)
  refine IsometricAutomorphisms.mem_boundedAlgebraicSeries_of_isAlgebraic (t := t) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩ ?_
  · rw [IsometricAutomorphisms.radiusPow_one, mul_one]
    exact hbd F t ht0 hb' d
  set B := polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ'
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
    (hpoly : (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ).map (AlgHom.restrictScalars vk.integer Θ) ≤
      (boundedAlgebraicSeriesAlgebra η σ').restrictScalars vk.integer)
    (hbd : ∀ F t, 0 ≤ t → (∀ d, η.v (coeff d F) ≤ t) → ∀ e, η.v (coeff e (Θ F)) ≤ t)
    {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : Θ F ∈ boundedAlgebraicSeriesAlgebra η σ' := by
  have : boundedAlgebraicSeriesAlgebra η σ ≤ (boundedAlgebraicSeriesAlgebra η σ').comap Θ :=
    Algebra.adjoin_le fun G hG => Algebra.subset_adjoin (map_mem_boundedAlgebraicSeries hR Θ hinj hpoly hbd hG)
  exact this hF
end

noncomputable def groupLaw (T : K) (ε : σ → Bool) (i : σ) : MvPowerSeries (σ ⊕ σ) K :=
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_groupLaw (T : K) (ε : σ → Bool) (i : σ) : constantCoeff (groupLaw T ε i) = 0 := by
  unfold groupLaw
  split_ifs <;> simp

theorem hasSubst_groupLaw [Finite σ] (T : K) (ε : σ → Bool) : HasSubst (groupLaw T ε) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_groupLaw T ε)

noncomputable def substInrZero : σ ⊕ σ → MvPowerSeries σ K := Sum.elim X (fun _ => 0)

theorem hasSubst_substInrZero [Finite σ] : HasSubst (substInrZero (σ := σ) (K := K)) :=
  hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp [substInrZero])

theorem subst_substInrZero_groupLaw [Finite σ] (T : K) (ε : σ → Bool) (i : σ) : subst (substInrZero (K := K)) (groupLaw T ε i) = (X i : MvPowerSeries σ K) := by
  have hz := hasSubst_substInrZero (σ := σ) (K := K)
  unfold groupLaw
  rw [subst_add hz, subst_add hz, subst_X hz, subst_X hz]
  split_ifs
  · rw [subst_mul hz, subst_mul hz, subst_C, subst_X hz, subst_X hz]
    simp [substInrZero]
  · rw [← coe_substAlgHom hz, map_zero]
    simp [substInrZero]

theorem subst_substInrZero_subst_groupLaw [Finite σ] (T : K) (ε : σ → Bool) (F : MvPowerSeries σ K) :
    subst (substInrZero (K := K)) (subst (groupLaw T ε) F) = F := by
  rw [subst_comp_subst_apply (hasSubst_groupLaw T ε) hasSubst_substInrZero]
  have : (fun s => subst substInrZero (groupLaw T ε s)) = (X : σ → MvPowerSeries σ K) := funext (subst_substInrZero_groupLaw T ε)
  rw [this, subst_self]
  rfl

section
variable [Finite σ] {η : SeminormPoint vk K} (hR : η.R = ⊤) (T : K) (hT : η.v T ≤ 1) (ε : σ → Bool)

noncomputable def substGroupLawAlgHom : MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ σ) K :=
  (substAlgHom (hasSubst_groupLaw T ε)).restrictScalars k

theorem substGroupLawAlgHom_apply (F : MvPowerSeries σ K) : substGroupLawAlgHom (k := k) T ε F = subst (groupLaw T ε) F := by
  simp [substGroupLawAlgHom]

theorem substGroupLawAlgHom_injective : Function.Injective (substGroupLawAlgHom (k := k) T ε) := by
  intro F G h
  rw [substGroupLawAlgHom_apply, substGroupLawAlgHom_apply] at h
  rw [← subst_substInrZero_subst_groupLaw T ε F, ← subst_substInrZero_subst_groupLaw T ε G, h]

include hR hT in
theorem coeffNormLeOne_groupLaw (i : σ) : CoeffNormLeOne η (groupLaw T ε i) := by
  unfold groupLaw
  refine coeffNormLeOne_add hR (coeffNormLeOne_add hR (coeffNormLeOne_X _) (coeffNormLeOne_X _)) ?_
  split_ifs
  · exact coeffNormLeOne_mul hR (coeffNormLeOne_mul hR (coeffNormLeOne_C hT) (coeffNormLeOne_X _)) (coeffNormLeOne_X _)
  · exact coeffNormLeOne_zero

include hR in
theorem coeffNormLeOne_substInrZero (s : σ ⊕ σ) : CoeffNormLeOne η (substInrZero (K := K) s) := by
  cases s
  · exact coeffNormLeOne_X _
  · exact coeffNormLeOne_zero

include hR hT in
theorem coeff_substGroupLawAlgHom_le (F : MvPowerSeries σ K) (t : ℝ) (ht : 0 ≤ t) (hF : ∀ d, η.v (coeff d F) ≤ t) (e) :
    η.v (coeff e (substGroupLawAlgHom (k := k) T ε F)) ≤ t := by
  rw [substGroupLawAlgHom_apply]
  exact coeff_subst_le_of_coeffNormLeOne hR (hasSubst_groupLaw T ε) (coeffNormLeOne_groupLaw hR T hT ε) ht hF e

include hR hT in
theorem gaussNorm_substGroupLawAlgHom {F : MvPowerSeries σ K} (hb : IsometricAutomorphisms.IsBoundedCoeff η F) : gaussNorm η (substGroupLawAlgHom (k := k) T ε F) = gaussNorm η F := by
  obtain ⟨t, ht0, ht⟩ := hb
  have hbS : IsometricAutomorphisms.IsBoundedCoeff η (substGroupLawAlgHom (k := k) T ε F) := ⟨t, ht0, coeff_substGroupLawAlgHom_le hR T hT ε F t ht0 ht⟩
  have hg0 : 0 ≤ gaussNorm η F := IsometricAutomorphisms.gaussNorm_nonneg F
  refine le_antisymm (IsometricAutomorphisms.gaussNorm_le fun e => ?_) (IsometricAutomorphisms.gaussNorm_le fun d => ?_)
  · exact coeff_substGroupLawAlgHom_le hR T hT ε F _ hg0 (IsometricAutomorphisms.le_gaussNorm ⟨t, ht0, ht⟩) e
  · calc η.v (coeff d F) = η.v (coeff d (subst (substInrZero (K := K)) (substGroupLawAlgHom (k := k) T ε F))) := by
          rw [substGroupLawAlgHom_apply, subst_substInrZero_subst_groupLaw]
      _ ≤ _ := coeff_subst_le_of_coeffNormLeOne hR hasSubst_substInrZero (coeffNormLeOne_substInrZero hR) (IsometricAutomorphisms.gaussNorm_nonneg _) (IsometricAutomorphisms.le_gaussNorm hbS) d

include hR in
theorem map_polynomialSubalgebra_substGroupLawAlgHom_le : (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ).map
    (AlgHom.restrictScalars vk.integer (substGroupLawAlgHom (k := k) T ε)) ≤ (boundedAlgebraicSeriesAlgebra η (σ ⊕ σ)).restrictScalars vk.integer := by
  rw [polynomialSubalgebra, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, (⟨y, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
  · show substGroupLawAlgHom (k := k) T ε (C y) ∈ boundedAlgebraicSeriesAlgebra η (σ ⊕ σ)
    rw [substGroupLawAlgHom_apply, subst_C]
    exact BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR y
  · show substGroupLawAlgHom (k := k) T ε (X i) ∈ boundedAlgebraicSeriesAlgebra η (σ ⊕ σ)
    rw [substGroupLawAlgHom_apply, subst_X (hasSubst_groupLaw T ε)]
    unfold groupLaw
    have hX := fun j => BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra (η := η) (k := k) hR (σ := σ ⊕ σ) j
    refine add_mem (add_mem (hX _) (hX _)) ?_
    split_ifs
    · exact mul_mem (mul_mem (BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR T) (hX _)) (hX _)
    · exact zero_mem _

include hR hT in
theorem substGroupLawAlgHom_mem_boundedAlgebraicSeriesAlgebra {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : substGroupLawAlgHom (k := k) T ε F ∈ boundedAlgebraicSeriesAlgebra η (σ ⊕ σ) :=
  map_mem_boundedAlgebraicSeriesAlgebra hR (substGroupLawAlgHom (k := k) T ε) (substGroupLawAlgHom_injective T ε) (map_polynomialSubalgebra_substGroupLawAlgHom_le hR T ε) (coeff_substGroupLawAlgHom_le hR T hT ε) hF

noncomputable def substGroupLawOnBoundedAlgebraic : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] boundedAlgebraicSeriesAlgebra η (σ ⊕ σ) :=
  ((substGroupLawAlgHom (k := k) T ε).comp (boundedAlgebraicSeriesAlgebra η σ).val).codRestrict _ fun x => substGroupLawAlgHom_mem_boundedAlgebraicSeriesAlgebra hR T hT ε x.2

theorem coe_substGroupLawOnBoundedAlgebraic (F : boundedAlgebraicSeriesAlgebra η σ) : (substGroupLawOnBoundedAlgebraic hR T hT ε F : MvPowerSeries (σ ⊕ σ) K) = substGroupLawAlgHom (k := k) T ε F.1 := rfl
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
