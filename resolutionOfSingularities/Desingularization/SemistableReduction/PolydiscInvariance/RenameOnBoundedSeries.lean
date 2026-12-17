import Desingularization.SemistableReduction.PolydiscInvariance.BoundedAlgebraicSeriesBasic
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {n m : ℕ}

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (e : Fin n ↪ Fin m)

theorem coeff_rename_eq_or_eq_zero (F : MvPowerSeries (Fin n) K) (x : Fin m →₀ ℕ) :
    (∃ d, x = Finsupp.embDomain e d ∧ coeff x (rename e F) = coeff d F) ∨ coeff x (rename e F) = 0 := by
  by_cases h : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d, rfl⟩ := h
    left
    refine ⟨d, (Finsupp.embDomain_eq_mapDomain e d).symm, ?_⟩
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
  · right
    exact coeff_rename_eq_zero _ _ h

theorem hasCoeffsIn_rename {S : Set K} (h0 : (0 : K) ∈ S) {F : MvPowerSeries (Fin n) K} (hF : HasCoeffsIn S F) :
    HasCoeffsIn S (rename e F) := fun x => by
  rcases coeff_rename_eq_or_eq_zero e F x with ⟨d, -, h⟩ | h
  · rw [h]
    exact hF d
  · rw [h]
    exact h0

theorem hasCoeffsIn_of_hasCoeffsIn_rename {S : Set K} {F : MvPowerSeries (Fin n) K} (hF : HasCoeffsIn S (rename e F)) :
    HasCoeffsIn S F := fun d => by
  have := hF (Finsupp.embDomain e d)
  rwa [coeff_embDomain_rename] at this

theorem toFun_coeff_rename_le (hR : η.R = ⊤) {F : MvPowerSeries (Fin n) K} {t : ℝ} (ht : ∀ d, η.v (coeff d F) ≤ t) :
    ∀ x, η.v (coeff x (rename e F)) ≤ t := fun x => by
  rcases coeff_rename_eq_or_eq_zero e F x with ⟨d, -, h⟩ | h
  · rw [h]
    exact ht d
  · rw [h, toFun_zero hR]
    exact (η.nonneg _).trans (ht 0)

noncomputable def renameAlgHom : MvPowerSeries (Fin n) K →ₐ[k] MvPowerSeries (Fin m) K :=
  (rename (R := K) e).restrictScalars k

theorem renameAlgHom_apply (F : MvPowerSeries (Fin n) K) : renameAlgHom (k := k) e F = rename e F := rfl

theorem map_renameAlgHom_polynomialSubalgebra_le (S : Subalgebra k K) : (polynomialSubalgebra S (Fin n)).map (renameAlgHom (k := k) e) ≤ polynomialSubalgebra S (Fin m) := by
  rw [polynomialSubalgebra, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨F, (⟨c, hc, rfl⟩ | ⟨j, rfl⟩), rfl⟩
  · rw [renameAlgHom_apply, rename_C]
    exact Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)
  · rw [renameAlgHom_apply, rename_X]
    exact X_mem_polynomialSubalgebra _ _

theorem rename_mem_polynomialSubalgebra (S : Subalgebra k K) {F : MvPowerSeries (Fin n) K} (hF : F ∈ polynomialSubalgebra S (Fin n)) :
    rename e F ∈ polynomialSubalgebra S (Fin m) :=
  map_renameAlgHom_polynomialSubalgebra_le (k := k) e S ⟨F, hF, rfl⟩

theorem rename_mem_boundedAlgebraicSeries (hR : η.R = ⊤) {F : MvPowerSeries (Fin n) K} (hF : F ∈ boundedAlgebraicSeries η (Fin n)) :
    rename e F ∈ boundedAlgebraicSeries η (Fin m) := by
  obtain ⟨⟨t, ht⟩, G, hG, hc, he⟩ := hF
  refine mem_boundedAlgebraicSeries_of_eval_eq_zero hR t (toFun_coeff_rename_le e hR ((isBoundedOnPolydisc_one_iff hR).1 ht)) (G.map (rename e).toRingHom)
    ((Polynomial.map_ne_zero_iff (rename_injective e)).2 hG) (fun i => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact rename_mem_polynomialSubalgebra e _ (hc i)
  · rw [Polynomial.eval_map]
    have := Polynomial.eval₂_at_apply (p := G) (rename (R := K) e).toRingHom F
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    rw [this, he, map_zero]

theorem rename_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) {F : MvPowerSeries (Fin n) K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin n)) :
    rename e F ∈ boundedAlgebraicSeriesAlgebra η (Fin m) := by
  have h : (boundedAlgebraicSeriesAlgebra η (Fin n)).map (renameAlgHom (k := k) e) ≤ boundedAlgebraicSeriesAlgebra η (Fin m) := by
    rw [boundedAlgebraicSeriesAlgebra, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨F, hF, rfl⟩
    exact Algebra.subset_adjoin (rename_mem_boundedAlgebraicSeries e hR hF)
  exact h ⟨F, hF, rfl⟩

theorem gaussNorm_rename (hR : η.R = ⊤) (F : MvPowerSeries (Fin n) K) : gaussNorm η (rename e F) = gaussNorm η F := by
  unfold gaussNorm
  by_cases hb : BddAbove (Set.range fun d => η.v (coeff d F))
  · obtain ⟨t, ht⟩ := hb
    have ht' : ∀ d, η.v (coeff d F) ≤ t := fun d => ht ⟨d, rfl⟩
    have hb' : BddAbove (Set.range fun x => η.v (coeff x (rename e F))) :=
      ⟨t, by rintro _ ⟨x, rfl⟩; exact toFun_coeff_rename_le e hR ht' x⟩
    have hb0 : BddAbove (Set.range fun d => η.v (coeff d F)) := ⟨t, by rintro _ ⟨d, rfl⟩; exact ht' d⟩
    apply le_antisymm
    · refine ciSup_le fun x => ?_
      rcases coeff_rename_eq_or_eq_zero e F x with ⟨d, -, h⟩ | h
      · rw [h]
        exact le_ciSup hb0 d
      · rw [h, toFun_zero hR]
        exact (η.nonneg _).trans (le_ciSup hb0 0)
    · refine ciSup_le fun d => ?_
      have := le_ciSup hb' (Finsupp.embDomain e d)
      rwa [coeff_embDomain_rename] at this
  · have hb' : ¬ BddAbove (Set.range fun x => η.v (coeff x (rename e F))) := by
      rintro ⟨t, ht⟩
      apply hb
      refine ⟨t, ?_⟩
      rintro _ ⟨d, rfl⟩
      have := ht ⟨Finsupp.embDomain e d, rfl⟩
      simpa [coeff_embDomain_rename] using this
    rw [Real.iSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb']

noncomputable def renameOnBoundedSeries (hR : η.R = ⊤) : boundedAlgebraicSeriesAlgebra η (Fin n) →ₐ[k] boundedAlgebraicSeriesAlgebra η (Fin m) :=
  ((renameAlgHom (k := k) e).comp (boundedAlgebraicSeriesAlgebra η (Fin n)).val).codRestrict (boundedAlgebraicSeriesAlgebra η (Fin m)) fun F => rename_mem_boundedAlgebraicSeriesAlgebra e hR F.2

theorem coe_renameOnBoundedSeries (hR : η.R = ⊤) (F : boundedAlgebraicSeriesAlgebra η (Fin n)) : (renameOnBoundedSeries e hR F : MvPowerSeries (Fin m) K) = rename e F.1 := rfl

end

section
variable {Ω : Type u} [NormedField Ω] [Algebra k Ω] {η : Desingularization.LogRegularModels.SeminormPoint k K} (e : Fin n ↪ Fin m)

theorem isIsometricEvaluation_comp_renameOnBoundedSeries (hR : η.R = ⊤) {P : K →ₐ[k] Ω} {a : Fin m → Ω} {ι : boundedAlgebraicSeriesAlgebra η (Fin m) →ₐ[k] Ω}
    (hι : IsIsometricEvaluation η P a ι) : IsIsometricEvaluation η P (fun i => a (e i)) (ι.comp (renameOnBoundedSeries e hR)) := by
  refine ⟨fun f h => ?_, fun i h => ?_, fun F => ?_⟩
  · rw [AlgHom.comp_apply, ← hι.1 f (C_mem_boundedAlgebraicSeriesAlgebra hR f)]
    congr 1
    apply Subtype.ext
    exact rename_C _ _
  · show ι _ = a (e i)
    rw [← hι.2.1 (e i) (X_mem_boundedAlgebraicSeriesAlgebra hR (e i))]
    congr 1
    apply Subtype.ext
    exact rename_X _ _
  · rw [AlgHom.comp_apply, hι.2.2, coe_renameOnBoundedSeries, gaussNorm_rename e hR]

end
end Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
