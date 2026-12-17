import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyMap
open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

lemma mem_minpolyOrbit_iff {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc) (y : H) {q : Pc[X]} :
    q ∈ minpolyOrbit hG hPc hle y (K' := K') ↔ q ∈ (normalizedFactors (minpolyMap hle y)).toFinset ∧
      ∃ g, ∃ hg : IsIsometricFixing P K' g, q = (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom := by
  unfold minpolyOrbit
  exact Finset.mem_filter

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)))
include hK'P hKc hy hfc

lemma minpoly_map_closureExtensionEquiv_trans (g τ : P ≃+* P) (hg : IsIsometricFixing P K' g) (hτ : IsIsometricFixing P K' τ) :
    ((minpoly Pc y).map (closureExtensionEquiv hG Pc hPc g hg).toRingHom).map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom =
      (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc (g.trans τ) (isIsometricFixing_trans hg hτ)).toRingHom := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc, coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc]
  apply Subtype.ext
  show ((closureExtension hG Pc hPc τ ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1)⟩ :
    Pc) : H) = _
  rw [closureExtension_evalTsum hG Pc hPc τ hτ.1 _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1)]
  show Desingularization.NonarchimedeanAnalysis.evalTsum w _ = Desingularization.NonarchimedeanAnalysis.evalTsum w _
  congr 2

lemma map_mem_minpolyOrbit (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ) (q : Pc[X])
    (hq : q ∈ minpolyOrbit hG hPc hle y (K' := K')) :
    q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom ∈ minpolyOrbit hG hPc hle y (K' := K') := by
  obtain ⟨g, hg, hq'⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 hq).2
  rw [hq', minpoly_map_closureExtensionEquiv_trans hG hK'P hKc hPc y hy fc hfc g τ hg hτ]
  exact minpoly_map_mem_minpolyOrbit hG hK'P hKc hPc hle y hy (g.trans τ) (isIsometricFixing_trans hg hτ)

noncomputable def minpolyOrbitProd : Pc[X] := ∏ q ∈ minpolyOrbit hG hPc hle y (K' := K'), q

lemma minpolyOrbitProd_map_closureExtensionEquiv (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ) :
    (minpolyOrbitProd hG hPc hle y (K' := K')).map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom = minpolyOrbitProd hG hPc hle y (K' := K') := by
  unfold minpolyOrbitProd
  rw [Polynomial.map_prod]
  set O := minpolyOrbit hG hPc hle y (K' := K')
  have hinj : ∀ a ∈ O, ∀ b ∈ O, a.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom =
      b.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom → a = b :=
    fun a _ b _ h => Polynomial.map_injective _ (closureExtensionEquiv hG Pc hPc τ hτ).injective h
  have himg : O.image (fun q => q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom) = O := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      exact map_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc τ hτ q0 hq0
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]
  calc ∏ q ∈ O, q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom
      = ∏ q ∈ O.image (fun q => q.map (closureExtensionEquiv hG Pc hPc τ hτ).toRingHom), q :=
        (Finset.prod_image (f := fun q => q) hinj).symm
    _ = ∏ q ∈ O, q := by rw [himg]

lemma closureExtensionEquiv_coeff_minpolyOrbitProd (τ : P ≃+* P) (hτ : IsIsometricFixing P K' τ) (i : ℕ) :
    closureExtensionEquiv hG Pc hPc τ hτ ((minpolyOrbitProd hG hPc hle y (K' := K')).coeff i) = (minpolyOrbitProd hG hPc hle y (K' := K')).coeff i := by
  have := congrArg (fun q : Pc[X] => q.coeff i) (minpolyOrbitProd_map_closureExtensionEquiv hG hK'P hKc hPc hle y hy fc hfc τ hτ)
  simpa [coeff_map] using this

lemma coeff_mem_integralTateSubring_of_mem_minpolyOrbit (q : Pc[X]) (hq : q ∈ minpolyOrbit hG hPc hle y (K' := K')) (i : ℕ) :
    ((q.coeff i : Pc) : H) ∈ integralTateSubring P w hG.1 := by
  obtain ⟨g, hg, hq'⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 hq).2
  subst hq'
  rw [coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc]
  refine memTateAlgebra_evalTsum_of_norm_coeff_le _ (isRestricted_map_of_isometric g hg.1 (fc i) (hfc i).1) fun I => ?_
  rw [MvPowerSeries.coeff_map]
  exact (hg.1 _).le.trans ((hfc i).2.1 I)

lemma minpolyOrbitProd_coeff_mem_integralTateSubring (i : ℕ) :
    (((minpolyOrbitProd hG hPc hle y (K' := K')).coeff i : Pc) : H) ∈ integralTateSubring P w hG.1 :=
  prod_coeff_mem _ _ _ (fun q hq j => coeff_mem_integralTateSubring_of_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc q hq j) i

lemma minpoly_mem_minpolyOrbit : minpoly Pc y ∈ minpolyOrbit hG hPc hle y (K' := K') := by
  have h := minpoly_map_mem_minpolyOrbit hG hK'P hKc hPc hle y hy (RingEquiv.refl P) (isIsometricFixing_refl P K')
  have e : (minpoly Pc y).map (closureExtensionEquiv hG Pc hPc (RingEquiv.refl P) (isIsometricFixing_refl P K')).toRingHom =
      minpoly Pc y := by
    apply Polynomial.ext
    intro i
    rw [coeff_map_closureExtensionEquiv_minpoly hG hPc y fc hfc]
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (MvPowerSeries.map
      ((RingEquiv.refl P : P ≃+* P) : P →+* P) (fc i))) = (((minpoly Pc y).coeff i : Pc) : H)
    rw [(hfc i).2.2]
    congr 2
  rwa [e] at h

lemma minpolyOrbitProd_dvd_minpolyMap : minpolyOrbitProd hG hPc hle y (K' := K') ∣ minpolyMap hle y := by
  unfold minpolyOrbitProd minpolyOrbit
  refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
  refine dvd_trans ?_ (prod_normalizedFactors (minpolyMap_monic hle y hy).ne_zero).dvd
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
  exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)

lemma minpoly_dvd_minpolyOrbitProd : minpoly Pc y ∣ minpolyOrbitProd hG hPc hle y (K' := K') :=
  Finset.dvd_prod_of_mem _ (minpoly_mem_minpolyOrbit hG hK'P hKc hPc hle y hy fc hfc)

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
