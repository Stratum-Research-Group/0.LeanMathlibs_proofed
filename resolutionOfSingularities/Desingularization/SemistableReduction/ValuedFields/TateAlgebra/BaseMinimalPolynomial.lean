import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.OrbitProduct
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

lemma mem_orbit {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H)) (hle : Kc ≤ Pc) (y : H) {q : Pc[X]} :
    q ∈ orbit hG hPc hle y (K' := K') ↔ q ∈ (normalizedFactors (muPolynomial hle y)).toFinset ∧
      ∃ g, ∃ hg : MemGamma P K' g, q = (minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom := by
  unfold orbit
  exact Finset.mem_filter

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) (hK'P : K' ≤ P)
  (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H)) (hle : Kc ≤ Pc)
  (y : H) (hy : IsIntegral Kc y) (fc : ℕ → MvPowerSeries (Fin m) P)
  (hfc : ∀ i, IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
    (((minpoly Pc y).coeff i : Pc) : H) = evalAt w (MvPowerSeries.map P.subtype (fc i)))
include hK'P hKc hy hfc

lemma twist_trans (g τ : P ≃+* P) (hg : MemGamma P K' g) (hτ : MemGamma P K' τ) :
    ((minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom).map (hatEquiv hG Pc hPc τ hτ).toRingHom =
      (minpoly Pc y).map (hatEquiv hG Pc hPc (g.trans τ) (galoisRel_trans hg hτ)).toRingHom := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, coeff_twist hG hPc y fc hfc, coeff_twist hG hPc y fc hfc]
  apply Subtype.ext
  show ((hat hG Pc hPc τ ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc _ (isRestricted_twist g hg.1 (fc i) (hfc i).1)⟩ :
    Pc) : H) = _
  rw [completionMap_tateAlgebra hG Pc hPc τ hτ.1 _ (isRestricted_twist g hg.1 (fc i) (hfc i).1)]
  show evalAt w _ = evalAt w _
  congr 2

lemma orbit_map (τ : P ≃+* P) (hτ : MemGamma P K' τ) (q : Pc[X])
    (hq : q ∈ orbit hG hPc hle y (K' := K')) :
    q.map (hatEquiv hG Pc hPc τ hτ).toRingHom ∈ orbit hG hPc hle y (K' := K') := by
  obtain ⟨g, hg, hq'⟩ := ((mem_orbit hG hPc hle y).1 hq).2
  rw [hq', twist_trans hG hK'P hKc hPc y hy fc hfc g τ hg hτ]
  exact twist_mem_orbit hG hK'P hKc hPc hle y hy (g.trans τ) (galoisRel_trans hg hτ)

noncomputable def unitMu : Pc[X] := ∏ q ∈ orbit hG hPc hle y (K' := K'), q

lemma baseMinpoly_invariant (τ : P ≃+* P) (hτ : MemGamma P K' τ) :
    (unitMu hG hPc hle y (K' := K')).map (hatEquiv hG Pc hPc τ hτ).toRingHom = unitMu hG hPc hle y (K' := K') := by
  unfold unitMu
  rw [Polynomial.map_prod]
  set O := orbit hG hPc hle y (K' := K')
  have hinj : ∀ a ∈ O, ∀ b ∈ O, a.map (hatEquiv hG Pc hPc τ hτ).toRingHom =
      b.map (hatEquiv hG Pc hPc τ hτ).toRingHom → a = b :=
    fun a _ b _ h => Polynomial.map_injective _ (hatEquiv hG Pc hPc τ hτ).injective h
  have himg : O.image (fun q => q.map (hatEquiv hG Pc hPc τ hτ).toRingHom) = O := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
      exact orbit_map hG hK'P hKc hPc hle y hy fc hfc τ hτ q0 hq0
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]
  calc ∏ q ∈ O, q.map (hatEquiv hG Pc hPc τ hτ).toRingHom
      = ∏ q ∈ O.image (fun q => q.map (hatEquiv hG Pc hPc τ hτ).toRingHom), q :=
        (Finset.prod_image (f := fun q => q) hinj).symm
    _ = ∏ q ∈ O, q := by rw [himg]

lemma baseMinpoly_coeff_invariant (τ : P ≃+* P) (hτ : MemGamma P K' τ) (i : ℕ) :
    hatEquiv hG Pc hPc τ hτ ((unitMu hG hPc hle y (K' := K')).coeff i) = (unitMu hG hPc hle y (K' := K')).coeff i := by
  have := congrArg (fun q : Pc[X] => q.coeff i) (baseMinpoly_invariant hG hK'P hKc hPc hle y hy fc hfc τ hτ)
  simpa [coeff_map] using this

lemma orbit_coeff_mem_tate (q : Pc[X]) (hq : q ∈ orbit hG hPc hle y (K' := K')) (i : ℕ) :
    ((q.coeff i : Pc) : H) ∈ tateAlgebra P w hG.1 := by
  obtain ⟨g, hg, hq'⟩ := ((mem_orbit hG hPc hle y).1 hq).2
  subst hq'
  rw [coeff_twist hG hPc y fc hfc]
  refine mem_tateAlgebra_of_polynomial _ (isRestricted_twist g hg.1 (fc i) (hfc i).1) fun I => ?_
  rw [MvPowerSeries.coeff_map]
  exact (hg.1 _).le.trans ((hfc i).2.1 I)

lemma baseMinpoly_coeff_mem_tate (i : ℕ) :
    (((unitMu hG hPc hle y (K' := K')).coeff i : Pc) : H) ∈ tateAlgebra P w hG.1 :=
  prod_coeff_mem _ _ _ (fun q hq j => orbit_coeff_mem_tate hG hK'P hKc hPc hle y hy fc hfc q hq j) i

lemma factor_mem_orbit : minpoly Pc y ∈ orbit hG hPc hle y (K' := K') := by
  have h := twist_mem_orbit hG hK'P hKc hPc hle y hy (RingEquiv.refl P) (galoisRel_refl P K')
  have e : (minpoly Pc y).map (hatEquiv hG Pc hPc (RingEquiv.refl P) (galoisRel_refl P K')).toRingHom =
      minpoly Pc y := by
    apply Polynomial.ext
    intro i
    rw [coeff_twist hG hPc y fc hfc]
    apply Subtype.ext
    show evalAt w (MvPowerSeries.map P.subtype (MvPowerSeries.map
      ((RingEquiv.refl P : P ≃+* P) : P →+* P) (fc i))) = (((minpoly Pc y).coeff i : Pc) : H)
    rw [(hfc i).2.2]
    congr 2
  rwa [e] at h

lemma baseMinpoly_dvd : unitMu hG hPc hle y (K' := K') ∣ muPolynomial hle y := by
  unfold unitMu orbit
  refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
  refine dvd_trans ?_ (prod_normalizedFactors (orbitProd_monic hle y hy).ne_zero).dvd
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
  exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)

lemma factor_dvd_baseMinpoly : minpoly Pc y ∣ unitMu hG hPc hle y (K' := K') :=
  Finset.dvd_prod_of_mem _ (factor_mem_orbit hG hK'P hKc hPc hle y hy fc hfc)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields
