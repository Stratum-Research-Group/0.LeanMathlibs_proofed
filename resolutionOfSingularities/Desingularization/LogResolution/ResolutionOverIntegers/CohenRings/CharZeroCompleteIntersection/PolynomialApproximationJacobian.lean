import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.NewtonLemmaPowerSeries
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

variable {κ : Type u} [Field κ] {m N : ℕ}

theorem exists_polynomial_approx_mod_pow {l : ℕ} (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N)
    (π : MvPolynomialOverPowerSeries κ m N) (M n : ℕ) (ht : ∀ i, tVarOverPowerSeries κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (hM : π ^ M ∈ Ideal.span {jacobianDet (pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F)) :
    ∃ (F0 : Fin l → MvPolynomialOverPolynomial κ m N) (π0 : MvPolynomialOverPolynomial κ m N),
      (∀ i, F i - mapToPowerSeries κ m N (F0 i) ∈ tIdealOverPowerSeries κ m N ^ n) ∧ π - mapToPowerSeries κ m N π0 ∈ tIdealOverPowerSeries κ m N ^ n ∧
      jacobianDet (pderivOverPowerSeries κ m N ∘ s) F - mapToPowerSeries κ m N (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0) ∈ tIdealOverPowerSeries κ m N ^ n ∧
      (∀ i, tVarOverPolynomial κ N i ∈ (Ideal.span {π0} ⊔ Ideal.span (Set.range F0)) ⊔ tIdealOverPolynomial κ m N ^ n) ∧
      π0 ^ M ∈ (Ideal.span {jacobianDet (pderivOverPolynomial κ m N ∘ s) F0} ⊔ Ideal.span (Set.range F0)) ⊔ tIdealOverPolynomial κ m N ^ n := by
  choose F0 hF0 using fun i => exists_sub_mapToPowerSeries_mem_pow (n + 1) (F i)
  obtain ⟨π0, hπ⟩ := exists_sub_mapToPowerSeries_mem_pow n π
  have hF : ∀ i, F i - mapToPowerSeries κ m N (F0 i) ∈ tIdealOverPowerSeries κ m N ^ n := fun i => Ideal.pow_le_pow_right n.le_succ (hF0 i)
  have hj : jacobianDet (pderivOverPowerSeries κ m N ∘ s) F - mapToPowerSeries κ m N (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0) ∈ tIdealOverPowerSeries κ m N ^ n :=
    jacobianDet_sub_mem_of_sub_mem _ _ (pderivOverPolynomial κ m N ∘ s) F0 (pderivOverPowerSeries κ m N ∘ s) F fun i j => by
      have := apply_mem_pow_of_mem_pow_succ (pderivOverPowerSeries κ m N (s j)) _ n (hF0 i)
      have e := congrFun (mapToPowerSeries_comp_pderivOverPolynomial (κ := κ) (m := m) (N := N) (s j)) (F0 i)
      simp only [Function.comp_apply] at e
      rw [map_sub, ← e] at this
      simp only [Function.comp_apply]; exact this
  refine ⟨F0, π0, hF, hπ, hj, fun i => mem_sup_pow_of_mapToPowerSeries_mem_map_sup_pow n _ _ ?_, mem_sup_pow_of_mapToPowerSeries_mem_map_sup_pow n _ _ ?_⟩
  · rw [mapToPowerSeries_tVarOverPolynomial]; exact span_sup_span_le_map_sup_pow_of_sub_mem_pow n F F0 π π0 hF hπ (ht i)
  · have h1 := span_sup_span_le_map_sup_pow_of_sub_mem_pow n F F0 _ _ hF hj hM
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow π (mapToPowerSeries κ m N π0) M
    have e : mapToPowerSeries κ m N (π0 ^ M) = π ^ M - (π - mapToPowerSeries κ m N π0) * q := by rw [← hq, map_pow]; ring
    rw [e]; exact sub_mem h1 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hπ))

theorem isRegularAwayFrom_localizationAway_of_jacobianDet_dvd (hJ : JacobianCriterionRegular.{u}) {P : Type u} [CommRing P] [IsNoetherianRing P] (hP : IsRegularAwayFrom (1 : P)) {l : ℕ}
    (F0 : Fin l → P) (D0 : Fin l → IntDerivation P) (π ε : P ⧸ Ideal.span (Set.range F0)) (M : ℕ)
    (h : Ideal.Quotient.mk _ (jacobianDet D0 F0) ∣ ε * π ^ M) : IsRegularAwayFrom (algebraMap _ (Localization.Away ε) π) := by
  intro q _ hq
  let Q := q.comap (algebraMap (P ⧸ Ideal.span (Set.range F0)) (Localization.Away ε))
  have hε : ε ∉ Q := fun hε => ‹q.IsPrime›.ne_top (q.eq_top_of_isUnit_mem hε (IsLocalization.Away.algebraMap_isUnit ε))
  have hQ : IsRegularLocalRing (Localization.AtPrime Q) := by
    refine hJ P _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Q (hP _ ((Ideal.ne_top_iff_one _).1
      (Ideal.IsPrime.ne_top inferInstance))) fun hle => ?_
    have h1 : jacobianDet D0 F0 ∈ elkikIdeal (RingHom.ker (Ideal.Quotient.mk (Ideal.span (Set.range F0)))) :=
      Ideal.subset_span ⟨l, F0, D0, 1, fun i => by rw [Ideal.mk_ker]; exact Ideal.subset_span ⟨i, rfl⟩,
        fun g hg => by rw [one_mul]; rwa [Ideal.mk_ker] at hg, (one_mul _).symm⟩
    have h2 : ε * π ^ M ∈ Q := Ideal.mem_of_dvd _ h (hle h1)
    rcases (inferInstance : Q.IsPrime).mem_or_mem h2 with h3 | h3
    · exact hε h3
    · exact hq ((inferInstance : Q.IsPrime).mem_of_pow_mem M h3)
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers ε) q).toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
