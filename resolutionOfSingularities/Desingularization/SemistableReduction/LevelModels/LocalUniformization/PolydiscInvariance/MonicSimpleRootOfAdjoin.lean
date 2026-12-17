import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RestrictCoeffsSimpleRoot
universe u_1 u_2

open private Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn_of_exists_adjoin_singleton_eq_top_aux₁ Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn_of_exists_adjoin_singleton_eq_top_aux₂ from Mathlib.RingTheory.Unramified.LocalStructure

theorem Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic.map_ker_aeval_eq_ker_aeval_fiber {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] (x : S) (hx : Algebra.adjoin R {x} = ⊤) :
    Ideal.map (Polynomial.mapRingHom (algebraMap R P.ResidueField))
        (RingHom.ker (Polynomial.aeval (R := R) x).toRingHom) =
      RingHom.ker (Polynomial.aeval (R := P.ResidueField) ((1 : P.ResidueField) ⊗ₜ[R] x : P.Fiber S)).toRingHom :=
  Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn_of_exists_adjoin_singleton_eq_top_aux₁ P x hx

theorem Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic.not_minpoly_sq_dvd_map {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] [Algebra R S]
    {P : Ideal R} [P.IsPrime] {Q : Ideal S} [Q.IsPrime] [Q.LiesOver P] [Algebra.IsUnramifiedAt R Q]
    (x : S) (p : Polynomial R) [Algebra (Localization.AtPrime P) (Localization.AtPrime Q)]
    [Localization.AtPrime.IsLiesOverAlgebra P Q]
    (hp₁ : Ideal.span {p.map (algebraMap R P.ResidueField)} =
      RingHom.ker (Polynomial.aeval (R := P.ResidueField) ((1 : P.ResidueField) ⊗ₜ[R] x)).toRingHom)
    (hp₂ : Algebra.adjoin R {x} = ⊤) :
    ¬ minpoly P.ResidueField (algebraMap S Q.ResidueField x) ^ 2 ∣ p.map (algebraMap R P.ResidueField) :=
  Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn_of_exists_adjoin_singleton_eq_top_aux₂ x p hp₁ hp₂

theorem Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic.exists_monic_simple_root_of_adjoin_eq_top {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (x : S) (hx : Algebra.adjoin R {x} = ⊤) (Q : Ideal S) [Q.IsPrime]
    [Algebra.IsUnramifiedAt R Q] :
    ∃ q : Polynomial R, q.Monic ∧ Polynomial.aeval x q = 0 ∧
      Polynomial.aeval x (Polynomial.derivative q) ∉ Q := by
  classical
  let P : Ideal R := Q.under R
  have hPQ : Q.LiesOver P := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver P Q
  have : Localization.AtPrime.IsLiesOverAlgebra P Q := inferInstance
  obtain ⟨p, hpI, hpspan⟩ := Ideal.exists_mem_span_singleton_map_residueField_eq P
    (RingHom.ker (Polynomial.aeval (R := R) x).toRingHom)
  have hp₁ : Ideal.span {p.map (algebraMap R P.ResidueField)} =
      RingHom.ker (Polynomial.aeval (R := P.ResidueField) (A := P.Fiber S)
        ((1 : P.ResidueField) ⊗ₜ[R] x)).toRingHom := by
    rw [hpspan]
    exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic.map_ker_aeval_eq_ker_aeval_fiber P x hx
  have hnd := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic.not_minpoly_sq_dvd_map (P := P) (Q := Q) x p hp₁ hx
  have hsep : Algebra.IsSeparable P.ResidueField Q.ResidueField :=
    ((Algebra.isUnramifiedAt_iff_map_eq R P Q).mp inferInstance).1
  have hp0 : Polynomial.aeval x p = 0 := RingHom.mem_ker.mp hpI
  have hev : ∀ r : Polynomial R, Polynomial.aeval x r = 0 →
      Polynomial.aeval (algebraMap S Q.ResidueField x) (r.map (algebraMap R P.ResidueField)) = 0 := by
    intro r hr
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, hr, map_zero]
  have hD : ∀ r : Polynomial R,
      Polynomial.aeval (algebraMap S Q.ResidueField x)
        (Polynomial.derivative (r.map (algebraMap R P.ResidueField))) =
      algebraMap S Q.ResidueField (Polynomial.aeval x (Polynomial.derivative r)) := by
    intro r
    rw [Polynomial.derivative_map, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  have hDp : Polynomial.aeval (algebraMap S Q.ResidueField x)
      (Polynomial.derivative (p.map (algebraMap R P.ResidueField))) ≠ 0 := by
    obtain ⟨g, hg⟩ := minpoly.dvd P.ResidueField (algebraMap S Q.ResidueField x) (hev p hp0)
    have hgx : Polynomial.aeval (algebraMap S Q.ResidueField x) g ≠ 0 := by
      intro h0
      apply hnd
      rw [hg, pow_two]
      exact mul_dvd_mul_left _ (minpoly.dvd P.ResidueField _ h0)
    rw [hg, Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact mul_ne_zero
      ((Algebra.IsSeparable.isSeparable P.ResidueField (algebraMap S Q.ResidueField x)).aeval_derivative_ne_zero
        (minpoly.aeval _ _)) hgx
  obtain ⟨g0, hg0m, hg0⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  have hg0' : Polynomial.aeval x g0 = 0 := by rw [Polynomial.aeval_def]; exact hg0
  have hq2 : (g0 * Polynomial.X ^ (p.natDegree + 1)).Monic := hg0m.mul (Polynomial.monic_X_pow _)
  have hRnt : Nontrivial R :=
    ⟨⟨0, 1, fun h => Ideal.IsPrime.ne_top (inferInstance : P.IsPrime)
      ((Ideal.eq_top_iff_one P).mpr (h ▸ P.zero_mem))⟩⟩
  have hq1 : (g0 * Polynomial.X ^ (p.natDegree + 1) + p).Monic := by
    apply hq2.add_of_left
    apply Polynomial.degree_lt_degree
    rw [hg0m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
    omega
  have notin : ∀ r : Polynomial R,
      Polynomial.aeval (algebraMap S Q.ResidueField x)
        (Polynomial.derivative (r.map (algebraMap R P.ResidueField))) ≠ 0 →
      Polynomial.aeval x (Polynomial.derivative r) ∉ Q := by
    intro r hr hmem
    apply hr
    rw [hD, Ideal.algebraMap_residueField_eq_zero.mpr hmem]
  by_cases h2 : Polynomial.aeval (algebraMap S Q.ResidueField x)
      (Polynomial.derivative ((g0 * Polynomial.X ^ (p.natDegree + 1)).map (algebraMap R P.ResidueField))) = 0
  · refine ⟨_, hq1, ?_, notin _ ?_⟩
    · simp [hg0', hp0]
    · rw [Polynomial.map_add, Polynomial.derivative_add, map_add, h2, zero_add]
      exact hDp
  · exact ⟨_, hq2, by simp [hg0'], notin _ h2⟩
