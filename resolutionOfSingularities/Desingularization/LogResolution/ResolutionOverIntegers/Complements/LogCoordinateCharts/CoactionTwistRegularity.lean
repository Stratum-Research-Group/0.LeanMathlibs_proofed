import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusCoaction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
open DirectSum
universe u

section
variable {k D : Type u} [CommRing k] [CommRing D] [Algebra k D] {n : ℕ}
  [DecidableEq (Lex (Fin n → ℤ))]
  {𝒜 : Lex (Fin n → ℤ) → Submodule k D} [GradedRing 𝒜] {P : Ideal D}

theorem twistByInverseCoaction_quotientCoaction (hP : P.IsHomogeneous 𝒜) (x : D ⧸ P) :
    twistByInverseCoaction hP (quotientCoaction 𝒜 P hP x) = AddMonoidAlgebra.single 0 x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i y =>
    rw [quotientCoaction_mk_of_mem hP y.2, twistByInverseCoaction_single, quotientCoaction_mk_of_mem hP y.2, invertMonomials_single,
      AddMonoidAlgebra.single_mul_single]
    simp
  | add a b ha hb => simp only [map_add, ha, hb, AddMonoidAlgebra.single_add]

theorem twistByCoaction_invertMonomials_quotientCoaction (hP : P.IsHomogeneous 𝒜) (x : D ⧸ P) :
    twistByCoaction hP (invertMonomials P (quotientCoaction 𝒜 P hP x)) = AddMonoidAlgebra.single 0 x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i y =>
    rw [quotientCoaction_mk_of_mem hP y.2, invertMonomials_single, twistByCoaction_single, quotientCoaction_mk_of_mem hP y.2,
      AddMonoidAlgebra.single_mul_single]
    simp
  | add a b ha hb => simp only [map_add, ha, hb, AddMonoidAlgebra.single_add]

theorem twistByInverseCoaction_comp_twistByCoaction (hP : P.IsHomogeneous 𝒜) : (twistByInverseCoaction hP).comp (twistByCoaction hP) = RingHom.id _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro b
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, twistByCoaction_single]
    rw [← AddMonoidAlgebra.one_def, mul_one, twistByInverseCoaction_quotientCoaction]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, twistByCoaction_single, map_one, one_mul]
    rw [twistByInverseCoaction_single, map_one, map_one, one_mul]

theorem twistByCoaction_comp_twistByInverseCoaction (hP : P.IsHomogeneous 𝒜) : (twistByCoaction hP).comp (twistByInverseCoaction hP) = RingHom.id _ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro b
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, twistByInverseCoaction_single]
    rw [← AddMonoidAlgebra.one_def, mul_one, twistByCoaction_invertMonomials_quotientCoaction]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, twistByInverseCoaction_single, map_one, one_mul]
    rw [twistByCoaction_single, map_one, one_mul]

noncomputable def twistByCoactionEquiv (hP : P.IsHomogeneous 𝒜) :
    AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) ≃+* AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) :=
  RingEquiv.ofRingHom (twistByCoaction hP) (twistByInverseCoaction hP) (twistByCoaction_comp_twistByInverseCoaction hP) (twistByInverseCoaction_comp_twistByCoaction hP)

end

section
variable {k D : Type u} [CommRing k] [CommRing D] [Algebra k D] {n : ℕ}
  [DecidableEq (Lex (Fin n → ℤ))]
  {𝒜 : Lex (Fin n → ℤ) → Submodule k D} [GradedRing 𝒜]

theorem isRegularLocalRing_localization_bot (E : Type u) [CommRing E] [IsDomain E] [IsNoetherianRing E] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal E)) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (⊥ : Ideal E), Ideal.map_bot]
  simp only [Submodule.spanFinrank_bot, Nat.cast_zero]
  exact ringKrullDim_nonneg_of_nontrivial

theorem isRegularLocalRing_localization_quotient_of_isHomogeneous [IsNoetherianRing D] (P q : Ideal D) [hPp : P.IsPrime] [hq : q.IsPrime] (hPq : P ≤ q)
    (hP : P.IsHomogeneous 𝒜) (hComponentsMem : ∀ a : D, (∀ l, (decompose 𝒜 a l : D) ∈ q) → a ∈ P) :
    haveI := Ideal.isPrime_map_quotientMk_of_isPrime hPq
    IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk P))) := by
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hPq
  let fq : AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) →+* AddMonoidAlgebra (D ⧸ q) (Fin n → ℤ) :=
    AddMonoidAlgebra.mapRingHom _ (Ideal.Quotient.factor hPq)
  let Q := RingHom.ker fq
  haveI : Q.IsPrime := RingHom.ker_isPrime fq
  have hQc : Q.comap (algebraMap (D ⧸ P) (AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ))) = q.map (Ideal.Quotient.mk P) := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_quotient_iff_mem hPq]
    simp only [fq, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AddMonoidAlgebra.mapRingHom_single, Ideal.Quotient.factor_mk,
      AddMonoidAlgebra.single_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  let e := twistByCoactionEquiv (𝒜 := 𝒜) hP
  have hQ'c : (Q.comap e).comap (algebraMap (D ⧸ P) (AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ))) = ⊥ := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    have h1 : e (algebraMap (D ⧸ P) _ (Ideal.Quotient.mk P a)) =
        AddMonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk P) (coaction 𝒜 a) := by
      simp only [e, twistByCoactionEquiv, RingEquiv.ofRingHom_apply, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, twistByCoaction_single]
      rw [← AddMonoidAlgebra.one_def, mul_one, quotientCoaction_mk]
    rw [h1]
    constructor
    · intro h0
      apply hComponentsMem
      intro l
      have := congrArg (fun z => z.coeff (ofLex l)) h0
      simp only [fq, AddMonoidAlgebra.coeff_mapRingHom, coaction_coeff, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at this
      simpa using this
    · intro ha
      apply AddMonoidAlgebra.coeff_injective
      ext m
      simp only [fq, AddMonoidAlgebra.coeff_mapRingHom, coaction_coeff, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hPq (hP (toLex m) ha)
  have h0 := isRegularLocalRing_localization_bot (D ⧸ P)
  have h1 : IsRegularLocalRing (Localization.AtPrime (Q.comap e)) :=
    (isRegularLocalRing_localization_laurent_iff (D ⧸ P) n (Q.comap e)).2 (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hQ'c.symm h0)
  have h2 : IsRegularLocalRing (Localization.AtPrime Q) := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_ringEquiv_comap e Q h1
  exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hQc ((isRegularLocalRing_localization_laurent_iff (D ⧸ P) n Q).1 h2)

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
