import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.GeneratorLifts
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

set_option maxHeartbeats 1000000 in
lemma lift_relation_of_parameter_eq_zero {h : MvPolynomial (Fin D.numBaseVars) k} {K K' : Type u} [Field K] [Field K']
    {ψx : MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h) →+* K} {ι : K →+* K'} {fr : F →+* K'} {a : Fin D.numBaseVars → K'}
    (hk : fr.comp (algebraMap k F) = ι.comp ((D.pointEvaluation ψx).comp C))
    (hl : ∀ l, fr (D.baseMap (X l)) + ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent * a l = ι (D.pointEvaluation ψx (X (Sum.inl l))))
    (hM : 0 < D.exponent) (hT0 : D.pointEvaluation ψx D.parameterVariable = 0)
    (hq : ∀ q, fr (D.baseMap q) = ι (D.pointEvaluation ψx (rename Sum.inl q))) (y : Fin D.numBaseVars → D.chartDilatation h)
    (ha : ∀ l, a l = -ι (ψx (C (y l))))
    (hy : ∀ (i : MvPolynomial (Fin D.numBaseVars) k) (hi : i ∈ D.definingIdeal),
      (ψx.comp C) (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)) = -∑ l, (ψx.comp C) (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h)
        (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl (pderiv l i)))) * (ψx.comp C) (y l))
    (i : MvPolynomial (Fin D.numBaseVars) k) (hi : i ∈ D.definingIdeal) :
    D.liftHom hk hl (D.chartMap h (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)))) =
      ι (ψx (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)))) := by
  obtain ⟨r', hr'⟩ := D.chartMap_dilatedGenerator_expansion h hi
  have hpe : ∀ p, D.pointEvaluation ψx p =
      ψx (C (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) p))) :=
    fun _ => rfl
  have hT : ι (D.pointEvaluation ψx D.parameterVariable) = 0 := by rw [hT0, map_zero]
  have hy' := hy i hi
  simp only [RingHom.comp_apply] at hy'
  rw [hr', D.liftHom_algebraMap, hy']
  unfold DilatationData.baseLiftHom
  simp only [map_add, map_sum, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', Option.elim, Sum.elim_inl, hT,
    zero_pow hM.ne', zero_mul, add_zero]
  simp only [ha, hq, hpe, map_neg, map_sum, map_mul, mul_neg, Finset.sum_neg_distrib]

private theorem exists_common_field {L A B : Type u} [Field L] [Field A] [Field B] (f : L →+* A) (g : L →+* B) :
    ∃ (K' : Type u) (_ : Field K') (ι : A →+* K') (j : B →+* K'), ι.comp f = j.comp g := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct L A B)
  let := Ideal.Quotient.field M
  refine ⟨TensorProduct L A B ⧸ M, inferInstance,
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight (R := L) (A := A)).toRingHom, ?_⟩
  ext x
  show Ideal.Quotient.mk M (f x ⊗ₜ[L] (1 : B)) = Ideal.Quotient.mk M ((1 : A) ⊗ₜ[L] g x)
  congr 1
  have hf : f x = x • (1 : A) := by rw [Algebra.smul_def, mul_one]; rfl
  have hg : g x = x • (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [hf, hg, TensorProduct.smul_tmul]

theorem exists_field_lift (h : MvPolynomial (Fin D.numBaseVars) k) [Nontrivial F] (hBsm : Algebra.Smooth k (D.BaseChart h))
    (hsurj : ∀ P : PrimeSpectrum (MvPolynomial (Fin D.numBaseVars) k), D.definingIdeal ≤ P.asIdeal → h ∉ P.asIdeal →
      ∃ Q : PrimeSpectrum F, PrimeSpectrum.comap D.baseMap.toRingHom Q = P)
    {K : Type u} [Field K] (ψx : MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h) →+* K) :
    ∃ (K' : Type u) (_ : Field K') (ι : K →+* K') (θ : D.TargetLocalization h →+* K'), θ.comp (D.chartMap h) = ι.comp ψx := by
  by_cases hTpow : D.pointEvaluation ψx D.parameterVariable ^ D.exponent = 0
  · have hM : 0 < D.exponent := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, pow_zero] at hTpow; exact one_ne_zero hTpow
    have hT0 : D.pointEvaluation ψx D.parameterVariable = 0 := pow_eq_zero_iff hM.ne' |>.mp hTpow
    let φ : MvPolynomial (Fin D.numBaseVars) k →+* K :=
      (D.pointEvaluation ψx).comp (rename Sum.inl : MvPolynomial (Fin D.numBaseVars) k →ₐ[k] D.ParameterPolynomialRing).toRingHom
    let P : Ideal (MvPolynomial (Fin D.numBaseVars) k) := RingHom.ker φ
    have hPp : P.IsPrime := RingHom.ker_isPrime φ
    have hdef : D.definingIdeal ≤ P := by
      intro i hi
      have e := D.map_parameter_pow_mul_dilatedGenerator h (D.rename_mem_dilatationIdeal h hi) (ψx.comp C)
      show (ψx.comp C) (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h)
        (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl i))) = 0
      rw [← e]
      change D.pointEvaluation ψx D.parameterVariable ^ D.exponent * _ = 0
      rw [hTpow, zero_mul]
    have hh : h ∉ P := fun hP => (D.isUnit_pointEvaluation_center (ψx := ψx)).ne_zero (RingHom.mem_ker.mp hP)
    obtain ⟨Q, hQ⟩ := hsurj ⟨P, hPp⟩ hdef hh
    have hPQ : P = Ideal.comap D.baseMap.toRingHom Q.asIdeal := by
      have e := congrArg PrimeSpectrum.asIdeal hQ
      rw [PrimeSpectrum.comap_asIdeal] at e
      exact e.symm
    have hunit : P.primeCompl ≤ Submonoid.comap φ (IsUnit.submonoid K) := fun x hx => by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact isUnit_iff_ne_zero.mpr fun h0 => hx (RingHom.mem_ker.mpr h0)
    obtain ⟨K', _, ι, j, hιj⟩ := exists_common_field (Ideal.ResidueField.lift P φ le_rfl hunit)
      (Ideal.ResidueField.map P Q.asIdeal D.baseMap.toRingHom hPQ)
    let fr : F →+* K' := j.comp (algebraMap F Q.asIdeal.ResidueField)
    have hq : ∀ q, fr (D.baseMap q) = ι (D.pointEvaluation ψx (rename Sum.inl q)) := by
      intro q
      have e := RingHom.congr_fun hιj (algebraMap _ P.ResidueField q)
      simp only [RingHom.comp_apply, Ideal.ResidueField.lift_algebraMap, Ideal.ResidueField.map_algebraMap] at e
      exact e.symm
    have hk : fr.comp (algebraMap k F) = ι.comp ((D.pointEvaluation ψx).comp C) := by
      ext c
      have e := D.baseMap.commutes c
      rw [MvPolynomial.algebraMap_eq] at e
      simp only [RingHom.comp_apply]
      rw [← e, hq, rename_C]
    obtain ⟨y, hy⟩ := D.exists_lift_of_parameter_eq_zero h hM hBsm (ψx.comp C) hT0
    let a : Fin D.numBaseVars → K' := fun l => -ι (ψx (C (y l)))
    have hl : ∀ l, fr (D.baseMap (X l)) + ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent * a l =
        ι (D.pointEvaluation ψx (X (Sum.inl l))) := by
      intro l
      rw [hT0, map_zero, zero_pow hM.ne', zero_mul, add_zero, hq, rename_X]
    exact ⟨K', inferInstance, ι, D.liftHom hk hl, D.liftHom_comp_chartMap hk hl
      (fun i hi => D.lift_relation_of_parameter_eq_zero hk hl hM hT0 hq y (fun _ => rfl) hy i hi)⟩
  · obtain ⟨Q, hQ⟩ := Ideal.exists_maximal F
    have := hQ.isPrime
    obtain ⟨K', _, ι, j, hιj⟩ := exists_common_field ((D.pointEvaluation ψx).comp C)
      ((algebraMap F Q.ResidueField).comp (algebraMap k F))
    let fr : F →+* K' := j.comp (algebraMap F Q.ResidueField)
    have hk : fr.comp (algebraMap k F) = ι.comp ((D.pointEvaluation ψx).comp C) := by
      rw [hιj]; rfl
    have hT' : ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent ≠ 0 := by
      rw [← map_pow]; exact (map_ne_zero ι).mpr hTpow
    let a : Fin D.numBaseVars → K' := fun l =>
      (ι (D.pointEvaluation ψx (X (Sum.inl l))) - fr (D.baseMap (X l))) / ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent
    have hl : ∀ l, fr (D.baseMap (X l)) + ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent * a l =
        ι (D.pointEvaluation ψx (X (Sum.inl l))) := by
      intro l
      simp only [a]
      rw [mul_div_cancel₀ _ hT']
      ring
    exact ⟨K', inferInstance, ι, D.liftHom hk hl, D.liftHom_comp_chartMap hk hl (D.lift_relation_of_parameter_ne_zero hk hl hT')⟩

lemma comap_surjective_of_field_lifts {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T)
    (H : ∀ (K : Type u) [Field K] (ψ : R →+* K),
      ∃ (K' : Type u) (_ : Field K') (ι : K →+* K') (θ : T →+* K'), θ.comp f = ι.comp ψ) :
    Function.Surjective (PrimeSpectrum.comap f) := by
  intro P
  obtain ⟨K', _, ι, θ, hθ⟩ := H P.asIdeal.ResidueField (algebraMap R P.asIdeal.ResidueField)
  refine ⟨⟨RingHom.ker θ, RingHom.ker_isPrime θ⟩, ?_⟩
  ext1
  rw [PrimeSpectrum.comap_asIdeal]
  change Ideal.comap f (RingHom.ker θ) = P.asIdeal
  rw [RingHom.comap_ker, hθ, RingHom.ker_comp_of_injective _ ι.injective, Ideal.ker_algebraMap_residueField]

theorem chartMap_comap_surjective (h : MvPolynomial (Fin D.numBaseVars) k) [Nontrivial F] (hBsm : Algebra.Smooth k (D.BaseChart h))
    (hsurj : ∀ P : PrimeSpectrum (MvPolynomial (Fin D.numBaseVars) k), D.definingIdeal ≤ P.asIdeal → h ∉ P.asIdeal →
      ∃ Q : PrimeSpectrum F, PrimeSpectrum.comap D.baseMap.toRingHom Q = P) :
    Function.Surjective (PrimeSpectrum.comap (D.chartMap h)) := by
  refine comap_surjective_of_field_lifts (R := MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h))
    (T := D.TargetLocalization h) (D.chartMap h) ?_
  intro K _ ψ
  exact D.exists_field_lift h hBsm hsurj ψ

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
