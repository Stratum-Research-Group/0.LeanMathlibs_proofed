import Foliation.Curves.LocalToGlobal.StrictHenselizationIsHenselizationOfEssEtale
import Foliation.Curves.LocalToGlobal.HeightCoordinateIdeal

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem adjoin_liftField_coords_le_Osh (hS : S.IsStandard) : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ S.strictHenselization :=
  (adjoin_liftField_coords_le_Osharp hS).trans hS.kummerNormalization_le

theorem adjoin_liftField_coords_eq_adjoin_over_liftField (hS : S.IsStandard) :
    ((Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) : Subalgebra k E) : Set E) =
      ((Algebra.adjoin S.liftField (Set.range S.regularParams) : Subalgebra S.liftField E) : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with hx | ⟨i, rfl⟩
      · exact (Algebra.adjoin S.liftField (Set.range S.regularParams)).algebraMap_mem (⟨x, hx⟩ : S.liftField)
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      have := (Algebra.adjoin S.liftField (Set.range S.regularParams)).algebraMap_mem (algebraMap k S.liftField r)
      rw [← IsScalarTower.algebraMap_apply] at this
      exact this
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    | algebraMap f => exact Algebra.subset_adjoin (Or.inl f.2)
    | add x y _ _ hx hy => exact (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)).add_mem hx hy
    | mul x y _ _ hx hy => exact (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)).mul_mem hx hy

noncomputable def mvPolynomialEquivAdjoinCoords (hS : S.IsStandard) :
    MvPolynomial (Fin S.dim) S.liftField ≃+* Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) :=
  let A := (algebraicIndependent_n_liftField hS regularSystemOfParametersAlgebraicIndependent).aevalEquiv
  { toFun := fun p => ⟨(A p : E), by rw [← SetLike.mem_coe, adjoin_liftField_coords_eq_adjoin_over_liftField hS]; exact (A p).2⟩
    invFun := fun x => A.symm ⟨x, by
      have := x.2
      rw [← SetLike.mem_coe, adjoin_liftField_coords_eq_adjoin_over_liftField hS] at this
      exact this⟩
    left_inv := fun p => A.symm_apply_apply p
    right_inv := fun x => Subtype.ext (by
      show ((A (A.symm _) : _) : E) = x
      rw [A.apply_symm_apply])
    map_mul' := fun p q => Subtype.ext (by
      show ((A (p * q) : _) : E) = (A p : E) * (A q : E)
      rw [map_mul]; rfl)
    map_add' := fun p q => Subtype.ext (by
      show ((A (p + q) : _) : E) = (A p : E) + (A q : E)
      rw [map_add]; rfl) }

theorem coe_mvPolynomialEquivAdjoinCoords (hS : S.IsStandard) (p : MvPolynomial (Fin S.dim) S.liftField) :
    ((mvPolynomialEquivAdjoinCoords hS p : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) : E) = MvPolynomial.aeval S.regularParams p := rfl

theorem comap_kerEvPrime_mvPolynomialEquivAdjoinCoords (hS : S.IsStandard) :
    (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS)).comap (mvPolynomialEquivAdjoinCoords hS : MvPolynomial (Fin S.dim) S.liftField →+* _) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) S.liftField →+* S.liftField) := by
  ext p
  rw [Ideal.mem_comap, mem_kerEvPrime, RingHom.mem_ker]
  let ψ : S.strictHenselization →+* Ω := (evAlgHom hS).toRingHom
  let j : S.liftField →+* S.strictHenselization := (algebraMap S.liftField E).codRestrict S.strictHenselization (fun x => liftField_subset_Osh hS x.2)
  let nO : Fin S.dim → S.strictHenselization := fun i => ⟨S.regularParams i, n_mem_Osh hS i⟩
  have e1 : (⟨((mvPolynomialEquivAdjoinCoords hS p : _) : E), adjoin_liftField_coords_le_Osh hS (mvPolynomialEquivAdjoinCoords hS p).2⟩ : S.strictHenselization) = MvPolynomial.eval₂ j nO p := by
    apply Subtype.ext
    have := MvPolynomial.hom_eval₂ p j S.strictHenselization.val.toRingHom nO
    show MvPolynomial.aeval S.regularParams p = _
    rw [MvPolynomial.aeval_def]
    exact this.symm
  have e2 : S.residueEval ((mvPolynomialEquivAdjoinCoords hS p : _) : E) = (ψ.comp j) (MvPolynomial.constantCoeff p) := by
    have h1 : S.residueEval ((mvPolynomialEquivAdjoinCoords hS p : _) : E) = ψ (MvPolynomial.eval₂ j nO p) := by
      rw [← e1]; rfl
    rw [h1, MvPolynomial.hom_eval₂]
    have h2 : (fun i => ψ (nO i)) = 0 := funext fun i => ev_n_eq_zero hS i
    rw [h2, MvPolynomial.eval₂_zero_apply]
  show S.residueEval ((mvPolynomialEquivAdjoinCoords hS p : _) : E) = 0 ↔ _
  rw [e2]
  exact map_eq_zero_iff _ (ψ.comp j).injective

theorem adjoin_liftField_coords_le_coordinatePolynomialLocalization (hS : S.IsStandard) : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ coordinatePolynomialLocalization S := StrictHenselianSetting.le_localizationAt hS _

theorem coordinatePolynomialLocalization_isLocalization (hS : S.IsStandard) :
    @IsLocalization.AtPrime _ _ (coordinatePolynomialLocalization S) _ (Subalgebra.inclusion (adjoin_liftField_coords_le_coordinatePolynomialLocalization hS)).toRingHom.toAlgebra
      (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS)) _ :=
  isLocalization_atPrime_kerEvPrime_of_between hS (L := coordinatePolynomialLocalization S) (adjoin_liftField_coords_le_Osh hS) (adjoin_liftField_coords_le_coordinatePolynomialLocalization hS) le_rfl
    (fun b hb h0 => StrictHenselianSetting.inv_mem_localizationAt hS (adjoin_liftField_coords_le_Osh hS) (StrictHenselianSetting.le_localizationAt hS _ hb) h0)

theorem coordinatePolynomialLocalization_isRegularLocalRing (hS : S.IsStandard) : IsRegularLocalRing (coordinatePolynomialLocalization S) := by
  letI : Algebra (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) (coordinatePolynomialLocalization S) :=
    (Subalgebra.inclusion (adjoin_liftField_coords_le_coordinatePolynomialLocalization hS)).toRingHom.toAlgebra
  haveI := coordinatePolynomialLocalization_isLocalization hS
  haveI : IsRegularRing (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) := IsRegularRing.of_ringEquiv (mvPolynomialEquivAdjoinCoords hS)
  haveI : IsRegularLocalRing (Localization.AtPrime (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS))) :=
    (isRegularRing_iff.1 inferInstance) _
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS)).primeCompl
      (Localization.AtPrime (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS))) (coordinatePolynomialLocalization S)).toRingEquiv

theorem ringKrullDim_coordinatePolynomialLocalization (hS : S.IsStandard) : ringKrullDim (coordinatePolynomialLocalization S) = S.dim := by
  letI : Algebra (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) (coordinatePolynomialLocalization S) :=
    (Subalgebra.inclusion (adjoin_liftField_coords_le_coordinatePolynomialLocalization hS)).toRingHom.toAlgebra
  haveI := coordinatePolynomialLocalization_isLocalization hS
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS)) (coordinatePolynomialLocalization S)]
  have h := RingEquiv.height_comap (mvPolynomialEquivAdjoinCoords hS) (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS))
  have h2 : (kerEvPrime hS _ (adjoin_liftField_coords_le_Osh hS)).comap (mvPolynomialEquivAdjoinCoords hS) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) S.liftField →+* S.liftField) := comap_kerEvPrime_mvPolynomialEquivAdjoinCoords hS
  rw [h2, height_ker_constantCoeff] at h
  rw [← h]; rfl

end Foliation.Curves.LocalToGlobal
