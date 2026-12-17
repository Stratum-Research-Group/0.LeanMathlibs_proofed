import Foliation.AllRanks.Local.TowerCharts.LocalIndEtaleLocalization
import Foliation.CodimOne.CurvesInputs.StrictHenselizationIsHenselization
import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists CodimOne.CurvesInputs IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable def chartCoordLift (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index → E :=
  fun e => S.residueEvalInv (c.coord e)

noncomputable def chartCoordField (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range (chartCoordLift S c))

noncomputable def chartCoordPolyOmega (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  Algebra.adjoin k ((chartCoordField S c : Set E) ∪ Set.range (S.scaledParam M))

noncomputable def chartCoordOmegaAdjoin (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  Algebra.adjoin k (Set.range (chartCoordLift S c) ∪ Set.range (S.scaledParam M))

noncomputable def chartCoordPolyOmegaLoc (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  localizationAt (chartCoordPolyOmega S c M) S.residueEvalKernel

variable {S : StrictHenselianSetting k Ω E} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem chartCoordLift_mem_liftFieldAlgClosure (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) (e) : chartCoordLift S c e ∈ S.liftFieldAlgClosure :=
  (up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS (chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS h7 hc e)).1

theorem chartCoordField_le_liftFieldAlgClosure (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) : chartCoordField S c ≤ FTaField_of_isStdRg hS :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨e, rfl⟩; exact chartCoordLift_mem_liftFieldAlgClosure hS h7 hc e)

theorem mem_Osh_of_mem_chartCoordField (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {x : E} (hx : x ∈ chartCoordField S c) :
    x ∈ S.strictHenselization :=
  (chartCoordField_le_liftFieldAlgClosure hS h7 hc hx).1

theorem chartCoordPolyOmega_le_Osh (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    chartCoordPolyOmega S c M ≤ S.strictHenselization :=
  Algebra.adjoin_le (by
    rintro x (hx | ⟨i, rfl⟩)
    · exact mem_Osh_of_mem_chartCoordField hS h7 hc hx
    · exact omega_mem_Osh_of_isStdRg hS hM i)

theorem chartCoordOmegaAdjoin_le_chartCoordPolyOmega : chartCoordOmegaAdjoin S c M ≤ chartCoordPolyOmega S c M :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ fun _ hx => IntermediateField.subset_adjoin k _ hx)

theorem algebraicIndependent_omega_chartCoordField (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent (chartCoordField S c) (S.scaledParam M) := by
  have h := algebraicIndependent_omega_up_chartCoordinates_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM
  have h2 := (AlgebraicIndependent.sumElim_iff.1 h).2
  exact IntermediateField.algebraicIndependent_adjoin_iff.2 h2

theorem coe_chartCoordPolyOmega_eq_adjoin (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    ((chartCoordPolyOmega S c M : Subalgebra k E) : Set E) =
      ((Algebra.adjoin (chartCoordField S c) (Set.range (S.scaledParam M)) : Subalgebra (chartCoordField S c) E) : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with hx | ⟨i, rfl⟩
      · exact (Algebra.adjoin (chartCoordField S c) (Set.range (S.scaledParam M))).algebraMap_mem (⟨x, hx⟩ : chartCoordField S c)
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      have := (Algebra.adjoin (chartCoordField S c) (Set.range (S.scaledParam M))).algebraMap_mem (algebraMap k (chartCoordField S c) r)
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
    | add x y _ _ hx hy => exact (chartCoordPolyOmega S c M).add_mem hx hy
    | mul x y _ _ hx hy => exact (chartCoordPolyOmega S c M).mul_mem hx hy

noncomputable def mvPolynomialEquivChartCoordPolyOmega (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    MvPolynomial (Fin S.dim) (chartCoordField S c) ≃+* chartCoordPolyOmega S c M :=
  let A := (algebraicIndependent_omega_chartCoordField hS hP hc hM).aevalEquiv
  { toFun := fun p => ⟨(A p : E), by rw [← SetLike.mem_coe, coe_chartCoordPolyOmega_eq_adjoin]; exact (A p).2⟩
    invFun := fun x => A.symm ⟨x, by
      have := x.2
      rw [← SetLike.mem_coe, coe_chartCoordPolyOmega_eq_adjoin] at this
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

theorem coe_mvPolynomialEquivChartCoordPolyOmega (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (p : MvPolynomial (Fin S.dim) (chartCoordField S c)) :
    ((mvPolynomialEquivChartCoordPolyOmega hS hP hc hM p : chartCoordPolyOmega S c M) : E) = MvPolynomial.aeval (S.scaledParam M) p := rfl

theorem comap_pnI_chartCoordPolyOmega_eq_ker_constantCoeff (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM)).comap (mvPolynomialEquivChartCoordPolyOmega hS hP hc hM : MvPolynomial (Fin S.dim) (chartCoordField S c) →+* _) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) (chartCoordField S c) →+* chartCoordField S c) := by
  ext p
  rw [Ideal.mem_comap, mem_evKernelIdeal, RingHom.mem_ker]
  let ψ : S.strictHenselization →+* Ω := (evAlgHom_of_isStdRg hS).toRingHom
  let j : chartCoordField S c →+* S.strictHenselization := (algebraMap (chartCoordField S c) E).codRestrict S.strictHenselization (fun x => mem_Osh_of_mem_chartCoordField hS hP.c1L7 hc x.2)
  let nO : Fin S.dim → S.strictHenselization := fun i => ⟨S.scaledParam M i, omega_mem_Osh_of_isStdRg hS hM i⟩
  have e1 : (⟨((mvPolynomialEquivChartCoordPolyOmega hS hP hc hM p : _) : E), chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM (mvPolynomialEquivChartCoordPolyOmega hS hP hc hM p).2⟩ : S.strictHenselization) =
      MvPolynomial.eval₂ j nO p := by
    apply Subtype.ext
    have := MvPolynomial.hom_eval₂ p j S.strictHenselization.val.toRingHom nO
    show MvPolynomial.aeval (S.scaledParam M) p = _
    rw [MvPolynomial.aeval_def]
    exact this.symm
  have e2 : S.residueEval ((mvPolynomialEquivChartCoordPolyOmega hS hP hc hM p : _) : E) = (ψ.comp j) (MvPolynomial.constantCoeff p) := by
    have h1 : S.residueEval ((mvPolynomialEquivChartCoordPolyOmega hS hP hc hM p : _) : E) = ψ (MvPolynomial.eval₂ j nO p) := by
      rw [← e1]; rfl
    rw [h1, MvPolynomial.hom_eval₂]
    have h2 : (fun i => ψ (nO i)) = 0 := funext fun i => CodimOne.CurvesInputs.ev_omega_eq_zero hP.b2L2 hM i
    rw [h2, MvPolynomial.eval₂_zero_apply]
  show S.residueEval ((mvPolynomialEquivChartCoordPolyOmega hS hP hc hM p : _) : E) = 0 ↔ _
  rw [e2]
  exact map_eq_zero_iff _ (ψ.comp j).injective

theorem chartCoordPolyOmega_le_chartCoordPolyOmegaLoc (hS : S.IsStandardRings) : chartCoordPolyOmega S c M ≤ chartCoordPolyOmegaLoc S c M := le_localizationAt_Pn_of_isStdRg hS _

theorem chartCoordPolyOmegaLoc_isLocalization (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    @IsLocalization.AtPrime _ _ (chartCoordPolyOmegaLoc S c M) _ (Subalgebra.inclusion (chartCoordPolyOmega_le_chartCoordPolyOmegaLoc hS)).toRingHom.toAlgebra
      (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM)) _ :=
  isLocalizationAtPrime_evKernelIdeal_of_between hS (L := chartCoordPolyOmegaLoc S c M) (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM) (chartCoordPolyOmega_le_chartCoordPolyOmegaLoc hS) le_rfl
    (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM) (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)

theorem chartCoordPolyOmegaLoc_isRegularLocalRing (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsRegularLocalRing (chartCoordPolyOmegaLoc S c M) := by
  letI : Algebra (chartCoordPolyOmega S c M) (chartCoordPolyOmegaLoc S c M) := (Subalgebra.inclusion (chartCoordPolyOmega_le_chartCoordPolyOmegaLoc hS)).toRingHom.toAlgebra
  haveI := chartCoordPolyOmegaLoc_isLocalization hS hP hc hM
  haveI : IsRegularRing (chartCoordPolyOmega S c M) := IsRegularRing.of_ringEquiv (mvPolynomialEquivChartCoordPolyOmega hS hP hc hM)
  haveI : IsRegularLocalRing (Localization.AtPrime (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM))) :=
    (isRegularRing_iff.1 inferInstance) _
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM)).primeCompl
      (Localization.AtPrime (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM))) (chartCoordPolyOmegaLoc S c M)).toRingEquiv

theorem ringKrullDim_chartCoordPolyOmegaLoc (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ringKrullDim (chartCoordPolyOmegaLoc S c M) = S.dim := by
  letI : Algebra (chartCoordPolyOmega S c M) (chartCoordPolyOmegaLoc S c M) := (Subalgebra.inclusion (chartCoordPolyOmega_le_chartCoordPolyOmegaLoc hS)).toRingHom.toAlgebra
  haveI := chartCoordPolyOmegaLoc_isLocalization hS hP hc hM
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM)) (chartCoordPolyOmegaLoc S c M)]
  have h := RingEquiv.height_comap (mvPolynomialEquivChartCoordPolyOmega hS hP hc hM) (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM))
  have h2 : (evKernelIdeal hS _ (chartCoordPolyOmega_le_Osh hS hP.c1L7 hc hM)).comap (mvPolynomialEquivChartCoordPolyOmega hS hP hc hM) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) (chartCoordField S c) →+* chartCoordField S c) := comap_pnI_chartCoordPolyOmega_eq_ker_constantCoeff hS hP hc hM
  rw [h2, height_ker_constantCoeff] at h
  rw [← h]; rfl

end Foliation.AllRanks.Local.TowerCharts
