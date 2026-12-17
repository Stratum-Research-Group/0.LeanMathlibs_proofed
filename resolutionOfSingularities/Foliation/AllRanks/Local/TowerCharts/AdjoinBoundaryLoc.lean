import Foliation.AllRanks.Local.TowerCharts.ChartCoordPolyOmegaLoc

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists CodimOne.CurvesInputs IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable def adjoinBoundary (S : StrictHenselianSetting k Ω E) (F : IntermediateField k E) : Subalgebra k E :=
  Algebra.adjoin k ((F : Set E) ∪ Set.range S.regularParams)

noncomputable def adjoinBoundaryLoc (S : StrictHenselianSetting k Ω E) (F : IntermediateField k E) : Subalgebra k E :=
  localizationAt (adjoinBoundary S F) S.residueEvalKernel

variable {S : StrictHenselianSetting k Ω E} {F : IntermediateField k E}

theorem C0_eq_adjoinBoundaryLoc_liftField : paramPolyLocalization S = adjoinBoundaryLoc S S.liftField := rfl

theorem mem_Osh_of_le_liftFieldAlgClosure (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) {x : E} (hx : x ∈ F) : x ∈ S.strictHenselization := (hF hx).1

theorem adjoinBoundary_le_Osh (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) : adjoinBoundary S F ≤ S.strictHenselization :=
  Algebra.adjoin_le (by
    rintro x (hx | ⟨i, rfl⟩)
    · exact mem_Osh_of_le_liftFieldAlgClosure hS hF hx
    · exact n_mem_Osh_of_isStdRg hS i)

theorem adjoinBoundaryLoc_le_Osh (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) : adjoinBoundaryLoc S F ≤ S.strictHenselization :=
  localizationAt_Pn_le_Osh_of_isStdRg hS (adjoinBoundary_le_Osh hS hF)

theorem adjoinBoundary_le_adjoinBoundaryLoc (hS : S.IsStandardRings) : adjoinBoundary S F ≤ adjoinBoundaryLoc S F := le_localizationAt_Pn_of_isStdRg hS _

theorem mem_adjoinBoundaryLoc_of_mem (hS : S.IsStandardRings) {x : E} (hx : x ∈ F) : x ∈ adjoinBoundaryLoc S F :=
  adjoinBoundary_le_adjoinBoundaryLoc hS (Algebra.subset_adjoin (Or.inl hx))

theorem n_mem_adjoinBoundaryLoc (hS : S.IsStandardRings) (i : Fin S.dim) : S.regularParams i ∈ adjoinBoundaryLoc S F :=
  adjoinBoundary_le_adjoinBoundaryLoc hS (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem ev_ne_zero_of_mem_of_le_liftFieldAlgClosure (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) {x : E} (hx : x ∈ F) (h0 : x ≠ 0) :
    S.residueEval x ≠ 0 := by
  have hi : x⁻¹ ∈ F := inv_mem hx
  have e := hS.residueEval_mul _ (mem_Osh_of_le_liftFieldAlgClosure hS hF hx) _ (mem_Osh_of_le_liftFieldAlgClosure hS hF hi)
  rw [mul_inv_cancel₀ h0, StrictHenselianSetting.ev_one_of_isStdRg hS] at e
  intro h; rw [h, zero_mul] at e; exact one_ne_zero e

theorem algebraicIndependent_n_of_le_liftFieldAlgClosure (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) : AlgebraicIndependent F S.regularParams := by
  letI : Algebra F (FTaField_of_isStdRg hS) := (IntermediateField.inclusion hF).toRingHom.toAlgebra
  haveI : IsScalarTower F (FTaField_of_isStdRg hS) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (algebraicIndependent_param_FTaField_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent).restrictScalars
    (IntermediateField.inclusion hF).injective

theorem coe_adjoinBoundary_eq (S : StrictHenselianSetting k Ω E) (F : IntermediateField k E) :
    ((adjoinBoundary S F : Subalgebra k E) : Set E) = ((Algebra.adjoin F (Set.range S.regularParams) : Subalgebra F E) : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with hx | ⟨i, rfl⟩
      · exact (Algebra.adjoin F (Set.range S.regularParams)).algebraMap_mem (⟨x, hx⟩ : F)
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      have := (Algebra.adjoin F (Set.range S.regularParams)).algebraMap_mem (algebraMap k F r)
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
    | add x y _ _ hx hy => exact (adjoinBoundary S F).add_mem hx hy
    | mul x y _ _ hx hy => exact (adjoinBoundary S F).mul_mem hx hy

noncomputable def mvPolynomialEquivAdjoinBoundary (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) : MvPolynomial (Fin S.dim) F ≃+* adjoinBoundary S F :=
  let A := (algebraicIndependent_n_of_le_liftFieldAlgClosure hS hF).aevalEquiv
  { toFun := fun p => ⟨(A p : E), by rw [← SetLike.mem_coe, coe_adjoinBoundary_eq]; exact (A p).2⟩
    invFun := fun x => A.symm ⟨x, by
      have := x.2
      rw [← SetLike.mem_coe, coe_adjoinBoundary_eq] at this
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

theorem coe_mvPolynomialEquivAdjoinBoundary (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) (p : MvPolynomial (Fin S.dim) F) :
    ((mvPolynomialEquivAdjoinBoundary hS hF p : adjoinBoundary S F) : E) = MvPolynomial.aeval S.regularParams p := rfl

theorem comap_pnI_adjoinBoundary_eq_ker_constantCoeff (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) :
    (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF)).comap (mvPolynomialEquivAdjoinBoundary hS hF : MvPolynomial (Fin S.dim) F →+* _) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) F →+* F) := by
  ext p
  rw [Ideal.mem_comap, mem_evKernelIdeal, RingHom.mem_ker]
  let ψ : S.strictHenselization →+* Ω := (evAlgHom_of_isStdRg hS).toRingHom
  let j : F →+* S.strictHenselization := (algebraMap F E).codRestrict S.strictHenselization (fun x => mem_Osh_of_le_liftFieldAlgClosure hS hF x.2)
  let nO : Fin S.dim → S.strictHenselization := fun i => ⟨S.regularParams i, n_mem_Osh_of_isStdRg hS i⟩
  have e1 : (⟨((mvPolynomialEquivAdjoinBoundary hS hF p : _) : E), adjoinBoundary_le_Osh hS hF (mvPolynomialEquivAdjoinBoundary hS hF p).2⟩ : S.strictHenselization) = MvPolynomial.eval₂ j nO p := by
    apply Subtype.ext
    have := MvPolynomial.hom_eval₂ p j S.strictHenselization.val.toRingHom nO
    show MvPolynomial.aeval S.regularParams p = _
    rw [MvPolynomial.aeval_def]
    exact this.symm
  have e2 : S.residueEval ((mvPolynomialEquivAdjoinBoundary hS hF p : _) : E) = (ψ.comp j) (MvPolynomial.constantCoeff p) := by
    have h1 : S.residueEval ((mvPolynomialEquivAdjoinBoundary hS hF p : _) : E) = ψ (MvPolynomial.eval₂ j nO p) := by
      rw [← e1]; rfl
    rw [h1, MvPolynomial.hom_eval₂]
    have h2 : (fun i => ψ (nO i)) = 0 := funext fun i => ev_n_eq_zero_of_isStdRg hS i
    rw [h2, MvPolynomial.eval₂_zero_apply]
  show S.residueEval ((mvPolynomialEquivAdjoinBoundary hS hF p : _) : E) = 0 ↔ _
  rw [e2]
  exact map_eq_zero_iff _ (ψ.comp j).injective

theorem adjoinBoundaryLoc_isLocalization (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) :
    @IsLocalization.AtPrime _ _ (adjoinBoundaryLoc S F) _ (Subalgebra.inclusion (adjoinBoundary_le_adjoinBoundaryLoc hS)).toRingHom.toAlgebra
      (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF)) _ :=
  isLocalizationAtPrime_evKernelIdeal_of_between hS (L := adjoinBoundaryLoc S F) (adjoinBoundary_le_Osh hS hF) (adjoinBoundary_le_adjoinBoundaryLoc hS) le_rfl
    (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoinBoundary_le_Osh hS hF) (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)

theorem adjoinBoundaryLoc_isRegularLocalRing (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) : IsRegularLocalRing (adjoinBoundaryLoc S F) := by
  letI : Algebra (adjoinBoundary S F) (adjoinBoundaryLoc S F) := (Subalgebra.inclusion (adjoinBoundary_le_adjoinBoundaryLoc hS)).toRingHom.toAlgebra
  haveI := adjoinBoundaryLoc_isLocalization hS hF
  haveI : IsRegularRing (adjoinBoundary S F) := IsRegularRing.of_ringEquiv (mvPolynomialEquivAdjoinBoundary hS hF)
  haveI : IsRegularLocalRing (Localization.AtPrime (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF))) :=
    (isRegularRing_iff.1 inferInstance) _
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF)).primeCompl
      (Localization.AtPrime (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF))) (adjoinBoundaryLoc S F)).toRingEquiv

theorem ringKrullDim_adjoinBoundaryLoc (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) : ringKrullDim (adjoinBoundaryLoc S F) = S.dim := by
  letI : Algebra (adjoinBoundary S F) (adjoinBoundaryLoc S F) := (Subalgebra.inclusion (adjoinBoundary_le_adjoinBoundaryLoc hS)).toRingHom.toAlgebra
  haveI := adjoinBoundaryLoc_isLocalization hS hF
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF)) (adjoinBoundaryLoc S F)]
  have h := RingEquiv.height_comap (mvPolynomialEquivAdjoinBoundary hS hF) (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF))
  have h2 : (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF)).comap (mvPolynomialEquivAdjoinBoundary hS hF) =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin S.dim) F →+* F) := comap_pnI_adjoinBoundary_eq_ker_constantCoeff hS hF
  rw [h2, height_ker_constantCoeff] at h
  rw [← h]; rfl

theorem isUnit_adjoinBoundaryLoc_iff (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) (x : adjoinBoundaryLoc S F) :
    IsUnit x ↔ S.residueEval (x : E) ≠ 0 :=
  ⟨ev_ne_zero_of_isUnit_of_le_Osh hS (adjoinBoundaryLoc_le_Osh hS hF) x, isUnit_locAt_Pn_of_ev_ne_zero hS (adjoinBoundary_le_Osh hS hF) x⟩

theorem mvPolynomial_eq_C_constantCoeff_add_sum_X_mul {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (p : MvPolynomial σ R) :
    ∃ q : σ → MvPolynomial σ R, p = MvPolynomial.C (MvPolynomial.constantCoeff p) + ∑ i, MvPolynomial.X i * q i := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨q1, h1⟩ := hp
    obtain ⟨q2, h2⟩ := hq
    refine ⟨q1 + q2, ?_⟩
    rw [map_add, map_add]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    conv_lhs => rw [h1, h2]
    ring
  | mul_X p n _ =>
    refine ⟨fun i => if i = n then p else 0, ?_⟩
    simp [mul_comm]

theorem exists_eq_sum_n_mul_of_ev_eq_zero (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) (a : adjoinBoundary S F) (ha : S.residueEval (a : E) = 0) :
    ∃ g : Fin S.dim → adjoinBoundary S F, (a : E) = ∑ i, S.regularParams i * (g i : E) := by
  classical
  set p := (mvPolynomialEquivAdjoinBoundary hS hF).symm a with hp
  have hpa : mvPolynomialEquivAdjoinBoundary hS hF p = a := (mvPolynomialEquivAdjoinBoundary hS hF).apply_symm_apply a
  have hcc : MvPolynomial.constantCoeff p = 0 := by
    have : p ∈ (evKernelIdeal hS _ (adjoinBoundary_le_Osh hS hF)).comap (mvPolynomialEquivAdjoinBoundary hS hF : MvPolynomial (Fin S.dim) F →+* _) := by
      rw [Ideal.mem_comap, mem_evKernelIdeal]
      show S.residueEval ((mvPolynomialEquivAdjoinBoundary hS hF p : adjoinBoundary S F) : E) = 0
      rw [hpa]; exact ha
    rw [comap_pnI_adjoinBoundary_eq_ker_constantCoeff hS hF, RingHom.mem_ker] at this
    exact this
  obtain ⟨q, hq⟩ := mvPolynomial_eq_C_constantCoeff_add_sum_X_mul p
  refine ⟨fun i => mvPolynomialEquivAdjoinBoundary hS hF (q i), ?_⟩
  rw [← hpa, coe_mvPolynomialEquivAdjoinBoundary, hq, hcc, map_zero, zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.aeval_X, coe_mvPolynomialEquivAdjoinBoundary]

theorem mem_span_n_of_ev_eq_zero (hS : S.IsStandardRings) (hF : F ≤ FTaField_of_isStdRg hS) (x : adjoinBoundaryLoc S F) (hx : S.residueEval (x : E) = 0) :
    x ∈ Ideal.span {y : adjoinBoundaryLoc S F | ∃ i, (y : E) = S.regularParams i} := by
  obtain ⟨a, ha, b, hb, hb0, hxe⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS (adjoinBoundary_le_Osh hS hF) x.2
  have hbne : b ≠ 0 := fun h => hb0 (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
  have hae : a = (x : E) * b := by rw [hxe, div_mul_cancel₀ _ hbne]
  have ha0 : S.residueEval a = 0 := by
    rw [hae, hS.residueEval_mul _ (adjoinBoundaryLoc_le_Osh hS hF x.2) _ (adjoinBoundary_le_Osh hS hF hb), hx, zero_mul]
  obtain ⟨g, hg⟩ := exists_eq_sum_n_mul_of_ev_eq_zero hS hF ⟨a, ha⟩ ha0
  have hgb : ∀ i, (g i : E) / b ∈ adjoinBoundaryLoc S F := fun i => div_mem_localizationAt_Pn_ringPart (g i).2 hb hb0
  have hx' : x = ∑ i, (⟨S.regularParams i, n_mem_adjoinBoundaryLoc hS i⟩ : adjoinBoundaryLoc S F) * ⟨(g i : E) / b, hgb i⟩ := by
    apply Subtype.ext
    rw [hxe, show (a : E) = ∑ i, S.regularParams i * (g i : E) from hg, Finset.sum_div]
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc]
  rw [hx']
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

end Foliation.AllRanks.Local.TowerCharts
