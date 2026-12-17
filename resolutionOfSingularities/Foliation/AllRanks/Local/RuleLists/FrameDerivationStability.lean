import Foliation.AllRanks.Local.RuleLists.DerivationStableFields
import Foliation.Compat.Valuations.DerivationExtension
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

universe u

namespace Foliation.AllRanks.Local.RuleLists.FrameDerivation

open Curves.LocalToGlobal StrictHenselianSetting CodimOne.CurvesInputs GradedData Foliation.Statement RuleLists

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem coefficientFieldLifts_of_toIsStandardRings (hS : S.IsStandardRings) : CoefficientFieldLifts S :=
  coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent (isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS)

noncomputable def frameDerivationBasisValues (S : StrictHenselianSetting k Ω E) (q : S.CoordIndex) : Fin S.dim ⊕ S.CoordIndex → E :=
  Sum.elim (fun _ => 0) (fun p => if p = q then (if q.isLeft then S.residueCoordLift q else 1) else 0)

noncomputable def frameDerivation (S : StrictHenselianSetting k Ω E) (q : S.CoordIndex) : Derivation k E E := by
  classical exact if h : ∃ θ : Derivation k E E, ∀ j, θ (CodimOne.CurvesInputs.paramCoordBasis S j) = frameDerivationBasisValues S q j then h.choose else 0

theorem frameDerivation_apply_basis (hS : S.IsStandardRings) (q : S.CoordIndex) : ∀ j, frameDerivation S q (CodimOne.CurvesInputs.paramCoordBasis S j) = frameDerivationBasisValues S q j := by
  have h := exists_derivation_paramCoordBasis_values hS (FrameDerivation.coefficientFieldLifts_of_toIsStandardRings hS) (frameDerivationBasisValues S q)
  unfold frameDerivation
  rw [dif_pos h]
  exact h.choose_spec

theorem frameDerivation_apply_n (hS : S.IsStandardRings) (q : S.CoordIndex) (i : Fin S.dim) : frameDerivation S q (S.regularParams i) = 0 :=
  frameDerivation_apply_basis hS q (.inl i)

theorem frameDerivation_apply_residueCoordLift (hS : S.IsStandardRings) (q p : S.CoordIndex) :
    frameDerivation S q (S.residueCoordLift p) = if p = q then (if q.isLeft then S.residueCoordLift q else 1) else 0 :=
  frameDerivation_apply_basis hS q (.inr p)

theorem isAlgebraic_trans_intermediateField {F1 F2 : IntermediateField k E} {x : E} (hx : IsIntegral F1 x)
    (hF1 : ∀ y ∈ F1, IsAlgebraic F2 y) : IsAlgebraic F2 x := by
  set AG := algebraicClosure F2 E with hAG
  have hle : F1 ≤ AG.restrictScalars k := fun y hy => by
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]; exact hF1 y hy
  have h1 : IsIntegral (AG.restrictScalars k) x := isIntegral_of_intermediateField_le hle hx
  let φ : (AG.restrictScalars k) →+* AG :=
    { toFun := fun y => ⟨y, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h2 : IsIntegral AG x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id E) (by ext y; rfl) h1
    simpa using this
  exact (isIntegral_trans (R := F2) x h2).isAlgebraic

section
variable (hS : S.IsStandardRings)
include hS

theorem frameDerivation_mapsTo_basisField (q : S.CoordIndex) : ∀ a ∈ CodimOne.CurvesInputs.paramCoordField S, frameDerivation S q a ∈ CodimOne.CurvesInputs.paramCoordField S := by
  apply derivation_mapsTo_intermediateFieldAdjoin
  rintro _ ⟨j, rfl⟩
  rw [frameDerivation_apply_basis hS q j]
  rcases j with i | p
  · exact (CodimOne.CurvesInputs.paramCoordField S).zero_mem
  · show (if p = q then (if q.isLeft then S.residueCoordLift q else 1) else 0) ∈ CodimOne.CurvesInputs.paramCoordField S
    split_ifs
    · exact residueCoordLift_mem_paramCoordField hS (FrameDerivation.coefficientFieldLifts_of_toIsStandardRings hS) q
    · exact (CodimOne.CurvesInputs.paramCoordField S).one_mem
    · exact (CodimOne.CurvesInputs.paramCoordField S).zero_mem

noncomputable def fieldAdjoinBoundary (S : StrictHenselianSetting k Ω E) : IntermediateField k E :=
  (IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i}).restrictScalars k

theorem Osharp_le_fieldAdjoinBoundary : (S.kummerNormalization : Set E) ⊆ fieldAdjoinBoundary S := by
  intro h hh
  have : h ∈ (S.kummerNormalization : Set E) := hh
  rw [hS.kummerNormalization_eq] at this
  exact this.1

theorem K_le_fieldAdjoinBoundary : (S.functionField : Set E) ⊆ fieldAdjoinBoundary S := by
  intro x hx
  show x ∈ (IntermediateField.adjoin S.functionField _).restrictScalars k
  rw [IntermediateField.mem_restrictScalars]
  exact (IntermediateField.adjoin S.functionField _).algebraMap_mem ⟨x, hx⟩

theorem basisField_le_fieldAdjoinBoundary : CodimOne.CurvesInputs.paramCoordField S ≤ fieldAdjoinBoundary S := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  rcases j with i | p
  · exact Osharp_le_fieldAdjoinBoundary hS (hS.regularParams_mem i)
  · exact K_le_fieldAdjoinBoundary hS (CodimOne.CurvesInputs.O_subset_K hS (residueCoordLift_mem_O_and_inv_mem_O hS p).1)

theorem frameDerivation_mapsTo_fieldAdjoinBoundary (q : S.CoordIndex) : ∀ a ∈ fieldAdjoinBoundary S, frameDerivation S q a ∈ fieldAdjoinBoundary S := by
  haveI := hS.charZero
  intro a ha
  exact derivation_mem_of_isIntegral _ (basisField_le_fieldAdjoinBoundary hS) (frameDerivation_mapsTo_basisField hS q) ha (isAlgebraic_paramCoordField hS (FrameDerivation.coefficientFieldLifts_of_toIsStandardRings hS) a).isIntegral

noncomputable def fieldAdjoinCoordAndPowN (S : StrictHenselianSetting k Ω E) : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range S.residueCoordLift ∪ Set.range (fun i => S.regularParams i ^ S.rootDegree))

theorem frameDerivation_mapsTo_fieldAdjoinCoordAndPowN (q : S.CoordIndex) : ∀ a ∈ fieldAdjoinCoordAndPowN S, frameDerivation S q a ∈ fieldAdjoinCoordAndPowN S := by
  apply derivation_mapsTo_intermediateFieldAdjoin
  rintro _ (⟨p, rfl⟩ | ⟨i, rfl⟩)
  · rw [frameDerivation_apply_residueCoordLift hS q p]
    split_ifs
    · exact IntermediateField.subset_adjoin k _ (Or.inl ⟨q, rfl⟩)
    · exact (fieldAdjoinCoordAndPowN S).one_mem
    · exact (fieldAdjoinCoordAndPowN S).zero_mem
  · rw [Derivation.leibniz_pow, frameDerivation_apply_n hS q i, smul_zero, smul_zero]
    exact (fieldAdjoinCoordAndPowN S).zero_mem

theorem basisField_isAlgebraic_fieldAdjoinCoordAndPowN : ∀ y ∈ CodimOne.CurvesInputs.paramCoordField S, IsAlgebraic (fieldAdjoinCoordAndPowN S) y := by
  have hle : CodimOne.CurvesInputs.paramCoordField S ≤ (algebraicClosure (fieldAdjoinCoordAndPowN S) E).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    rcases j with i | p
    · show IsAlgebraic (fieldAdjoinCoordAndPowN S) (S.regularParams i)
      refine IsAlgebraic.of_pow hS.rootDegree_pos ?_
      exact isAlgebraic_algebraMap (⟨S.regularParams i ^ S.rootDegree, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ : fieldAdjoinCoordAndPowN S)
    · show IsAlgebraic (fieldAdjoinCoordAndPowN S) (S.residueCoordLift p)
      exact isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ (Or.inl ⟨p, rfl⟩)⟩ : fieldAdjoinCoordAndPowN S)
  intro y hy
  have := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

end

theorem n_pow_m_mem_K (hG : IsGradedStandard S) (l : Fin S.dim) : S.regularParams l ^ S.rootDegree ∈ S.functionField := by
  have hS := hG.toIsStandardRings
  obtain ⟨a, c, hc, hl⟩ := hG.regularParams_homogeneous l
  rw [hl, mul_pow]
  refine S.functionField.mul_mem (pow_mem hc _) ?_
  unfold boundaryMonomial
  rw [← Finset.prod_pow]
  refine S.functionField.prod_mem fun i _ => ?_
  split_ifs with hi
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact zpow_mem (CodimOne.CurvesInputs.O_subset_K hS (hS.regularParams_pow_mem i hi)) _
  · rw [one_pow]; exact S.functionField.one_mem

theorem fieldAdjoinCoordAndPowN_le_K (hG : IsGradedStandard S) : fieldAdjoinCoordAndPowN S ≤ S.functionField := by
  rw [fieldAdjoinCoordAndPowN, IntermediateField.adjoin_le_iff]
  rintro _ (⟨p, rfl⟩ | ⟨i, rfl⟩)
  · exact CodimOne.CurvesInputs.O_subset_K hG.toIsStandardRings (residueCoordLift_mem_O_and_inv_mem_O hG.toIsStandardRings p).1
  · exact n_pow_m_mem_K hG i

theorem frameDerivation_mapsTo_K (hG : IsGradedStandard S) (q : S.CoordIndex) : ∀ a ∈ S.functionField, frameDerivation S q a ∈ S.functionField := by
  have hS := hG.toIsStandardRings
  haveI := hS.charZero
  intro a ha
  refine derivation_mem_of_isIntegral _ (fieldAdjoinCoordAndPowN_le_K hG) (frameDerivation_mapsTo_fieldAdjoinCoordAndPowN hS q) ha ?_
  exact (isAlgebraic_trans_intermediateField (isAlgebraic_paramCoordField hS (FrameDerivation.coefficientFieldLifts_of_toIsStandardRings hS) a).isIntegral (basisField_isAlgebraic_fieldAdjoinCoordAndPowN hS)).isIntegral

section
variable (hS : S.IsStandardRings)
include hS

theorem frameDerivation_mapsTo_liftField (q : S.CoordIndex) : ∀ a ∈ S.liftField, frameDerivation S q a ∈ S.liftField := by
  apply derivation_mapsTo_intermediateFieldAdjoin
  rintro _ ⟨p, rfl⟩
  rw [frameDerivation_apply_residueCoordLift hS q p]
  split_ifs
  · exact IntermediateField.subset_adjoin k _ ⟨q, rfl⟩
  · exact S.liftField.one_mem
  · exact S.liftField.zero_mem

theorem frameDerivation_mapsTo_adjoin_liftField_n (q : S.CoordIndex) : ∀ a ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams),
    frameDerivation S q a ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) := by
  apply derivation_mapsTo_algebraAdjoin
  rintro x (hx | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (frameDerivation_mapsTo_liftField hS q x hx))
  · rw [frameDerivation_apply_n hS q i]; exact Subalgebra.zero_mem _

theorem frameDerivation_mapsTo_localPolynomialRing (q : S.CoordIndex) : ∀ a ∈ paramPolyLocalization S, frameDerivation S q a ∈ paramPolyLocalization S := by
  apply derivation_mapsTo_localizationAt _ _ _ (frameDerivation_mapsTo_adjoin_liftField_n hS q)
  intro b hb hbP hbb
  have hbO := adjoin_liftField_n_le_Osh hS hb
  apply hbP
  have h2 : S.residueEval (b * b) = 0 := hbb
  rw [hS.residueEval_mul _ hbO _ hbO] at h2
  exact mul_self_eq_zero.1 h2

theorem frameDerivation_mapsTo_Osharp (q : S.CoordIndex) : ∀ h ∈ S.kummerNormalization, frameDerivation S q h ∈ S.kummerNormalization := by
  letI : Algebra (paramPolyLocalization S) S.kummerNormalization :=
    (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra
  haveI : IsScalarTower k (paramPolyLocalization S) S.kummerNormalization := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale (paramPolyLocalization S) S.kummerNormalization :=
    Curves.Local.Uniformization.formallyEtale_of_essentiallyEtale (Osharp_essentiallyEtale_over_paramPolyLocalization hS)
  haveI : IsScalarTower (paramPolyLocalization S) S.kummerNormalization E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set θ := frameDerivation S q with hθ
  let D0 : Derivation k (paramPolyLocalization S) S.kummerNormalization := Derivation.mk'
    { toFun := fun c => ⟨θ c, paramPolyLocalization_le_Osharp hS (frameDerivation_mapsTo_localPolynomialRing hS q c c.2)⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      show θ ((a : E) * (b : E)) = (a : E) * θ b + (b : E) * θ a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]))
  obtain ⟨D', hD'⟩ := Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.exists_comp_algebraMap_eq_of_formallyEtale (R := k) (S := paramPolyLocalization S) (T := S.kummerNormalization) (M := S.kummerNormalization) D0
  let D1 : Derivation k S.kummerNormalization E := (Algebra.linearMap S.kummerNormalization E).compDer D'
  let D2 : Derivation k S.kummerNormalization E := Derivation.mk'
    { toFun := fun h => θ h
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      show θ ((a : E) * (b : E)) = a • θ b + b • θ a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rfl)
  have hU : D1 = D2 := by
    refine Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.ext_of_formallyUnramified (R := k) (S := paramPolyLocalization S) (T := S.kummerNormalization) (M := E) D1 D2 fun s => ?_
    show ((D' (algebraMap _ S.kummerNormalization s) : S.kummerNormalization) : E) = θ (s : E)
    rw [hD' s]
    rfl
  intro h hh
  have := congrArg (fun D : Derivation k S.kummerNormalization E => D ⟨h, hh⟩) hU
  have e2 : θ h = ((D' ⟨h, hh⟩ : S.kummerNormalization) : E) := this.symm
  rw [e2]
  exact (D' ⟨h, hh⟩).2

end

theorem isTangentDerivation_iff_derivParamResidue_eq_zero (hS : S.IsStandardRings) (X : Derivation k E E) (hX : IsLogDerivation S X) :
    IsTangentDerivation S X ↔ ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0 := by
  constructor
  · intro hT l _
    exact hT _ (hS.regularParams_mem l) (CodimOne.CurvesInputs.ev_n_eq_zero hS l)
  · intro hE h hh h0
    have hmem : (⟨h, hh⟩ : S.kummerNormalization) ∈ paramIdeal S := (mem_paramIdeal_iff hS _).2 h0
    suffices H : ∀ x : S.kummerNormalization, x ∈ paramIdeal S → S.residueEval (X x) = 0 from H _ hmem
    intro x hx
    unfold paramIdeal at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi⟩ := hy
      rw [hi]
      by_cases hir : (i : ℕ) < S.numRoots
      · obtain ⟨g, hg, hXg⟩ := hX.2 i hir
        rw [hXg, hS.residueEval_mul _ (hS.kummerNormalization_le (hS.regularParams_mem i)) _ (hS.kummerNormalization_le hg), CodimOne.CurvesInputs.ev_n_eq_zero hS i, zero_mul]
      · exact hE i (not_lt.1 hir)
    | zero => simp [CodimOne.CurvesInputs.ev_zero hS]
    | add y z _ _ hy hz =>
      show S.residueEval (X ((y : E) + (z : E))) = 0
      rw [map_add, hS.residueEval_add _ (hS.kummerNormalization_le (hX.1 _ y.2)) _ (hS.kummerNormalization_le (hX.1 _ z.2)), hy, hz, add_zero]
    | smul r y hy ih =>
      show S.residueEval (X ((r : E) * (y : E))) = 0
      have hy0 : S.residueEval (y : E) = 0 := (mem_paramIdeal_iff hS y).1 hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        hS.residueEval_add _ (S.strictHenselization.mul_mem (hS.kummerNormalization_le r.2) (hS.kummerNormalization_le (hX.1 _ y.2)))
          _ (S.strictHenselization.mul_mem (hS.kummerNormalization_le y.2) (hS.kummerNormalization_le (hX.1 _ r.2))),
        hS.residueEval_mul _ (hS.kummerNormalization_le r.2) _ (hS.kummerNormalization_le (hX.1 _ y.2)),
        hS.residueEval_mul _ (hS.kummerNormalization_le y.2) _ (hS.kummerNormalization_le (hX.1 _ r.2)), ih, hy0]
      ring

theorem boundaryMonomial_mem_kernel_of_apply_n_eq_zero (X : Derivation k E E) (hXn : ∀ i, X (S.regularParams i) = 0) (b : Fin S.dim → ℤ) :
    boundaryMonomial S b ∈ CodimOne.CurvesInputs.derivationKernelField X := by
  unfold boundaryMonomial
  refine prod_mem fun i _ => ?_
  split_ifs
  · exact zpow_mem (show X (S.regularParams i) = 0 from hXn i) _
  · exact (CodimOne.CurvesInputs.derivationKernelField X).one_mem

theorem exists_homogeneous_isTangentDerivation_of_frameVector (hG : IsGradedStandard S) (v : S.CoordIndex → Ω) (hv : ∀ q, v q ∈ S.residueField) :
    ∃ X, IsLogDerivation S X ∧ IsHomogeneousDerivation S 0 X ∧ IsTangentDerivation S X ∧ ∀ q, frameVector S X (.inl q) = v q := by
  have hS := hG.toIsStandardRings
  choose c hcO hcv using fun q => hS.residueMap_surj (v q) (hv q)
  set X : Derivation k E E := ∑ q, c q • frameDerivation S q with hXdef
  have hXapp : ∀ a, X a = ∑ q, c q * frameDerivation S q a := by
    intro a
    rw [hXdef, derivation_finsetSum_apply]
    simp [Derivation.smul_apply, smul_eq_mul]
  have hcS : ∀ q, c q ∈ S.kummerNormalization := fun q => CodimOne.CurvesInputs.O_le_Osharp hS (hcO q)
  have hXn : ∀ i, X (S.regularParams i) = 0 := by
    intro i; rw [hXapp]; simp [frameDerivation_apply_n hS]
  have hXO : ∀ h ∈ S.kummerNormalization, X h ∈ S.kummerNormalization := by
    intro h hh
    rw [hXapp]
    exact sum_mem fun q _ => S.kummerNormalization.mul_mem (hcS q) (frameDerivation_mapsTo_Osharp hS q h hh)
  have hLam : IsLogDerivation S X := ⟨hXO, fun i _ => ⟨0, S.kummerNormalization.zero_mem, by rw [hXn i, mul_zero]⟩⟩
  refine ⟨X, hLam, ?_, ?_, ?_⟩
  · intro b h ⟨a, haK, hh⟩
    refine ⟨X a, ?_, ?_⟩
    · rw [hXapp]
      exact sum_mem fun q _ => S.functionField.mul_mem (CodimOne.CurvesInputs.O_subset_K hS (hcO q)) (frameDerivation_mapsTo_K hG q a haK)
    · rw [hh, Derivation.leibniz, smul_eq_mul, smul_eq_mul, zero_add,
        show X (boundaryMonomial S b) = 0 from boundaryMonomial_mem_kernel_of_apply_n_eq_zero X hXn b, mul_zero, zero_add, mul_comm]
  · rw [isTangentDerivation_iff_derivParamResidue_eq_zero hS X hLam]
    intro l _
    show S.residueEval (X (S.regularParams l)) = 0
    rw [hXn l, CodimOne.CurvesInputs.ev_zero hS]
  · intro q
    show S.residueEval (Statement.derivCoordCoeff S X q) = v q
    have hXc : X (S.residueCoordLift q) = c q * (if q.isLeft then S.residueCoordLift q else 1) := by
      rw [hXapp, Finset.sum_eq_single q]
      · rw [frameDerivation_apply_residueCoordLift hS q q, if_pos rfl]
      · intro q' _ hq'
        rw [frameDerivation_apply_residueCoordLift hS q' q, if_neg (Ne.symm hq'), mul_zero]
      · simp
    have hev : S.residueEval (c q) = v q := by rw [hS.residueEval_eq_residueMap _ (hcO q), hcv q]
    rcases q with i | j | p
    · have hne : S.residueCoordLift (.inl i) ≠ 0 := CodimOne.CurvesInputs.residueCoordLift_ne_zero hS _ ((isMonomialFrame_of_isStdRg' hS).valueCoord_ne_zero i)
      show S.residueEval (X (S.monomialCoordLift i) / S.monomialCoordLift i) = v (.inl i)
      have h1 : X (S.monomialCoordLift i) = c (.inl i) * S.monomialCoordLift i := hXc
      have hne' : S.monomialCoordLift i ≠ 0 := hne
      rw [h1, mul_div_assoc, div_self hne', mul_one, hev]
    · show S.residueEval (X (S.transcendentalCoordLift j)) = v (.inr (.inl j))
      have h1 : X (S.transcendentalCoordLift j) = c (.inr (.inl j)) * 1 := hXc
      rw [h1, mul_one, hev]
    · show S.residueEval (X (S.towerCoordLift p)) = v (.inr (.inr p))
      have h1 : X (S.towerCoordLift p) = c (.inr (.inr p)) * 1 := hXc
      rw [h1, mul_one, hev]

end Foliation.AllRanks.Local.RuleLists.FrameDerivation
