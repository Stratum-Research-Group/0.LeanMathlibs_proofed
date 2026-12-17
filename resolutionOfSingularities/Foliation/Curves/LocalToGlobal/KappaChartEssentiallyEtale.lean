import Foliation.Curves.LocalToGlobal.KappaChartRing
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.EssentiallyEtaleNormal

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Algebra
open scoped TensorProduct

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem mem_chartPolynomialLocalization_of_mem_tLiftField (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {a : E} (ha : a ∈ tLiftField S) : a ∈ S.chartPolynomialLocalization c M := by
  rw [chartPolynomialLocalization_eq_localizationAtPw hS h7 hc hM]; exact le_localizationAtPw hS _ (mem_chartVarsAevalRange_of_mem_tLiftField c M ha)

theorem chartVars_mem_chartPolynomialLocalization (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (v : ChartVarIndex S) : chartVars S c M v ∈ S.chartPolynomialLocalization c M := by
  rw [chartPolynomialLocalization_eq_localizationAtPw hS h7 hc hM]; exact le_localizationAtPw hS _ (chartVars_mem_chartVarsAevalRange c M v)

theorem isLocalInUnitBall_chartPolynomialLocalization (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsLocalInUnitBall S (S.chartPolynomialLocalization c M) := by
  rw [chartPolynomialLocalization_eq_localizationAtPw hS h7 hc hM]; exact isLocalInUnitBall_localizationAtPw hS _

theorem isLocalInUnitBall_kapChartLocalRing (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsLocalInUnitBall S (kapChartLocalRing hS h7 hc hM) := isLocalInUnitBall_localizationAtPw hS _

theorem mem_kapChartLocalRing_of_mem_kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {x : E} (hx : x ∈ kapLift hS h7 hc) : x ∈ kapChartLocalRing hS h7 hc hM :=
  le_localizationAtPw hS _ (Algebra.subset_adjoin (Or.inl hx))

theorem mem_adjoin_up_of_mem_kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E}
    (hx : x ∈ kapLift hS h7 hc) :
    x ∈ IntermediateField.adjoin (tLiftField S) (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω)) := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hk := hc.isBaseChart.residueField_fg.choose_spec
  have hKa : ∀ y ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord ∪ (hc.isBaseChart.residueField_fg.choose : Set Ω)),
      y ∈ algClosureInCompletion S.residueField := fun y hy => mem_Ka_of_mem_kap hS h7 hc (by rw [hk]; exact hy)
  have ha' : a ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord ∪ (hc.isBaseChart.residueField_fg.choose : Set Ω)) := by
    rw [← hk]; exact ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | hx
    · exact IntermediateField.algebraMap_mem _ (⟨tLift S j, tLift_mem_tLiftField j⟩ : tLiftField S)
    · exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap r =>
    rw [up_algebraMap_of_isStandard hS r]
    have := (IntermediateField.adjoin (tLiftField S) (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω))).algebraMap_mem
      (algebraMap k (tLiftField S) r)
    rwa [← IsScalarTower.algebraMap_apply] at this
  | add x y hx hy ihx ihy =>
    rw [up_add_of_isStandard hS (hKa x hx) (hKa y hy)]; exact add_mem ihx ihy
  | inv x hx ihx =>
    rw [up_inv_of_isStandard hS (hKa x hx)]; exact inv_mem ihx
  | mul x y hx hy ihx ihy =>
    rw [up_mul_of_isStandard hS (hKa x hx) (hKa y hy)]; exact mul_mem ihx ihy

theorem finiteDimensional_kapLift_over_tLiftField (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    FiniteDimensional (tLiftField S) (IntermediateField.extendScalars (tLiftField_le_kapLift hS h7 hc)) := by
  have hk := hc.isBaseChart.residueField_fg.choose_spec
  haveI hfin : Finite (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω)) :=
    ((Finset.finite_toSet _).image _).to_subtype
  have hint : ∀ x ∈ S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω), IsIntegral (tLiftField S) x := by
    rintro _ ⟨s, hs, rfl⟩
    refine isIntegral_of_mem_kapLift hS h7 hc ⟨s, ?_, rfl⟩
    rw [hk]; exact IntermediateField.subset_adjoin _ _ (Or.inr hs)
  haveI := IntermediateField.finiteDimensional_adjoin hint
  have hle : IntermediateField.extendScalars (tLiftField_le_kapLift hS h7 hc) ≤
      IntermediateField.adjoin (tLiftField S) (S.residueEvalInv '' (hc.isBaseChart.residueField_fg.choose : Set Ω)) := fun x hx =>
    mem_adjoin_up_of_mem_kapLift hS h7 hc ((IntermediateField.mem_extendScalars _).1 hx)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem isEssentiallyEtale_kapChartLocalRing (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    @EssentiallyEtale (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) _ _
      (Subalgebra.inclusion (chartPolynomialLocalization_le_kapChartLocalRing hS h7 hc hM)).toRingHom.toAlgebra := by
  classical
  haveI : CharZero k := hS.charZero
  obtain ⟨hdom, hic, hreg, -, -⟩ := isRegularLocalRing_chartPolynomialLocalization_and_ringKrullDim hS hL1 h7 hReg hc hM
  haveI := hdom; haveI := hic; haveI := hreg
  let KF := IntermediateField.extendScalars (tLiftField_le_kapLift hS h7 hc)
  let fP : tLiftField S →+* S.chartPolynomialLocalization c M :=
    { toFun := fun a => ⟨a, mem_chartPolynomialLocalization_of_mem_tLiftField hS h7 hc hM a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI iFP : Algebra (tLiftField S) (S.chartPolynomialLocalization c M) := fP.toAlgebra
  letI iPC : Algebra (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) :=
    (Subalgebra.inclusion (chartPolynomialLocalization_le_kapChartLocalRing hS h7 hc hM)).toRingHom.toAlgebra
  letI iFC : Algebra (tLiftField S) (kapChartLocalRing hS h7 hc hM) :=
    ((algebraMap (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM)).comp (algebraMap (tLiftField S) (S.chartPolynomialLocalization c M))).toAlgebra
  have tFPC : IsScalarTower (tLiftField S) (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero (tLiftField S) := charZero_of_injective_algebraMap (algebraMap k (tLiftField S)).injective
  haveI : FiniteDimensional (tLiftField S) KF := finiteDimensional_kapLift_over_tLiftField hS h7 hc
  haveI : Algebra.IsSeparable (tLiftField S) KF := Algebra.IsSeparable.of_integral _ _
  haveI : Algebra.FormallyUnramified (tLiftField S) KF := Algebra.FormallyUnramified.of_isSeparable _ _
  let g : KF →ₐ[tLiftField S] kapChartLocalRing hS h7 hc hM :=
    { toFun := fun x => ⟨x, mem_kapChartLocalRing_of_mem_kapLift hS h7 hc hM ((IntermediateField.mem_extendScalars _).1 x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let φ : S.chartPolynomialLocalization c M ⊗[tLiftField S] KF →ₐ[S.chartPolynomialLocalization c M] kapChartLocalRing hS h7 hc hM :=
    Algebra.TensorProduct.lift (Algebra.ofId (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM)) g (fun _ _ => Commute.all _ _)
  have hB0 := adjoin_le_Oc hS (kapChartGenerators_subset_Oc hS h7 hc hM)
  have hrange : ∀ (a : E) (ha : a ∈ Algebra.adjoin k (kapChartGenerators hS h7 hc M)),
      (⟨a, le_localizationAtPw hS hB0 ha⟩ : kapChartLocalRing hS h7 hc hM) ∈ φ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨v, rfl⟩
      · refine (AlgHom.mem_range φ).2 ⟨1 ⊗ₜ ⟨x, (IntermediateField.mem_extendScalars _).2 hx⟩, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul]
        rfl
      · refine (AlgHom.mem_range φ).2 ⟨⟨chartVars S c M v, chartVars_mem_chartPolynomialLocalization hS h7 hc hM v⟩ ⊗ₜ 1, ?_⟩
        rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]
        rfl
    | algebraMap r =>
      have := φ.range.algebraMap_mem (algebraMap k (S.chartPolynomialLocalization c M) r)
      exact this
    | add x y hx hy ihx ihy => exact φ.range.add_mem ihx ihy
    | mul x y hx hy ihx ihy => exact φ.range.mul_mem ihx ihy
  let B := φ.range
  have hCO : ∀ z : kapChartLocalRing hS h7 hc hM, (z : E) ∈ S.valuationRingPreimage := fun z => localizationAtPw_le_Oc hS hB0 z.2
  let Msub : Submonoid B :=
    { carrier := {b | ((b : kapChartLocalRing hS h7 hc hM) : E) ∉ S.positiveValuationSet}
      one_mem' := by
        show ((1 : E)) ∉ S.positiveValuationSet
        intro h
        have h' : ‖S.residueEval 1‖ < 1 := h
        rw [ev_map_one hS, norm_one] at h'
        exact lt_irrefl _ h'
      mul_mem' := fun {a b} ha hb => mul_not_mem_Pw hS (hCO a) (hCO b) ha hb }
  have hloc : IsLocalization Msub (kapChartLocalRing hS h7 hc hM) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · exact (isUnit_iff_norm_ev_eq_one hS (isLocalInUnitBall_kapChartLocalRing hS h7 hc hM) _).2 (norm_eq_one_of_not_Pw hS (hCO _) y.2)
    · obtain ⟨a, ha, s, hs, hsP, hz⟩ := z.2
      refine ⟨(⟨_, hrange a ha⟩, ⟨⟨_, hrange s hs⟩, hsP⟩), Subtype.ext ?_⟩
      show (z : E) * s = a
      rw [hz, div_mul_cancel₀ _ (ne_zero_of_not_Pw hS hsP)]
    · have : x = y := Subtype.ext hxy
      rw [this]
  haveI := hloc
  have : Algebra.FormallyUnramified B (kapChartLocalRing hS h7 hc hM) := Algebra.FormallyUnramified.of_isLocalization Msub
  have : Algebra.EssFiniteType B (kapChartLocalRing hS h7 hc hM) := Algebra.EssFiniteType.of_isLocalization _ Msub
  have : Algebra.FormallyUnramified (S.chartPolynomialLocalization c M) B :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have : Algebra.EssFiniteType (S.chartPolynomialLocalization c M) B :=
    Algebra.EssFiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hU : Algebra.FormallyUnramified (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) :=
    Algebra.FormallyUnramified.comp (S.chartPolynomialLocalization c M) B (kapChartLocalRing hS h7 hc hM)
  have hE : Algebra.EssFiniteType (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) :=
    Algebra.EssFiniteType.comp (S.chartPolynomialLocalization c M) B (kapChartLocalRing hS h7 hc hM)
  haveI : IsLocalRing (kapChartLocalRing hS h7 hc hM) := isLocalRing_of_isLocalInUnitBall hS (isLocalInUnitBall_kapChartLocalRing hS h7 hc hM)
  have hinj : Function.Injective (algebraMap (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM)) := Subalgebra.inclusion_injective _
  have hlh : IsLocalHom (algebraMap (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM)) :=
    ⟨fun p hp => (isUnit_iff_norm_ev_eq_one hS (isLocalInUnitBall_chartPolynomialLocalization hS h7 hc hM) p).2
      ((isUnit_iff_norm_ev_eq_one hS (isLocalInUnitBall_kapChartLocalRing hS h7 hc hM) _).1 hp)⟩
  exact unramifiedOverNormalIsEssentiallyEtale (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) hinj hlh hE hU

theorem isIntegrallyClosed_kapChartLocalRing (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsIntegrallyClosed (kapChartLocalRing hS h7 hc hM) := by
  obtain ⟨hdom, hic, hreg, -, -⟩ := isRegularLocalRing_chartPolynomialLocalization_and_ringKrullDim hS hL1 h7 hReg hc hM
  haveI := hdom; haveI := hic; haveI := hreg
  letI iPC : Algebra (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) :=
    (Subalgebra.inclusion (chartPolynomialLocalization_le_kapChartLocalRing hS h7 hc hM)).toRingHom.toAlgebra
  exact essentiallyEtaleOverNormalIsNormal (S.chartPolynomialLocalization c M) (kapChartLocalRing hS h7 hc hM) (isEssentiallyEtale_kapChartLocalRing hS hL1 h7 hReg hc hM)

end Foliation.Curves.LocalToGlobal
