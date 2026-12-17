import Foliation.Curves.LocalToGlobal.ChartLocalRingRegular
import Foliation.Curves.Local.Uniformization.ChartLocalizationNormOne

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem mem_chartRing_of_mem_kap {c : TowerChart S.frame S.extendedTower} {x : Ω} (hx : x ∈ c.residueField) : x ∈ c.stageRing S.extendedTower.numBlocks :=
  towerRing_mono c (Nat.zero_le _) (Local.Derivations.subset_henselizationIn' _ (Or.inl hx))

theorem mem_Ka_of_mem_kap (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : Ω}
    (hx : x ∈ c.residueField) : x ∈ algClosureInCompletion S.residueField :=
  mem_Ka_of_mem_towerRing_top hS h7 hc (mem_chartRing_of_mem_kap hx)

theorem up_zero_of_isStandard' (hS : S.IsStandard) : S.residueEvalInv 0 = 0 := by simpa using up_algebraMap_of_isStandard hS (0 : k)

theorem up_inv_of_isStandard (hS : S.IsStandard) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, up_zero_of_isStandard' hS, inv_zero]
  have hub : S.residueEval (S.residueEvalInv a) ≠ 0 := by rw [ev_up_of_mem_Ka hS ha]; exact h0
  refine up_eq_of_ev_eq hS ((algClosureInCompletion S.residueField).inv_mem ha) ((FTaField hS).inv_mem (up_mem_FTaField hS ha)) ?_
  rw [residueEval_inv_of_mem_strictHenselization hS (up_mem_FTaField hS ha).1 hub, ev_up_of_mem_Ka hS ha]

noncomputable def kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    IntermediateField k E where
  carrier := S.residueEvalInv '' (c.residueField : Set Ω)
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, c.residueField.mul_mem ha hb, up_mul_of_isStandard hS (mem_Ka_of_mem_kap hS h7 hc ha) (mem_Ka_of_mem_kap hS h7 hc hb)⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, c.residueField.add_mem ha hb, up_add_of_isStandard hS (mem_Ka_of_mem_kap hS h7 hc ha) (mem_Ka_of_mem_kap hS h7 hc hb)⟩
  algebraMap_mem' r := ⟨algebraMap k Ω r, c.residueField.algebraMap_mem r, up_algebraMap_of_isStandard hS r⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, c.residueField.inv_mem ha, up_inv_of_isStandard hS (mem_Ka_of_mem_kap hS h7 hc ha)⟩

theorem mem_kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E} :
    x ∈ kapLift hS h7 hc ↔ ∃ a ∈ c.residueField, S.residueEvalInv a = x := Iff.rfl

theorem tLiftField_le_kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) :
    tLiftField S ≤ kapLift hS h7 hc :=
  IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩
    exact ⟨S.frame.residueCoord j, Local.Uniformization.paramField_le_kap hc (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩), rfl⟩)

theorem paramField_le_Ka (hS : S.IsStandard) : Local.Uniformization.paramField S.frame ≤ algClosureInCompletion S.residueField :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact t_mem_Ka hS j)

noncomputable def upOnF0 (hS : S.IsStandard) : Local.Uniformization.paramField S.frame →+* tLiftField S where
  toFun z := ⟨S.residueEvalInv z, up_mem_tLiftField hS z.2⟩
  map_one' := Subtype.ext (by show S.residueEvalInv 1 = 1; simpa using up_algebraMap_of_isStandard hS (1 : k))
  map_mul' a b := Subtype.ext (up_mul_of_isStandard hS (paramField_le_Ka hS a.2) (paramField_le_Ka hS b.2))
  map_zero' := Subtype.ext (up_zero_of_isStandard' hS)
  map_add' a b := Subtype.ext (up_add_of_isStandard hS (paramField_le_Ka hS a.2) (paramField_le_Ka hS b.2))

theorem isIntegral_up_of_isIntegral (hS : S.IsStandard) {x : Ω} (hxK : x ∈ algClosureInCompletion S.residueField) (hx : IsIntegral (Local.Uniformization.paramField S.frame) x) :
    IsIntegral (tLiftField S) (S.residueEvalInv x) := by
  letI : Algebra (Local.Uniformization.paramField S.frame) (algClosureInCompletion S.residueField) := (IntermediateField.inclusion (paramField_le_Ka hS)).toRingHom.toAlgebra
  haveI : IsScalarTower (Local.Uniformization.paramField S.frame) (algClosureInCompletion S.residueField) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : IsIntegral (Local.Uniformization.paramField S.frame) (⟨x, hxK⟩ : algClosureInCompletion S.residueField) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Local.Uniformization.paramField S.frame) (algClosureInCompletion S.residueField) Ω)
      (algebraMap (algClosureInCompletion S.residueField) Ω).injective).1 hx
  let ψ : algClosureInCompletion S.residueField →+* E := ((FTaField hS).val.toRingHom).comp (upAlgHom hS).toRingHom
  have h2 := IsIntegral.map_of_comp_eq (upOnF0 hS) ψ (RingHom.ext fun z => rfl) h1
  exact h2

theorem isIntegral_of_mem_kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E}
    (hx : x ∈ kapLift hS h7 hc) : IsIntegral (tLiftField S) x := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact isIntegral_up_of_isIntegral hS (mem_Ka_of_mem_kap hS h7 hc ha) (Local.Uniformization.isIntegral_paramField_of_mem_kap hc ha)

noncomputable def kapChartGenerators (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) : Set E :=
  (kapLift hS h7 hc : Set E) ∪ Set.range (chartVars S c M)

theorem mem_Oc_of_mem_kapLift (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {x : E}
    (hx : x ∈ kapLift hS h7 hc) : x ∈ S.valuationRingPreimage := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hK := mem_Ka_of_mem_kap hS h7 hc ha
  refine (mem_Oc hS).2 ⟨(up_mem_FTaField hS hK).1, ?_⟩
  rw [ev_up_of_mem_Ka hS hK]
  exact ((towerRing_top_valuationSubring_henselian_normal hS h7 c hc).1 (mem_chartRing_of_mem_kap ha)).2

theorem kapChartGenerators_subset_Oc (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : kapChartGenerators hS h7 hc M ⊆ S.valuationRingPreimage := by
  rintro x (hx | ⟨v, rfl⟩)
  · exact mem_Oc_of_mem_kapLift hS h7 hc hx
  · exact (mem_Oc hS).2 ⟨(chartVars_mem_Osh_and_norm_ev_lt_one hS h7 hc hM v).1, (chartVars_mem_Osh_and_norm_ev_lt_one hS h7 hc hM v).2.le⟩

noncomputable def kapChartLocalRing (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : Subalgebra k E :=
  localizationAtPw hS (Algebra.adjoin k (kapChartGenerators hS h7 hc M)) (adjoin_le_Oc hS (kapChartGenerators_subset_Oc hS h7 hc hM))

theorem chartVarsAevalRange_le_adjoin_kapChartGenerators (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) : chartVarsAevalRange S c M ≤ Algebra.adjoin k (kapChartGenerators hS h7 hc M) := by
  rintro x ⟨p, rfl⟩
  change chartVarsAeval S c M p ∈ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : chartVarsAeval S c M (MvPolynomial.C a) = (a : E) := by simp [chartVarsAeval]
    rw [this]
    exact Algebra.subset_adjoin (Or.inl (tLiftField_le_kapLift hS h7 hc a.2))
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rw [chartVarsAeval, MvPolynomial.aeval_X]
    exact Algebra.subset_adjoin (Or.inr ⟨v, rfl⟩)

theorem chartPolynomialLocalization_le_kapChartLocalRing (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : S.chartPolynomialLocalization c M ≤ kapChartLocalRing hS h7 hc hM := by
  rw [chartPolynomialLocalization_eq_localizationAtPw hS h7 hc hM]
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  exact ⟨a, chartVarsAevalRange_le_adjoin_kapChartGenerators hS h7 hc M ha, b, chartVarsAevalRange_le_adjoin_kapChartGenerators hS h7 hc M hb, hbP, rfl⟩

end Foliation.Curves.LocalToGlobal
