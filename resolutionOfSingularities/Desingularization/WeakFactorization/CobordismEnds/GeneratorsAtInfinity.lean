import Desingularization.WeakFactorization.CobordismEnds.PolynomialCharts
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.IdealsAreInvariant
import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.CoordinateQuotientCharts
import Desingularization.WeakFactorization.Cobordism.DegreeCharts.UnitRatios
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.CoherenceOfWeightedPowers
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem idealSheaf_properties : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := by
  exact Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.ideal_axioms

theorem isLocal_of_mem_variety {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R : Subalgebra k K} (hR : R ∈ Y) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := (variety_properties (k := k)).1 hY hR
  exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec
    (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hRA

theorem exists_ne_zero_mem_ideal {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R : Subalgebra k K} (hR : R ∈ Y) :
    ∃ f ∈ I R, f ≠ 0 := by
  obtain ⟨A, hA, hRA, hAY⟩ := (variety_properties (k := k)).1 hY hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hIS⟩ := hI A hA hAY
  refine ⟨f, ?_, hf0⟩
  rw [hIS R hRA]
  exact Submodule.subset_span hfS

theorem zpow_neg_one_mul_natCast (x : L) (b : ℕ) : x ^ ((-1 : ℤ) * (b : ℤ)) = x⁻¹ ^ b := by
  rw [zpow_mul, zpow_neg_one, zpow_natCast]

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem exists_ne_zero_mem_idealsAtInfinity_zero (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k K} (hR : R ∈ Y) :
    ∃ f ∈ Jinf 0 R, f ≠ 0 := by
  exact exists_ne_zero_mem_ideal hH.is_variety (hH.ideal_at_infinity 0) hR

private theorem spanIn_subset_of_subset {E : Type u} [Field E] [Algebra k E] {S : Subalgebra k E} {T : Set E}
    (hT : T ⊆ S) : _root_.Desingularization.LogRegularModels.spanIn S T ⊆ S := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact S.zero_mem
  | add y w _ _ hy hw => exact S.add_mem hy hw
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact S.mul_mem r.2 hy

private theorem coherentIdeal_subset {W : _root_.Desingularization.LogRegularModels.Model k K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := (variety_properties (k := k)).1 hW hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  rw [hJS R hRA]
  exact spanIn_subset_of_subset fun x hx =>
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA (hSA hx)

theorem exists_generator_idealsAtInfinity [Desingularization.PerfectBaseField k] (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {RY : Subalgebra k K} (hRY : RY ∈ Y) :
    ∃ y ∈ Jinf 0 RY, y ≠ 0 ∧ ∀ b, ∀ x ∈ Jinf b RY, x / y ∈ RY := by
  classical
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  have ht : Transcendental F.embedding.fieldRange F.gradingElement⁻¹ :=
    CobordismExistence.ProductWithProjectiveLine.transcendental_inv F
  
  have hRYs : RY ∈ _root_.Desingularization.LogRegularModels.spec RY :=
    ((variety_properties (k := k)).3 hH.is_variety hRY).2 ⟨hRY, le_rfl⟩
  obtain ⟨Z, hZs, hZo, hwZ, hwu⟩ :=
    CobordismExistence.ParameterCharts.exists_point_over_of_mem_spec F.embedding ht hRYs (0 : RY)
  have hnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z F.gradingElement⁻¹ := by
    rw [hwu]
    rintro ⟨-, h, -⟩
    exact h rfl
  have hzZ : F.gradingElement ∉ Z := by
    intro h
    exact hnu ⟨hwZ, inv_ne_zero hz0, by simpa using h⟩
  have hZmap : Subalgebra.map F.embedding RY ≤ Z := by
    have h := hZo
    unfold LiesOver _root_.Desingularization.LogRegularModels.Dominates at h
    exact h.1
  have hpar : CobordismExistence.ParameterCharts.adjoinParameter F.embedding RY F.gradingElement⁻¹ =
      CobordismExistence.ProductWithProjectiveLine.adjoinElement F.embedding RY F.gradingElement⁻¹ := by
    unfold CobordismExistence.ParameterCharts.adjoinParameter
    rw [CobordismExistence.ProductWithProjectiveLine.adjoinElement_eq_adjoin]
  have hZP : Z ∈ productWithProjectiveLine F.embedding F.gradingElement Y :=
    (CobordismExistence.ProductWithProjectiveLine.mem_product_iff F.embedding F.gradingElement Y Z).2
      ⟨RY, hRY, Or.inr (hpar ▸ hZs), hZo⟩
  have hPv := CobordismExistence.ProductWithProjectiveLine.isVariety_product F hH.is_variety
  
  have hZB0 : Z ∈ blowupOfProduct F.embedding F.gradingElement Y I := by
    have hsub : gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) Z ⊆ Z := by
      intro f hf
      rcases CobordismExistence.ProductWithProjectiveLine.mem_gradedIdeal_iff.1 hf with ⟨h, -⟩ | ⟨-, hf⟩
      · exact absurd h hzZ
      · refine spanIn_subset_of_subset ?_ hf
        rintro g ⟨a, -, R, -, hRo, c, hc, rfl⟩
        have hRZ : Subalgebra.map F.embedding R ≤ Z := by
          unfold LiesOver _root_.Desingularization.LogRegularModels.Dominates at hRo
          exact hRo.1
        have hcR : c ∈ R := hc
        refine Z.mul_mem (hRZ ⟨c, hcR, rfl⟩) ?_
        rw [zpow_neg_one_mul_natCast]
        exact Z.pow_mem hwZ a
    have h1 : (1 : L) ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
        (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) Z := by
      refine CobordismExistence.ProductWithProjectiveLine.mem_gradedIdeal_iff.2 (Or.inr ⟨hzZ, ?_⟩)
      apply Submodule.subset_span
      unfold homogeneousGenerators
      exact ⟨0, Set.mem_univ _, RY, hRY, hZo, 1, RY.one_mem, by simp⟩
    have hadj : Algebra.adjoin k ((Z : Set L) ∪ (fun f => f / 1) '' gradedIdeal F.embedding F.gradingElement Y
        (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) Z) = Z := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro f (hf | ⟨g, hg, rfl⟩)
        · exact hf
        · simpa using hsub hg
      · intro f hf
        exact Algebra.subset_adjoin (Or.inl hf)
    have hnZ : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal Z :=
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.isNormal_of_mem_variety
        (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) variety_properties hPv hZP
    have hnorm : _root_.Desingularization.LogRegularModels.normalization Z = Z :=
      le_antisymm (CobordismExistence.CobordismBlowup.normalize_le_of_le_of_isNormal le_rfl hnZ)
        (Cobordism.DegreeCharts.le_normalize Z)
    unfold blowupOfProduct _root_.Desingularization.LogRegularModels.normalizedBlowup
    refine ⟨Z, hZP, 1, h1, one_ne_zero, _, rfl, ?_, ?_⟩
    · rw [hadj, hnorm]
      exact ((variety_properties (k := k)).3 hPv hZP).2 ⟨hZP, le_rfl⟩
    · unfold _root_.Desingularization.LogRegularModels.Dominates
      exact ⟨le_rfl, subset_rfl⟩
  have hZB := hH.preserves Z hZB0 (Or.inl hwZ)
  obtain ⟨hZloc, R₀, -, j, hj, hj0, hdiv, hdom⟩ := CobordismExistence.CobordismBlowup.mem_normalizedBlowup_spec hZB
  have hR₀Z : R₀ ≤ Z := by
    have h := hdom
    unfold _root_.Desingularization.LogRegularModels.Dominates at h
    exact h.1
  have hzR₀ : F.gradingElement ∉ R₀ := fun h => hzZ (hR₀Z h)
  have hjG : j ∈ _root_.Desingularization.LogRegularModels.spanIn R₀
      (homogeneousGenerators F.embedding F.gradingElement Y Jinf Set.univ (-1) R₀) := by
    rcases CobordismExistence.ProductWithProjectiveLine.mem_gradedIdeal_iff.1 hj with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hzR₀
    · exact h
  have hGdiv : ∀ x ∈ homogeneousGenerators F.embedding F.gradingElement Y Jinf Set.univ (-1) R₀, x / j ∈ Z :=
    fun x hx => hdiv x (CobordismExistence.ProductWithProjectiveLine.mem_gradedIdeal_iff.2
      (Or.inr ⟨hzR₀, Submodule.subset_span hx⟩))
  
  obtain ⟨x, hxG, hxu⟩ := Cobordism.DegreeCharts.exists_isUnitIn_ratio hZloc hj0
    (CobordismExistence.CobordismBlowup.spanIn_mono_ring hR₀Z hjG) hGdiv
  obtain ⟨a₁, -, R₁, hR₁, hR₁o, g₁, hg₁, rfl⟩ := hxG
  obtain rfl : R₁ = RY := Cobordism.DegreeCharts.base_unique hH.is_variety F.embedding hZloc hR₁ hRY
    (CobordismExistence.CobordismBlowup.liesOver_of_dominates F.embedding hdom hR₁o) hZo
  have memG : ∀ (b : ℕ) (g : K), g ∈ Jinf b R₁ → F.embedding g * F.gradingElement ^ ((-1 : ℤ) * (b : ℤ)) ∈
      homogeneousGenerators F.embedding F.gradingElement Y Jinf Set.univ (-1) R₀ := by
    intro b g hg
    unfold homogeneousGenerators
    exact ⟨b, Set.mem_univ _, R₁, hRY, hR₁o, g, hg, rfl⟩
  obtain ⟨-, hu0, huinv⟩ := hxu
  rw [zpow_neg_one_mul_natCast] at hu0 huinv
  have hx0 : F.embedding g₁ * F.gradingElement⁻¹ ^ a₁ ≠ 0 := by
    intro h
    apply hu0
    rw [h, zero_div]
  have hg₁0 : F.embedding g₁ ≠ 0 := left_ne_zero_of_mul hx0
  have hw0 : F.gradingElement⁻¹ ^ a₁ ≠ 0 := right_ne_zero_of_mul hx0
  have hdivx : ∀ (b : ℕ) (g : K), g ∈ Jinf b R₁ →
      F.embedding g * F.gradingElement⁻¹ ^ b / (F.embedding g₁ * F.gradingElement⁻¹ ^ a₁) ∈ Z := by
    intro b g hg
    have hq := Z.mul_mem (hGdiv _ (memG b g hg)) huinv
    rw [zpow_neg_one_mul_natCast] at hq
    convert hq using 1
    field_simp
  have hg₁R : F.embedding g₁ ∈ Z :=
    hZmap ⟨g₁, coherentIdeal_subset hH.is_variety (hH.ideal_at_infinity a₁) hRY hg₁, rfl⟩
  
  obtain ⟨g₀, hg₀, hg₀0⟩ := exists_ne_zero_mem_ideal hH.is_variety (hH.ideal_at_infinity 0) hRY
  have ha₁ : a₁ = 0 := by
    by_contra ha
    have hq := hdivx 0 g₀ hg₀
    apply hg₀0
    refine coeff_eq_zero_of_nonunit_parameter F.embedding ht hZs hZo hnu (m := a₁)
      (Nat.one_le_iff_ne_zero.2 ha) (Z.mul_mem hg₁R hq) ?_
    field_simp
  subst ha₁
  refine ⟨g₁, hg₁, ?_, ?_⟩
  · rintro rfl
    exact hg₁0 (map_zero _)
  · intro b x' hx'
    apply mem_of_map_mul_pow_mem F.embedding ht hZs hZo (m := b)
    convert hdivx b x' hx' using 1
    rw [map_div₀]
    field_simp

end

end Desingularization.WeakFactorization.CobordismEnds
