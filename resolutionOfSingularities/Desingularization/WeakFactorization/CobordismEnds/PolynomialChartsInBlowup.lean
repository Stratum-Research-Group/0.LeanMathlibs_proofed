import Desingularization.WeakFactorization.CobordismEnds.GeneratorsAtInfinity
import Desingularization.WeakFactorization.Cobordism.DegreeCharts.PowerIdealsPrincipal
import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.CoordinateQuotientCharts
import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.NormalityAndProductWithLine
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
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

theorem map_normalize_le (i : K →ₐ[k] L) {X : Subalgebra k K} {X' : Subalgebra k L} (h : X.map i ≤ X') :
    (Desingularization.LogRegularModels.normalization X).map i ≤ Desingularization.LogRegularModels.normalization X' := by
  unfold Desingularization.LogRegularModels.normalization
  rw [AlgHom.map_adjoin]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  let φ : X →+* X' := RingHom.codRestrict ((i : K →+* L).comp (algebraMap X K)) X'
    (fun a => h ⟨a, a.2, rfl⟩)
  have hc : (algebraMap X' L).comp φ = (i : K →+* L).comp (algebraMap X K) := by
    ext a; rfl
  exact IsIntegral.map_of_comp_eq φ (i : K →+* L) hc hx

theorem liesOver_of_dominates (i : K →ₐ[k] L) {Z : Subalgebra k L} {Q RY : Subalgebra k K} (ho : LiesOver i Z Q)
    (hd : _root_.Desingularization.LogRegularModels.Dominates Q RY) : LiesOver i Z RY := by
  rw [Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.over_iff_dominates_comap] at ho ⊢
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans ho hd

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem mem_normalizedBlowup_of_polynomialChart [Desingularization.PerfectBaseField k] (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {S : Set K} (hSf : S.Finite)
    (hS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, I R = _root_.Desingularization.LogRegularModels.spanIn R S)
    {RY : Subalgebra k K} (hRY : RY ∈ _root_.Desingularization.LogRegularModels.spec V) {Q : Subalgebra k K} (hdQ : _root_.Desingularization.LogRegularModels.Dominates Q RY)
    {t : K} (htS : t ∈ S) (ht0 : t ≠ 0) (hQ : Q ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t))
    {Z : Subalgebra k L} (hZ : Z ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) (F.gradingElement / F.embedding t)))
    (hoZ : LiesOver F.embedding Z Q) :
    Z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
  have hB := _root_.Desingularization.WeakFactorization.CobordismEnds.subalgebraSpectrum_properties (k := k)
  have hYv := hH.is_variety
  have hRYY : RY ∈ Y := hVY hRY
  have hιt : F.embedding t ≠ 0 := (map_ne_zero _).2 ht0
  have htI : t ∈ I RY := by rw [hS RY hRY]; exact Submodule.subset_span htS
  have hSI : S ⊆ I RY := fun s hs => by rw [hS RY hRY]; exact Submodule.subset_span hs
  have hblQ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hQ
  have hIR : ∀ f ∈ I RY, f / t ∈ Q := by
    intro f hf
    rw [hS RY hRY] at hf
    refine Desingularization.WeakFactorization.Cobordism.DegreeCharts.div_mem_of_mem_spanIn hdQ.1 (fun s hs => hblQ ?_) hf
    exact Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))
  set w := F.gradingElement / F.embedding t with hw
  set A := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t with hA
  set C := Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding A w with hC
  have hAc : Desingularization.LogRegularModels.IsAffineChart A := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart hV hSf).1
  have htr : Transcendental F.embedding.fieldRange w := Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.transcendental_coordinate_div F ht0
  have htop : IntermediateField.adjoin k (Set.range F.embedding ∪ {w}) = ⊤ := by
    have := Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.adjoin_range_coordinate_div_eq_top F ht0
    rwa [Set.range_const] at this
  have hCc : Desingularization.LogRegularModels.IsAffineChart C := Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.isChart_adjoinParameter F.embedding hAc htr htop
  have hZl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Z := (hB.spec_iff.1 hZ).1
  have hCZ : C ≤ Z := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hZ
  have hZN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal Z := (hB.pt ⟨C, hCc, hZ⟩).2.1
  have hwZ : w ∈ Z := hCZ (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter F.embedding A w)
  have hQZ : ∀ q ∈ Q, F.embedding q ∈ Z := fun q hq => hoZ.1 ⟨q, hq, rfl⟩
  have hRYZ : ∀ r ∈ RY, F.embedding r ∈ Z := fun r hr => hQZ r (hdQ.1 hr)
  have hoZY : LiesOver F.embedding Z RY := liesOver_of_dominates F.embedding hoZ hdQ
  have htRY : t ∈ RY := Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.ideal_subset_of_isCoherentIdeal I hYv hH.is_ideal hRYY htI
  have hμZ : F.gradingElement ∈ Z := by
    have : F.gradingElement = w * F.embedding t := by rw [hw, div_mul_cancel₀ _ hιt]
    rw [this]; exact Z.mul_mem hwZ (hRYZ t htRY)
  have hC0Z : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding RY F.gradingElement ≤ Z := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨r, hr, rfl⟩ | hx)
    · exact hRYZ r hr
    · rw [Set.mem_singleton_iff.1 hx]; exact hμZ
  obtain ⟨R0, ⟨hR0, hdR0⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hZl hC0Z
  have hR0l : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0 := (hB.spec_iff.1 hR0).1
  have hC0R0 := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR0
  have hoR0 : LiesOver F.embedding R0 RY := by
    refine ⟨(Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_le_adjoinParameter F.embedding RY F.gradingElement).trans hC0R0, fun x hx => ⟨?_, fun hu => ?_⟩⟩
    · exact (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_le_adjoinParameter F.embedding RY F.gradingElement).trans hC0R0 hx.1
    · exact (hoZY.2 hx).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hdR0.1 hu)
  have hR0y : R0 ∈ productWithProjectiveLine F.embedding F.gradingElement Y := ⟨RY, hRYY, Or.inl hR0, hoR0⟩
  have hμR0 : F.gradingElement ∈ R0 := hC0R0 (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter F.embedding RY F.gradingElement)
  set SJ : Set L := {F.gradingElement} ∪ F.embedding '' I RY with hSJ
  have hJ : gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R0 = _root_.Desingularization.LogRegularModels.spanIn R0 SJ := by
    apply Set.Subset.antisymm (Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.gradedCenter_subset_spanIn F I hYv hR0l hRYY hoR0 hμR0)
    intro f hf
    refine Or.inl ⟨hμR0, ?_⟩
    refine Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.spanIn_subset_spanIn ?_ hf
    rintro x (hx | ⟨g, hg, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx]
      rcases Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.coordinate_mem_gradedCenter F I hRYY hoR0 hμR0 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hμR0 h
    · rcases Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.map_mem_gradedCenter F I hRYY hoR0 hμR0 hg with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hμR0 h
  have hSJZ : ∀ x ∈ SJ, x / F.embedding t ∈ Z := by
    rintro x (hx | ⟨g, hg, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx]; exact hwZ
    · rw [← map_div₀]; exact hQZ _ (hIR g hg)
  have hbl_le : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart R0 SJ (F.embedding t) ≤ Z := by
    refine Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.normalize_le_of_le_of_isNormal (Algebra.adjoin_le ?_) hZN
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hdR0.1 hx
    · exact hSJZ y hy
  have hC_le : C ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart R0 SJ (F.embedding t) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · refine map_normalize_le F.embedding ?_ hx
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨y, hy | ⟨s, hs, rfl⟩, rfl⟩
      · exact Or.inl (hoR0.1 ⟨y, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRY hy, rfl⟩)
      · refine Or.inr ⟨F.embedding s, Or.inr ⟨s, hSI hs, rfl⟩, ?_⟩
        simp only [map_div₀]
    · rw [Set.mem_singleton_iff.1 hx]
      exact Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨F.gradingElement, Or.inl rfl, rfl⟩))
  have hZbl : Z ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart R0 SJ (F.embedding t)) := hB.mid hZ hC_le hbl_le
  have hZBI : Z ∈ blowupOfProduct F.embedding F.gradingElement Y I :=
    (((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).at_pt (Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.isVariety_product F hYv) (Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.gradedIdeal_isIdeal F hYv hH.is_ideal) hR0y hJ).2
      ⟨F.embedding t, Or.inr ⟨t, htI, rfl⟩, hιt, hZbl⟩).1
  refine hH.preserves Z hZBI (Or.inr ⟨RY, hRYY, hoZY, t, htI, ht0, hwZ, fun f hf => ?_⟩)
  rw [← map_div₀]; exact hQZ _ (hIR f hf)
end

end Desingularization.WeakFactorization.CobordismEnds
