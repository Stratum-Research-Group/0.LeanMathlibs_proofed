import Desingularization.WeakFactorization.CobordismEnds.PolynomialChartsInBlowup
import Desingularization.WeakFactorization.CobordismEnds.PositiveWeights
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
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

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private lemma subset_of_isCoherentIdeal_aux {Y' : _root_.Desingularization.LogRegularModels.Model k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y') {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y' J) {R : Subalgebra k K} (hR : R ∈ Y') :
    J R ⊆ (R : Set K) := by
  obtain ⟨⟨s, -, -, hs, hYs⟩, -⟩ := hY
  have hR' := hR
  rw [hYs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hs A hA) (by rw [hYs]; exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA)
  intro f hf
  rw [hJS R hRA] at hf
  exact mem_of_mem_span_of_subset (fun x hx => BirationalCobordism.le_of_mem_spec hRA (hSA hx)) hf

private lemma transcendental_div_aux (F : GradedExtension k K L) {t : K} (ht0 : t ≠ 0) :
    Transcendental F.embedding.fieldRange (F.gradingElement / F.embedding t) := by
  intro halg
  apply F.3
  have hc : IsAlgebraic F.embedding.fieldRange (F.embedding t) :=
    isAlgebraic_algebraMap (⟨F.embedding t, t, rfl⟩ : F.embedding.fieldRange)
  have hne : F.embedding t ≠ 0 := (map_ne_zero_iff _ F.embedding.toRingHom.injective).mpr ht0
  have := halg.mul hc
  rwa [div_mul_cancel₀ _ hne] at this

theorem exists_weight_generators_of_two_points [Desingularization.PerfectBaseField k] (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D)
    (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D)
    {RY : Subalgebra k K} (hRY : RY ∈ Y) {Q : Subalgebra k K} {t : K} (htI : t ∈ I RY) (ht0 : t ≠ 0)
    (hIR : ∀ f ∈ I RY, f / t ∈ Q) {Z0 Z1 : Subalgebra k L}
    (hZ0B : Z0 ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
    (hZ0 : Z0 ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding Q (F.gradingElement / F.embedding t))) (ho0 : LiesOver F.embedding Z0 Q) (hoY0 : LiesOver F.embedding Z0 RY)
    (hw0 : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z0 (F.gradingElement / F.embedding t))
    (hZ1B : Z1 ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
    (hZ1 : Z1 ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding Q (F.gradingElement / F.embedding t))) (ho1 : LiesOver F.embedding Z1 Q) (hoY1 : LiesOver F.embedding Z1 RY)
    (hw1 : _root_.Desingularization.LogRegularModels.IsUnitIn Z1 (F.gradingElement / F.embedding t)) :
    ∃ g gb : K, ∃ b : ℕ, 1 ≤ b ∧ b ≤ a₀ + b₀ + 1 ∧ g ≠ 0 ∧ gb ≠ 0 ∧
      g ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) 0 RY ∧ gb ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) b RY ∧
      (∀ a ≤ a₀ + b₀ + 1, ∀ x ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) a RY, x * t ^ a / g ∈ Q) ∧
      g / (gb * t ^ b) ∈ Q := by
  classical
  have hY := hH.is_variety
  have htr := transcendental_div_aux F ht0
  have hit : F.embedding t ≠ 0 := (map_ne_zero_iff _ F.embedding.toRingHom.injective).mpr ht0
  have hZ0l := BirationalCobordism.isLocal_of_mem_spec hZ0
  have hZ1l := BirationalCobordism.isLocal_of_mem_spec hZ1
  have htRY : t ∈ RY := subset_of_isCoherentIdeal_aux hY hH.is_ideal hRY htI
  
  obtain ⟨a0, ha0⟩ := hE hH Z0 hZ0B
  obtain ⟨ha0n, R0, hR0, hoR0, g, hg, hg0, hgen0⟩ := ha0
  have hR0e : R0 = RY := BirationalCobordism.liesOver_unique F.embedding hY hR0 hRY hZ0l hoR0 hoY0
  rw [hR0e] at hg
  have hgRY : g ∈ RY := subset_of_isCoherentIdeal_aux hY (hH.ideal_at_zero a0) hRY hg.1
  have ha00 : a0 = 0 := by
    by_contra hne
    have hpos : 1 ≤ a0 := Nat.one_le_iff_ne_zero.mpr hne
    obtain ⟨N, hN⟩ := hH.cosupport
    have tpow : t ^ N ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I N RY := by
      show t ^ N ∈ ((Submodule.span RY (I RY) ^ N : Submodule RY K) : Set K)
      exact Submodule.pow_mem_pow _ (Submodule.subset_span htI) N
    have htN : t ^ N ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) 0 RY :=
      ⟨(hN RY hRY).1 tpow, idealsAtInfinity_le hH hRY (Nat.zero_le _) ((hN RY hRY).2 tpow)⟩
    have hmem := homogenizedGenerator_mem_homogenizedIdeal (n := a₀ + b₀ + 1) hRY hoY0 (Nat.zero_le _) htN
    rw [hgen0, mem_span_singleton_iff_exists] at hmem
    obtain ⟨r, hr, hrw⟩ := hmem
    have key : F.embedding (t ^ N) = (F.gradingElement / F.embedding t) ^ a0 * (r * F.embedding (g * t ^ a0)) := by
      rw [pow_zero, mul_one] at hrw
      rw [hrw, map_mul, map_pow, div_pow]
      field_simp
    have hin : r * F.embedding (g * t ^ a0) ∈ Z0 :=
      mul_mem hr (map_mem_of_liesOver F.embedding hoY0 (mul_mem hgRY (pow_mem htRY _)))
    have := coeff_eq_zero_of_nonunit_parameter F.embedding htr hZ0 ho0 hw0 hpos hin key
    exact pow_ne_zero N ht0 this
  subst ha00
  
  have hft : ∀ f ∈ I RY, F.embedding f / F.embedding t ∈ Z1 := fun f hf => by
    rw [← map_div₀]; exact map_mem_of_liesOver F.embedding ho1 (hIR f hf)
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) Z1, 1 ≤ b := by
    obtain ⟨a1, ha1⟩ := hE hH Z1 hZ1B
    rcases Nat.eq_zero_or_pos a1 with h | h
    · exact exists_positive_weight_of_zero_weight hH hE hD hZ1B (h ▸ ha1) hRY hoY1 hw1 hft
    · exact ⟨a1, ha1, h⟩
  obtain ⟨hbn, R1, hR1, hoR1, gb, hgb, hgb0, hgen1⟩ := hb
  have hR1e : R1 = RY := BirationalCobordism.liesOver_unique F.embedding hY hR1 hRY hZ1l hoR1 hoY1
  rw [hR1e] at hgb
  have hig : F.embedding g ≠ 0 := (map_ne_zero_iff _ F.embedding.toRingHom.injective).mpr hg0
  have higb : F.embedding gb ≠ 0 := (map_ne_zero_iff _ F.embedding.toRingHom.injective).mpr hgb0
  refine ⟨g, gb, b, hb1, hbn, hg0, hgb0, hg, hgb, ?_, ?_⟩
  · intro a ha x hx
    have hmem := homogenizedGenerator_mem_homogenizedIdeal (n := a₀ + b₀ + 1) hRY hoY0 ha hx
    rw [hgen0, mem_span_singleton_iff_exists] at hmem
    obtain ⟨r, hr, hrw⟩ := hmem
    apply mem_of_map_mul_pow_mem F.embedding htr hZ0 ho0 (m := a)
    have : F.embedding (x * t ^ a / g) * (F.gradingElement / F.embedding t) ^ a = r := by
      rw [pow_zero, mul_one] at hrw
      rw [map_div₀, map_mul, map_pow, div_pow]
      field_simp
      linear_combination hrw
    rw [this]; exact hr
  · have hmem := homogenizedGenerator_mem_homogenizedIdeal (n := a₀ + b₀ + 1) hRY hoY1 (Nat.zero_le _) hg
    rw [hgen1, mem_span_singleton_iff_exists] at hmem
    obtain ⟨r, hr, hrw⟩ := hmem
    have hν : F.gradingElement / F.embedding t ∈ Z1 :=
      BirationalCobordism.le_of_mem_spec hZ1 (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter F.embedding Q _)
    apply mem_of_map_mul_pow_mem F.embedding htr hZ1 ho1 (m := 0)
    have : F.embedding (g / (gb * t ^ b)) * (F.gradingElement / F.embedding t) ^ 0 = r * (F.gradingElement / F.embedding t) ^ b := by
      rw [pow_zero, mul_one] at hrw
      rw [pow_zero, mul_one, map_div₀, map_mul, map_pow, div_pow, hrw]
      field_simp
    rw [this]; exact mul_mem hr (pow_mem hν b)

end

end Desingularization.WeakFactorization.CobordismEnds
