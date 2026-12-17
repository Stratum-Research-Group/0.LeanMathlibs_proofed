import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NoetherianLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MoveOfLevelMaps
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoefficientVectorSpans
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_le_isNoetherianRing_restrictSubalgebra {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (L₀ : FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R ∨ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart R) :
    ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ IsNoetherianRing (L.restrictSubalgebra R) := by
  rcases hR with ⟨A, hAc, p, hp, rfl⟩ | hRc
  · obtain ⟨L, hle, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hAc.1 0
    refine ⟨L, hle, ?_⟩
    rw [restrictSubalgebra_localizationAt_eq L hch hp]
    exact isNoetherianRing_localizationAt _ _ (L.isPrime_comap_restrictSubalgebraHom hp) (isNoetherianRing_restrictSubalgebra L A hAc.1 hch)
  · obtain ⟨L, hle, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ R hRc.1 0
    exact ⟨L, hle, isNoetherianRing_restrictSubalgebra L R hRc.1 hch⟩

theorem coeffVectorsFiniteSpanOfCommonLevel_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel g.vE := by
  intro K _ _ σ ι _ R P hR hlev hC
  classical
  obtain ⟨K₀, hK₀, hPK⟩ := hlev
  obtain ⟨L₀, hL₀⟩ := (fieldFormRange_iff_isLevel kk g K).2 K₀ hK₀
  obtain ⟨L, hle, hN⟩ := exists_le_isNoetherianRing_restrictSubalgebra g L₀ R hR
  have hex : ∀ (a : ι) (d : σ →₀ ℕ), ∃ y : L.restrictSubalgebra R, L.incl (y : L.FormField) = coeff d (P a) := by
    intro a d
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle.2 (hL₀ ▸ hPK a d))
    exact ⟨⟨y, show L.incl y ∈ R by rw [hy]; exact hC a d⟩, hy⟩
  choose y hy using hex
  let v : (σ →₀ ℕ) → (ι → L.restrictSubalgebra R) := fun d a => y a d
  haveI := hN
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨s', hs'sub, hs'eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := L.restrictSubalgebra R) (Set.range v)).mp
    (IsNoetherian.noetherian _)
  choose! idx hidx using fun m (hm : m ∈ s') => hs'sub (Finset.mem_coe.mpr hm)
  refine ⟨s'.image idx, fun d => ?_⟩
  have hd : v d ∈ Submodule.span (L.restrictSubalgebra R) (s' : Set (ι → L.restrictSubalgebra R)) :=
    hs'eq ▸ Submodule.subset_span ⟨d, rfl⟩
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hd
  refine ⟨fun e => L.incl (f (v e) : L.FormField), fun e => (f (v e)).2, fun a => ?_⟩
  have hinj : Set.InjOn idx (s' : Set (ι → L.restrictSubalgebra R)) := fun m hm m' hm' h => by
    rw [← hidx m hm, ← hidx m' hm', h]
  rw [Finset.sum_image hinj]
  have h1 : ((v d a : L.restrictSubalgebra R) : L.FormField) =
      ∑ m ∈ s', ((f m : L.restrictSubalgebra R) : L.FormField) * ((m a : L.restrictSubalgebra R) : L.FormField) := by
    have h2 := congrFun hf a
    rw [← h2, Finset.sum_apply]
    push_cast
    rfl
  rw [← hy a d]
  show L.incl ((v d a : L.restrictSubalgebra R) : L.FormField) = _
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  show L.incl (((f m : L.restrictSubalgebra R) : L.FormField) * ((m a : L.restrictSubalgebra R) : L.FormField)) =
    L.incl (f (v (idx m)) : L.FormField) * coeff (idx m) (P a)
  rw [map_mul, hidx m hm, ← hy a (idx m)]
  show _ = _ * L.incl ((v (idx m) a : L.restrictSubalgebra R) : L.FormField)
  rw [hidx m hm]

end Desingularization.SemistableReduction.LevelIdeals
