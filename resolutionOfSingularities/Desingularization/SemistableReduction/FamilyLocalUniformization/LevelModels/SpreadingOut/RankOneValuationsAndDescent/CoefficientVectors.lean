import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NoetherianLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MoveOfLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NoetherianSubfieldIntegers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoefficientVectorSpans
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_le_isNoetherianRing_comapSubalgebra {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R ∨ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart R) :
    ∃ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₀ ≤ L ∧ IsNoetherianRing (L.comapSubalgebra R) := by
  rcases hR with ⟨A, hAc, p, hp, rfl⟩ | hRc
  · obtain ⟨L, hle, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hAc.1 0
    refine ⟨L, hle, ?_⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp]
    exact Desingularization.SemistableReduction.LevelSubrings.isNoetherianRing_localizationAt _ _ (L.isPrime_comap_comapSubalgebraHom hp) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L A hAc.1 hch)
  · obtain ⟨L, hle, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ R hRc.1 0
    exact ⟨L, hle, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L R hRc.1 hch⟩

theorem coeffVectorsFiniteSpanOfCommonLevel_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel g.vE := by
  intro K _ _ σ ι _ R P hR hlev hC
  classical
  obtain ⟨K₀, hK₀, hPK⟩ := hlev
  obtain ⟨L₀, hL₀⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence kk g K).2 K₀ hK₀
  obtain ⟨L, hle, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_isNoetherianRing_comapSubalgebra g L₀ R hR
  have hex : ∀ (a : ι) (d : σ →₀ ℕ), ∃ y : L.comapSubalgebra R, L.incl (y : L.formField) = coeff d (P a) := by
    intro a d
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle.2 (hL₀ ▸ hPK a d))
    exact ⟨⟨y, show L.incl y ∈ R by rw [hy]; exact hC a d⟩, hy⟩
  choose y hy using hex
  let v : (σ →₀ ℕ) → (ι → L.comapSubalgebra R) := fun d a => y a d
  haveI := hN
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨s', hs'sub, hs'eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := L.comapSubalgebra R) (Set.range v)).mp
    (IsNoetherian.noetherian _)
  choose! idx hidx using fun m (hm : m ∈ s') => hs'sub (Finset.mem_coe.mpr hm)
  refine ⟨s'.image idx, fun d => ?_⟩
  have hd : v d ∈ Submodule.span (L.comapSubalgebra R) (s' : Set (ι → L.comapSubalgebra R)) :=
    hs'eq ▸ Submodule.subset_span ⟨d, rfl⟩
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hd
  refine ⟨fun e => L.incl (f (v e) : L.formField), fun e => (f (v e)).2, fun a => ?_⟩
  have hinj : Set.InjOn idx (s' : Set (ι → L.comapSubalgebra R)) := fun m hm m' hm' h => by
    rw [← hidx m hm, ← hidx m' hm', h]
  rw [Finset.sum_image hinj]
  have h1 : ((v d a : L.comapSubalgebra R) : L.formField) =
      ∑ m ∈ s', ((f m : L.comapSubalgebra R) : L.formField) * ((m a : L.comapSubalgebra R) : L.formField) := by
    have h2 := congrFun hf a
    rw [← h2, Finset.sum_apply]
    push_cast
    rfl
  rw [← hy a d]
  show L.incl ((v d a : L.comapSubalgebra R) : L.formField) = _
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  show L.incl (((f m : L.comapSubalgebra R) : L.formField) * ((m a : L.comapSubalgebra R) : L.formField)) =
    L.incl (f (v (idx m)) : L.formField) * coeff (idx m) (P a)
  rw [map_mul, hidx m hm, ← hy a (idx m)]
  show _ = _ * L.incl ((v (idx m) a : L.comapSubalgebra R) : L.formField)
  rw [hidx m hm]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
