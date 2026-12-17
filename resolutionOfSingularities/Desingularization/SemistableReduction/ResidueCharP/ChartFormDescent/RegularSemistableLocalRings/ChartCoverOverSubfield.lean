import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.ChartRestrictionToForm
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.SemistableChartCover
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.ChartSpecDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NonunitsAndMaximalIdealImage

open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

private theorem chartSpecDescends_of_isEmpty {k K : Type u} [Field k] (vk : Valuation k ℝ≥0) [Field K] [Algebra k K] {r : ℕ} (m : ℕ) (hm : m = 0)
    (t : Fin m → Fin r → kˣ) (e : Fin r → Kˣ) :
    {f : K | ∃ q ∈ polytopeMonoid vk t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk t ∧ f = monomialTerm e q} = ∅ := by
  subst hm
  ext f
  simp [polytopeMonoid]

private theorem chartSpecDescends_of_radical {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (x : K) :
    radical R (span R {x}) = radical R {x} := by
  unfold radical span
  rw [Submodule.span_eq]

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts

private theorem chartSpecDescends_of_span (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) [CharZero g.Eb] (L : FunctionFieldForm g K) (A R : Subalgebra g.vE.integer K)
    (hlev : IsChartDefinedOverForm L A) (hR : R ∈ spec A) (hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R) [IsLocalRing R] [IsLocalRing (L.restrictSubalgebra R)]
    [IsNoetherianRing R] {c : ℕ} (y : Fin c → K) (hy : nonunitsIn R = span R (Set.range y)) :
    ∃ x : Fin c → L.FormField, nonunitsIn (L.restrictSubalgebra R) = span (L.restrictSubalgebra R) (Set.range x) := by
  have hlocS : IsLocalSubalgebra (L.restrictSubalgebra R) := isLocalSubalgebra_restrictSubalgebra L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR).1
  have hym : ∀ i, y i ∈ R := fun i => by
    have : y i ∈ nonunitsIn R := by rw [hy]; exact Submodule.subset_span ⟨i, rfl⟩
    exact this.1
  have hy' : Ideal.span (Set.range fun i => (⟨y i, hym i⟩ : R)) = maximalIdeal R := by
    apply SetLike.coe_injective
    apply Set.image_injective.2 (Subtype.val_injective (p := fun x => x ∈ R))
    rw [← span_image, ← nonunitsIn_eq_image_maximalIdeal, hy, ← Set.range_comp]
    rfl
  have hT : Ideal.span (L.restrictSubalgebraHom R '' (maximalIdeal (L.restrictSubalgebra R) : Set (L.restrictSubalgebra R))) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact (mem_nonunitsIn_iff_mem_maximalIdeal R _).1 ((mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).1 ((mem_nonunitsIn_iff_mem_maximalIdeal (L.restrictSubalgebra R) s).2 hs))
    · exact fun z hz => mem_span_image_maximalIdeal_restrictSubalgebra hS L A R hlev hR hk z hz
  obtain ⟨x₀, hx₀T, hx₀⟩ := exists_generators_mem_of_span_eq_maximalIdeal _ hy' (L.restrictSubalgebraHom R '' (maximalIdeal (L.restrictSubalgebra R) : Set (L.restrictSubalgebra R)))
    ⟨0, Ideal.zero_mem _, map_zero _⟩ hT
  choose x' hx'm hx' using hx₀T
  refine ⟨fun i => (x' i : L.FormField), ?_⟩
  ext f
  constructor
  · intro hf
    apply mem_span_restrictSubalgebra_of_inclusion_mem_span hS hD L A R hlev hR hk
    have h1 : L.incl f ∈ nonunitsIn R := (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).1 hf
    rw [nonunitsIn_eq_image_maximalIdeal R, ← hx₀, ← span_image, ← Set.range_comp] at h1
    have e : (Subtype.val ∘ x₀ : Fin c → K) = fun i => L.incl (x' i : L.FormField) := by
      funext i
      show (x₀ i : K) = _
      rw [← hx' i]; rfl
    rw [e] at h1
    exact h1
  · intro hf
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hlocS]
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨i, rfl⟩
    exact (mem_nonunitsIn_iff_mem_maximalIdeal (L.restrictSubalgebra R) _).2 (hx'm i)

end

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts in
theorem logChartNearGoodPoint_descends (hSd : ChartSpecDescends.{u}) (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) : HasGenericFiberLogCoordinatesOverForm.{u} := by
  intro kk _ g _ K _ _ L A R _ hch hlev hR hnv hgood
  obtain ⟨C₀⟩ := hgood
  obtain ⟨hloc, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  have : IsLocalRing R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hloc
  have : IsLocalRing (L.restrictSubalgebra R) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (isLocalSubalgebra_restrictSubalgebra L hloc)
  have hk : ∀ c : g.Eb, algebraMap g.Eb K c ∈ R := by
    by_contra hk
    exact hnv (algebraMap_mem_nonunitsIn_of_valuation_lt_one R hk g.π_lt)
  have hm := numVertices_eq_zero R C₀ hk
  have hr := (C₀.hor hm).1
  have : Algebra.EssFiniteType g.vE.integer R := essFiniteType_of_mem_spec hch.1 hR
  obtain ⟨hch', hsp⟩ := hSd kk g g.E₀ K L A hch hlev
  have hR' : L.restrictSubalgebra R ∈ spec (L.restrictSubalgebra A) := by rw [← hsp]; exact ⟨R, hR, rfl⟩
  have : Algebra.EssFiniteType L.valuation.integer (L.restrictSubalgebra R) := essFiniteType_of_mem_spec hch'.1 hR'
  have : IsNoetherianRing R := isNoetherianRing_of_forall_algebraMap_mem R hk
  have : CharZero L.E := charZero_discreteSubfield L.toDiscreteSubfieldOver
  obtain ⟨d', W', hW', hsep⟩ := exists_isResidueTranscendenceBasis_of_forall_algebraMap_mem (L.restrictSubalgebra R) (algebraMap_mem_restrictSubalgebra L hk)
  have hd : d' ≤ C₀.d := card_residueTranscendenceBasis_restrict_le L R hk C₀.W C₀.res W' hW'
  have hmax : nonunitsIn R = span R (Set.range C₀.y) := by
    have := C₀.maxl
    rwa [chartSpecDescends_of_isEmpty g.vE C₀.m hm, Set.empty_union] at this
  obtain ⟨x, hx⟩ := chartSpecDescends_of_span hS hD L A R hlev hR hk C₀.y hmax
  have hpi : L.subfieldUniformizer ≠ 0 := fun h0 => L.ne (congrArg Subtype.val h0)
  refine ⟨{ r := 0, c := C₀.c + (C₀.d - d'), d := d', m := 0, e := fun i => i.elim0, t := fun i => i.elim0
            y := fun i => if h : i.1 < C₀.c then x ⟨i.1, h⟩ else 0, W := W'
            hor := fun _ => ⟨rfl, algebraMap_mem_restrictSubalgebra L hk⟩, sharp := fun q _ _ _ => Subsingleton.elim _ _
            maxl := ?_, res := hW', sep := hsep, dim := ?_, bdry := ⟨L.subfieldUniformizer, hpi, L.lt, chartSpecDescends_of_radical _ _⟩ }, rfl⟩
  · rw [chartSpecDescends_of_isEmpty L.valuation 0 rfl, Set.empty_union, hx]
    unfold span
    congr 1
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩, dif_pos i.2⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i.1 < C₀.c
      · simp only [dif_pos h]
        exact Submodule.subset_span ⟨_, rfl⟩
      · simp only [dif_neg h]
        exact Submodule.zero_mem _
  · rw [trdeg_formField_eq_trdeg_valuedField L, C₀.dim]
    congr 1
    omega

theorem logChartNearGoodPoint_descends_overSubfield (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) : HasGenericFiberLogCoordinatesOverForm.{u} :=
  logChartNearGoodPoint_descends (chartSpecDescends_of_adjoin_of_localization h1 h4 h5) (fun kk _ g L n c hc => hS kk g g.E₀ L n c hc)
    (fun kk _ g K _ _ L m e y he h => hD kk g g.E₀ K L m e y he h)

end Desingularization.SemistableReduction.LevelIdeals
