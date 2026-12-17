import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.LogResolution.NormalizedBlowupResolution.IntegralClosurePowerPullback
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.SchemeModels.Normalization.StalksOfNormalizationModel
import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.AgreementWithBlowup
import Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.BaseFieldToSections
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModel
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealOfSections
import Desingularization.SemistableReduction.SchemeModels.OpennessOfRegularLocus
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.SingletonSpanDomination
import Desingularization.SemistableReduction.SchemeModels.Normalization.IsoOverNormalLocus

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

namespace IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem normalization_mono {A B : Subalgebra k K} (h : A ≤ B) : _root_.Desingularization.LogRegularModels.normalization A ≤ _root_.Desingularization.LogRegularModels.normalization B := fun _ hz =>
  Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 (SectionSubalgebras.isIntegral_of_le h (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hz))

section
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

theorem sectionsSubalgebra_fg {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) : (SectionSubalgebras.sectionsSubalgebra M₀ U hη).FG := by
  obtain ⟨A, hA, hfg⟩ := Normalization.exists_fg_range_sectionsToField M₀ hη hU
  have : SectionSubalgebras.sectionsSubalgebra M₀ U hη = A := by ext y; exact (hA y).symm
  rw [this]; exact hfg

theorem spansFractionField_sectionsSubalgebra {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) : SpansFractionField (SectionSubalgebras.sectionsSubalgebra M₀ U hη) := by
  intro z
  obtain ⟨w, rfl⟩ := M₀.bij.2 z
  obtain ⟨a, b, hb, e⟩ := SectionSubalgebras.exists_mul_sectionsToField_eq_of_mem_stalkSubalgebra M₀ hU hη (SectionSubalgebras.functionFieldMap_mem_stalkSubalgebra_genericPoint M₀ w)
  exact ⟨SectionSubalgebras.sectionsToField M₀ U hη a, ⟨a, rfl⟩, SectionSubalgebras.sectionsToField M₀ U hη b, ⟨b, rfl⟩, SectionSubalgebras.sectionsToField_ne_zero M₀ _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (SectionSubalgebras.sectionsToField_ne_zero M₀ _ hb)]⟩

theorem spec_normalization_subset_spaceOfStalks [QuasiSeparatedSpace X₀] (hNF : NormalizationFinite k) {U : X₀.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint X₀ ∈ U) : _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) ⊆ (Normalization.normalizationModel M₀ hNF).spaceOfStalks := by
  intro R hR
  have hch := (hNF (sectionsSubalgebra_fg M₀ hU hη) (spansFractionField_sectionsSubalgebra M₀ hU hη)).1
  obtain ⟨hRl, hRo⟩ := Localizations.mem_spec_iff.1 hR
  have hOR : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ R := (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _).trans hRo.1
  obtain ⟨R₀, ⟨hR₀, hd⟩, -⟩ := Localizations.existsUnique_mem_spec_dominates hRl hOR
  obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR₀
  have hRn : ∀ z : K, IsIntegral R z → z ∈ R := (Localizations.isLocal_isNormal_essFiniteType_of_isPoint ⟨_, hch, hR⟩).2.1
  obtain ⟨x', hx'⟩ := Normalization.exists_stalkSubalgebra_eq_of_mem_normalization M₀ hNF R ⟨M₀.stalkSubalgebra x, ⟨x, rfl⟩,
    Localizations.mem_spec_of_le_of_le hR (normalization_mono (Localizations.le_of_mem_spec hR₀)) (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le hd.1 hRn), hd⟩
  exact ⟨x', hx'⟩

theorem stalkSubalgebra_mem_spec_normalization [Desingularization.PerfectBaseField k] [QuasiSeparatedSpace X₀] (hNF : NormalizationFinite k)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks)
    {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U) (x' : Normalization.normalization X₀) (hx' : Normalization.fromNormalization X₀ x' ∈ U) :
    (Normalization.normalizationModel M₀ hNF).stalkSubalgebra x' ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) :=
  (ChartProperties.normalVarietyProperties k).chart_mem hV (spec_normalization_subset_spaceOfStalks M₀ hNF hU hη) ⟨x', rfl⟩
    ((normalization_mono (SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hx')).trans (Localizations.le_of_mem_spec (Normalization.stalkSubalgebra_normalizationModel_mem_spec M₀ hNF x')))

theorem pullback_idealOfIdealSheaf_eq_spanIn (I₀ : X₀.IdealSheafData) {U : X₀.Opens} (hU : IsAffineOpen U) (hη : genericPoint X₀ ∈ U)
    {c : Set K} (hc : ∀ x ∈ U, M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) c)
    {R : Subalgebra k K} (hRl : IsLocalSubalgebra R) (hOR : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ R) :
    _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R = _root_.Desingularization.LogRegularModels.spanIn R c := by
  obtain ⟨R₀, ⟨hR₀, hd⟩, -⟩ := Localizations.existsUnique_mem_spec_dominates hRl hOR
  obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR₀
  rw [Domination.pullback_eq_spanIn_of_dominates M₀ (dominationDeterminesPoint k) (Localizations.mem_spec_self hRl) hd, hc x hx, Domination.spanIn_spanIn hd.1]

theorem exists_finite_generators_sectionsSubalgebra [Desingularization.PerfectBaseField k] (hIA : IdealOfIdealSheafEqSpanSections k) (I₀ : X₀.IdealSheafData) (U : X₀.affineOpens)
    (hη : genericPoint X₀ ∈ (U : X₀.Opens)) :
    ∃ c : Set K, c.Finite ∧ c ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη ∧
      ∀ x ∈ (U : X₀.Opens), M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) c := by
  have : Algebra.FiniteType k (SectionSubalgebras.sectionsSubalgebra M₀ U hη) := (Subalgebra.fg_iff_finiteType _).1 (sectionsSubalgebra_fg M₀ U.2 hη)
  have := Algebra.FiniteType.isNoetherianRing k (SectionSubalgebras.sectionsSubalgebra M₀ U hη)
  have hS0 : SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I₀.ideal U : Set Γ(X₀, (U : X₀.Opens))) ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη := by
    rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  obtain ⟨T, hTS, hTf, hTe⟩ := (ChartProperties.subalgebraSpectrumProperties k).fin_span inferInstance hS0
  refine ⟨T, hTf, hTS.trans hS0, fun x hx => ?_⟩
  have hle : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ M₀.stalkSubalgebra x := SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hx
  rw [hIA X₀ M₀ I₀ U hη x hx, ← Domination.spanIn_spanIn hle, ← hTe, Domination.spanIn_spanIn hle]

theorem exists_ne_zero_mem_of_eq_spanIn (I₀ : X₀.IdealSheafData)
    (hI₀ : ∀ x, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X₀.presheaf.stalk x)) {U : X₀.Opens}
    (hη : genericPoint X₀ ∈ U) {c : Set K}
    (hc : ∀ x ∈ U, M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra x) c) : ∃ g ∈ c, g ≠ 0 := by
  by_contra hn
  have h : ∀ g ∈ c, g = 0 := fun g hg => by_contra fun hg0 => hn ⟨g, hg, hg0⟩
  have h1 : (1 : K) ∈ M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra (genericPoint X₀)) := Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M₀ (fun hs =>
    (hI₀ _).1 hs (by show IsRegularLocalRing X₀.functionField; infer_instance))
  rw [hc _ hη] at h1
  have h0 := (Submodule.span_eq_bot (R := M₀.stalkSubalgebra (genericPoint X₀)) (s := c)).2 h
  simp only [_root_.Desingularization.LogRegularModels.spanIn, h0, Submodule.bot_coe, Set.mem_singleton_iff, one_ne_zero] at h1

end
end IntegralClosureBlowup

namespace IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

theorem exists_generatorChart_mem [Desingularization.PerfectBaseField k] [QuasiSeparatedSpace X₀] (hNF : NormalizationFinite k) (hIA : IdealOfIdealSheafEqSpanSections k)
    (hCond : ConductorContainsPow k) (I₀ : X₀.IdealSheafData)
    (hI₀ : ∀ x, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X₀.presheaf.stalk x))
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J) (y : X₀) :
    ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) := by
  obtain ⟨U, hU, hy⟩ := SectionSubalgebras.exists_isAffineOpen_mem y
  have hη : genericPoint X₀ ∈ U := SectionSubalgebras.genericPoint_mem hy
  obtain ⟨c, hcf, hcs, hcg⟩ := exists_finite_generators_sectionsSubalgebra M₀ hIA I₀ ⟨U, hU⟩ hη
  have hch := (hNF (sectionsSubalgebra_fg M₀ hU hη) (spansFractionField_sectionsSubalgebra M₀ hU hη)).1
  obtain ⟨S, hSf, hSs, -, hSg⟩ := hJ _ hch (spec_normalization_subset_spaceOfStalks M₀ hNF hU hη)
  obtain ⟨s₀, hs₀⟩ := hCond (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c (sectionsSubalgebra_fg M₀ hU hη) (spansFractionField_sectionsSubalgebra M₀ hU hη) hcf hcs (by
    rintro R hR ⟨g, hg, hu⟩ z hz
    obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR
    have h1 : (1 : K) ∈ M₀.idealOfIdealSheaf I₀ (M₀.stalkSubalgebra x) := by
      rw [hcg x hx]
      have := Submodule.smul_mem (Submodule.span (M₀.stalkSubalgebra x) c) (⟨g⁻¹, hu.2.2⟩ : M₀.stalkSubalgebra x)
        (Submodule.subset_span hg)
      rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this
    have hreg : IsRegularLocalRing (X₀.presheaf.stalk x) := by
      by_contra hn; exact notMemSupportOfOneMemIdeal k K X₀ M₀ I₀ x h1 ((hI₀ x).2 hn)
    exact Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Normalization.spansFractionField_stalkSubalgebra M₀ x)
      (isIntegrallyClosed_of_isRegular k K X₀ M₀ x ((stalkRegularIntegrallyClosedIff k K X₀ M₀ x).1.mp hreg)) z hz)
  obtain ⟨d₀, hd₀⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.normalizedBlowupChartEqAdjoinPow (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.integralClosureAxioms k) hNF (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S hch hSf hSs
  exact ⟨⟨⟨U, hU⟩, hη, c, S, s₀, d₀, hcf, hcs, hcg, exists_ne_zero_mem_of_eq_spanIn M₀ I₀ hI₀ hη hcg, hSf, hSs, hSg, hs₀, hd₀⟩, hy⟩

theorem exists_uniform_exponents_generatorChart {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {I₀ : X₀.IdealSheafData} [CompactSpace X₀]
    (hch : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens)) :
    ∃ s d : ℕ, 0 < d ∧ ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) ∧ ch.s₀ ≤ s ∧ ch.d₀ ≤ d := by
  choose ch hy using hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X₀ => (((ch x).U : X₀.Opens) : Set X₀))
    (fun x => ((ch x).U : X₀.Opens).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩)
  refine ⟨t.sup fun x => (ch x).s₀, max 1 (t.sup fun x => (ch x).d₀),
    Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun y => ?_⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨ch i, hyi, Finset.le_sup (f := fun x => (ch x).s₀) hi,
    le_max_of_le_right (Finset.le_sup (f := fun x => (ch x).d₀) hi)⟩

variable {M₀} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {I₀ : X₀.IdealSheafData}

noncomputable def _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart.generatorProducts (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) (s d : ℕ) : Set K :=
  _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη) (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) ch.c ch.S s d

theorem integralClosurePowSpan_subset_normalization [Desingularization.PerfectBaseField k] (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) (d : ℕ) :
    _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) ch.S d ⊆ _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη) := by
  set A := _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)
  have hN : IsNormal A := fun z hz => Normalization.mem_normalize_of_isIntegral _ z hz
  have h1 : Submodule.span A ch.S ≤ 1 :=
    Submodule.span_le.2 fun z hz => Submodule.mem_one.2 ⟨⟨z, ch.Ssub hz⟩, rfl⟩
  have hle : ∀ n : ℕ, Submodule.span A ch.S ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])
  have hI : ((Submodule.span A ch.S ^ d : Submodule A K) : Set K) ⊆ A := by
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (hle d hz)
    exact y.2
  exact fun z hz => ((ChartProperties.integralClosureAxioms k).sub hN hI hz).1

theorem generatorProducts_subset_sectionsSubalgebra [Desingularization.PerfectBaseField k] (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) {s d : ℕ} (hs : ch.s₀ ≤ s) :
    ch.generatorProducts s d ⊆ SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη := by
  rintro f ⟨x, hx, h, hh, rfl⟩
  exact ch.cond s hs x hx h (integralClosurePowSpan_subset_normalization ch d hh)

theorem mul_mem_generatorProducts_of_mem_normalization [Desingularization.PerfectBaseField k] (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) (s d : ℕ) :
    ∀ h ∈ _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη), ∀ e ∈ ch.generatorProducts s d, h * e ∈ ch.generatorProducts s d := by
  rintro h hh _ ⟨x, hx, h', hh', rfl⟩
  refine ⟨x, hx, h * h', ?_, by ring⟩
  set A := _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)
  have h2 : h * h' ∈ _root_.Desingularization.LogRegularModels.spanIn A (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A ch.S d) := by
    have := Submodule.smul_mem (Submodule.span A (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A ch.S d)) (⟨h, hh⟩ : A) (Submodule.subset_span hh')
    rwa [Subalgebra.smul_def] at this
  unfold _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan at h2 ⊢
  rwa [(ChartProperties.integralClosureAxioms k).span.1] at h2

end IntegralClosureBlowup

namespace IntegralClosureBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] {M₀ : FunctionFieldModel X₀ k K} {hNF : NormalizationFinite k}
  {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {I₀ : X₀.IdealSheafData}

theorem isCoherentIdeal_pullback_idealOfIdealSheaf [Desingularization.PerfectBaseField k] (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks)
    (hch : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens)) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) := by
  refine (ChartProperties.idealSheafAxioms k).loc fun R hR => ?_
  obtain ⟨x', rfl⟩ := hR
  obtain ⟨ch, hy⟩ := hch (Normalization.fromNormalization X₀ x')
  have hR' := stalkSubalgebra_mem_spec_normalization M₀ hNF hV ch.U.2 ch.hη x' hy
  refine ⟨_, ch.c, (hNF (sectionsSubalgebra_fg M₀ ch.U.2 ch.hη) (spansFractionField_sectionsSubalgebra M₀ ch.U.2 ch.hη)).1, hR',
    ⟨ch.csub.trans (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _), fun R hR => ?_⟩, ch.cne⟩
  exact pullback_idealOfIdealSheaf_eq_spanIn M₀ I₀ ch.U.2 ch.hη ch.cgen (Localizations.mem_spec_iff.1 hR).1 ((_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _).trans (Localizations.le_of_mem_spec hR))

noncomputable def powMulIntegralClosurePowIdeal (M₀ : FunctionFieldModel X₀ k K) (I₀ : X₀.IdealSheafData) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (s d : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  mulIdeal (powIdeal (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) s) (integralClosureIdeal (powIdeal J d))

theorem isCoherentIdeal_powMulIntegralClosurePowIdeal [Desingularization.PerfectBaseField k] (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J)
    (hch : ∀ y : X₀, ∃ ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀, y ∈ (ch.U : X₀.Opens)) (s d : ℕ) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks (powMulIntegralClosurePowIdeal M₀ I₀ J s d) := by
  have hP := isCoherentIdeal_pullback_idealOfIdealSheaf hV hch
  have hPs := ((ChartProperties.idealSheafAxioms k).ops hP hP).2.2.1 s
  have hJd := ((ChartProperties.idealSheafAxioms k).ops hJ hJ).2.2.1 d
  exact ((ChartProperties.idealSheafAxioms k).ops hPs ((ChartProperties.integralClosureAxioms k).idl hJd)).1

theorem powMulIntegralClosurePowIdeal_stalk_eq_spanIn [Desingularization.PerfectBaseField k] (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks) (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀)
    (s d : ℕ) (x' : Normalization.normalization X₀) (hx' : Normalization.fromNormalization X₀ x' ∈ (ch.U : X₀.Opens)) :
    powMulIntegralClosurePowIdeal M₀ I₀ J s d ((Normalization.normalizationModel M₀ hNF).stalkSubalgebra x') = _root_.Desingularization.LogRegularModels.spanIn ((Normalization.normalizationModel M₀ hNF).stalkSubalgebra x') (ch.generatorProducts s d) := by
  have hR' := stalkSubalgebra_mem_spec_normalization M₀ hNF hV ch.U.2 ch.hη x' hx'
  exact hBg _ _ _ ch.c ch.S s d _ J (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _) hR' ch.csub ch.Ssub
    (pullback_idealOfIdealSheaf_eq_spanIn M₀ I₀ ch.U.2 ch.hη ch.cgen (Localizations.mem_spec_iff.1 hR').1 ((_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _).trans (Localizations.le_of_mem_spec hR')))
    (ch.Sgen _ hR')

theorem idealOfIdealSheaf_pushforward_eq_spanIn [Desingularization.PerfectBaseField k] (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : PushforwardIdealEqSpan k) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks) {s d : ℕ}
    (hJb : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks (powMulIntegralClosurePowIdeal M₀ I₀ J s d)) (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) (hs : ch.s₀ ≤ s)
    {y : X₀} (hy : y ∈ (ch.U : X₀.Opens)) :
    M₀.idealOfIdealSheaf ((SectionSubalgebras.idealSheafOfCoherentIdeal (Normalization.normalizationModel M₀ hNF) hV hJb).map (Normalization.fromNormalization X₀)) (M₀.stalkSubalgebra y) = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra y) (ch.generatorProducts s d) :=
  hMap X₀ M₀ hNF _ hV hJb _ ch.U.2 ch.hη _ (generatorProducts_subset_sectionsSubalgebra ch hs) (mul_mem_generatorProducts_of_mem_normalization ch s d) (fun x' hx' => powMulIntegralClosurePowIdeal_stalk_eq_spanIn hBg hV ch s d x' hx')
    y hy

theorem mem_normalizedBlowup_of_mem_spec_adjoin_div [Desingularization.PerfectBaseField k] (hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k) (hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks)
    (hPr : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R')
    (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) {s d : ℕ} (hs : ch.s₀ ≤ s) (hd : ch.d₀ ≤ d) (hd0 : 0 < d) {y : X₀}
    (hy : y ∈ (ch.U : X₀.Opens)) {L : Set K} (hL : L = _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra y) (ch.generatorProducts s d)) {j : K} {T : Subalgebra k K}
    (hj : j ∈ L) (hj0 : j ≠ 0)
    (hT : T ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((M₀.stalkSubalgebra y : Set K) ∪ (fun f => f / j) '' L))) :
    T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J := by
  subst hL
  obtain ⟨j', hj', hj'0, hT'⟩ := hRed (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη) (M₀.stalkSubalgebra y) T (ch.generatorProducts s d) j
    (SectionSubalgebras.stalkSubalgebra_mem_spec M₀ ch.U.2 hy) (generatorProducts_subset_sectionsSubalgebra ch hs) hj hj0 hT
  have hgen : IsGeneratedOn (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) J ch.S := ⟨ch.Ssub, ch.Sgen⟩
  have hsub := spec_normalization_subset_spaceOfStalks M₀ hNF ch.U.2 ch.hη
  have hpr : ∀ a ∈ ch.S, a ≠ 0 → ∀ T' ∈ _root_.Desingularization.LogRegularModels.spec (normalizedBlowupChart (_root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M₀ ch.U ch.hη)) ch.S a),
      ∃ g ∈ ch.c, g ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn T' ch.c = _root_.Desingularization.LogRegularModels.spanIn T' {g} := by
    intro a ha ha0 T' hT'
    obtain ⟨hT'n, hAT'⟩ := ((ChartProperties.normalizedBlowupChartDescription k).charts hV hsub hgen).2 ⟨a, ha, ha0, hT'⟩
    obtain ⟨g, hg⟩ := hPr T' hT'n
    have hloc : IsLocalSubalgebra T' := (Localizations.mem_spec_iff.1 hT').1
    rw [pullback_idealOfIdealSheaf_eq_spanIn M₀ I₀ ch.U.2 ch.hη ch.cgen hloc ((_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _).trans hAT')] at hg
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨g₀, hg₀, hg₀0⟩ := ch.cne
      have h0 : g₀ ∈ _root_.Desingularization.LogRegularModels.spanIn T' ({0} : Set K) := hg ▸ Submodule.subset_span hg₀
      simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_singleton_eq_bot.2 rfl, Submodule.bot_coe,
        Set.mem_singleton_iff] at h0
      exact hg₀0 h0
    exact (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hloc hg0 hg
  obtain ⟨a, ha, ha0, hTa⟩ := hCore _ _ T ch.S ch.c j' d s (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _) ch.Sfin ch.Ssub hd0 ch.csub
    (ch.npow d hd) (generatorProducts_subset_sectionsSubalgebra ch hs) hpr hj' hj'0 hT'
  exact (((ChartProperties.normalizedBlowupChartDescription k).charts hV hsub hgen).2 ⟨a, ha, ha0, hTa⟩).1

theorem one_mem_spanIn_generatorProducts_of_isRegularLocalRing [Desingularization.PerfectBaseField k] (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks)
    (hI₀ : ∀ x, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X₀.presheaf.stalk x))
    (hone : ∀ R ∈ (Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R)
    (ch : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.GeneratorChart M₀ J I₀) (s d : ℕ) {y : X₀} (hy : y ∈ (ch.U : X₀.Opens))
    (hreg : IsRegularLocalRing (X₀.presheaf.stalk y)) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (M₀.stalkSubalgebra y) (ch.generatorProducts s d) := by
  have hic : IsIntegrallyClosed (M₀.stalkSubalgebra y) := isIntegrallyClosed_of_isRegular k K X₀ M₀ y ((stalkRegularIntegrallyClosedIff k K X₀ M₀ y).1.mp hreg)
  have hnorm : _root_.Desingularization.LogRegularModels.normalization (M₀.stalkSubalgebra y) = M₀.stalkSubalgebra y :=
    le_antisymm (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le le_rfl (Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Normalization.spansFractionField_stalkSubalgebra M₀ y) hic)) (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _)
  have hloc := isLocalRing_stalkSubalgebra k K X₀ M₀ y
  obtain ⟨x', hx'⟩ := Normalization.exists_stalkSubalgebra_eq_of_mem_normalization M₀ hNF (M₀.stalkSubalgebra y) ⟨M₀.stalkSubalgebra y, ⟨y, rfl⟩, by rw [hnorm]; exact hloc, Domination.dominates_refl _⟩
  have hfx : Normalization.fromNormalization X₀ x' = y := by
    have h := Normalization.dominates_normalizationModel M₀ hNF x'
    rw [hx'] at h
    exact (dominationDeterminesPoint k K X₀ M₀ (M₀.stalkSubalgebra y) y _ hloc (Domination.dominates_refl _) h).symm
  have hdom : _root_.Desingularization.LogRegularModels.Dominates ((Normalization.normalizationModel M₀ hNF).stalkSubalgebra x') (M₀.stalkSubalgebra y) := by rw [← hfx]; exact Normalization.dominates_normalizationModel M₀ hNF x'
  have h1 := powMulIntegralClosurePowIdeal_stalk_eq_spanIn hBg hV ch s d x' (hfx ▸ hy)
  rw [hx'] at h1
  rw [← h1]
  have hP1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) (M₀.stalkSubalgebra y) := by
    rw [← hx']
    exact Domination.one_mem_pullback_of_one_mem M₀ (Normalization.normalizationModel M₀ hNF) (M₀.idealOfIdealSheaf I₀) hdom (Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M₀ (fun h => (hI₀ y).1 h hreg))
  have hJ1 : (1 : K) ∈ J (M₀.stalkSubalgebra y) := hone _ ⟨x', hx'⟩ hP1
  have hpow : ∀ (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ), (1 : K) ∈ I (M₀.stalkSubalgebra y) → (1 : K) ∈ powIdeal I n (M₀.stalkSubalgebra y) := by
    intro I n h
    have := Submodule.pow_mem_pow (Submodule.span (M₀.stalkSubalgebra y) (I (M₀.stalkSubalgebra y))) (Submodule.subset_span h) n
    rwa [one_pow] at this
  refine Submodule.subset_span ⟨1, hpow _ s hP1, 1, ?_, (one_mul 1).symm⟩
  exact (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span (hpow J d hJ1))

end IntegralClosureBlowup

open IntegralClosureBlowup in
theorem exists_regular_blowup_dominating_normalizedBlowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k) (hCond : ConductorContainsPow k) (hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k)
    (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : PushforwardIdealEqSpan k) (hIA : IdealOfIdealSheafEqSpanSections k) {K : Type u} [Field K] [Algebra k K] {X₀ : Scheme.{u}}
    [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k) (I₀ : X₀.IdealSheafData)
    (hI₀ : ∀ x, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X₀.presheaf.stalk x)) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (Normalization.normalizationModel M₀ hNF).spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Normalization.normalizationModel M₀ hNF).spaceOfStalks J)
    (hreg : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R')
    (hPr : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R')
    (hone : ∀ R ∈ (Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (π : W ⟶ X₀)
      (U : X₀.Opens), Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ (a.support : Set X₀) ⊆ _root_.Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X₀ ∧ IsCompatible M₀ M' π ∧
      (∀ w, M'.stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J) ∧ (∀ w, _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X₀).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X₀, x ∈ U ↔ IsRegularLocalRing (X₀.presheaf.stalk x) := by
  have hch := _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.exists_generatorChart_mem M₀ hNF hIA hCond I₀ hI₀ J hJ
  have := M₀.qc
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace M₀.s
  obtain ⟨s, d, hd0, hu⟩ := _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.exists_uniform_exponents_generatorChart M₀ hch
  have hJb := _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.isCoherentIdeal_powMulIntegralClosurePowIdeal hV hJ hch s d
  set a := (SectionSubalgebras.idealSheafOfCoherentIdeal (Normalization.normalizationModel M₀ hNF) hV hJb).map (Normalization.fromNormalization X₀) with ha_def
  have h1 : ∀ y, IsRegularLocalRing (X₀.presheaf.stalk y) → (1 : K) ∈ M₀.idealOfIdealSheaf a (M₀.stalkSubalgebra y) := by
    intro y hy
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [_root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch hs hyc]
    exact _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.one_mem_spanIn_generatorProducts_of_isRegularLocalRing hBg hV hI₀ hone ch s d hyc hy
  have hsupp : ∀ y ∈ a.support, ¬ IsRegularLocalRing (X₀.presheaf.stalk y) := fun y hy hr =>
    notMemSupportOfOneMemIdeal k K X₀ M₀ a y (h1 y hr) hy
  have := M₀.ft
  have hN : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian M₀.s
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  have hprop : IsProper (Desingularization.Blowup.blowup.proj a) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hgen : IsRegularLocalRing (X₀.presheaf.stalk (genericPoint X₀)) := by
    show IsRegularLocalRing X₀.functionField
    infer_instance
  have hsupp' : (a.support : Set X₀) ≠ Set.univ := fun h =>
    hsupp _ (by rw [← SetLike.mem_coe, h]; trivial) hgen
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₀ (Desingularization.Blowup.blowup a) (Desingularization.Blowup.blowup.proj a) a hf hsupp'
  have := hint
  have := hiso
  have hDU := dominationDeterminesPoint k
  have hPL := isLocalRing_stalkSubalgebra k
  have hnbl : ∀ w, (ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0).stalkSubalgebra w ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Normalization.normalizationModel M₀ hNF).spaceOfStalks J := by
    intro w
    obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ := ModelsOfBirational.space_modelOfBirational_subset_blowup M₀ _ U0 hU0 hDU hPL a hf ⟨w, rfl⟩
    obtain ⟨ch, hyc, hs, hd⟩ := hu y
    exact _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.mem_normalizedBlowup_of_mem_spec_adjoin_div hRed hCore hV hPr ch hs hd hd0 hyc (_root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.idealOfIdealSheaf_pushforward_eq_spanIn hBg hMap hV hJb ch hs hyc) hj hj0 hT
  let U : X₀.Opens := ⟨{x | IsRegularLocalRing (X₀.presheaf.stalk x)},
    regularLocusIsOpen k (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k) K X₀ M₀⟩
  refine ⟨a, Desingularization.Blowup.blowup a, hint, ModelsOfBirational.modelOfBirational M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a, U,
    hf, fun y hy => hsupp y hy, ModelsOfBirational.compat_modelOfBirational M₀ _ U0 hU0, hnbl, ModelsOfBirational.dominates_modelOfBirational M₀ _ U0 hU0, fun w => ?_, hprop,
    ⟨_, hgen⟩, ModelsOfBirational.isIso_restrict_of_one_mem M₀ _ hDU hPL a hf U (fun x hx => h1 x hx), fun x => Iff.rfl⟩
  exact (stalkRegularIntegrallyClosedIff k K _ _ w).1.mpr (hreg _ (hnbl w))

theorem existsRegularBlowupOfIntegral_of_existsNormalizationIdeal (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hG : ExistsNormalizationIdealRegularSnc k n) (hCore : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k)
    (hCond : ConductorContainsPow k) (hRed : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.BlowupChartLocalToGlobal k) (hBg : _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.PowMulIntegralClosurePowEqSpan k) (hMap : PushforwardIdealEqSpan k) (hIA : IdealOfIdealSheafEqSpanSections k) : ExistsRegularBlowupOfIntegral k n := by
  intro X f hI hsep hft hqc hdim
  let _ : Algebra k X.functionField := (DegreeZeroModels.baseFieldToFunctionField f).toAlgebra
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let M₀ := DegreeZeroModels.modelOfMorphismToSpec f
  let U : X.Opens := ⟨{x | IsRegularLocalRing (X.presheaf.stalk x)},
    regularLocusIsOpen k (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k) _ X M₀⟩
  let Z : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  let I₀ : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hI₀ : ∀ x, x ∈ I₀.support ↔ ¬ IsRegularLocalRing (X.presheaf.stalk x) := fun x => by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  obtain ⟨J, hV, hJ, hreg, -, hPr, hone⟩ :=
    hG X.functionField X M₀ (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) I₀ (DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le f n hdim) hI₀
  obtain ⟨a, W, hW, -, π, U', hbl, hsupp, -, -, -, hregW, hprop, hne, hiso, hU'⟩ :=
    exists_regular_blowup_dominating_normalizedBlowup k hCore hCond hRed hBg hMap hIA M₀ (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) I₀ hI₀ J hV hJ hreg hPr hone
  exact ⟨a, W, π, U', hbl, hsupp, hW, hregW, hprop, hne, hiso, hU'⟩

end Desingularization.SemistableReduction.RegularSncBlowups

