import Desingularization.LogResolution.RegularSystemMonomials.RegularSystemsOfTransverseCuts
import Desingularization.LogResolution.RegularSystemMonomials.PreimagesUnderIsomorphicRestrictions
import Desingularization.LogResolution.RegularSystemMonomials.GenericPointStalks.GenericPointStalks
import Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients.TransverseCutOfRegularQuotient
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.BlowupChartLocalToGlobal
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.SpecBlowupChart
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.RegularSncBlowups.IdealOfAffineSections
import Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdeals
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials.ModelsOverVarieties
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma isUnitIn_iff_isUnit_aux (ξ : Subalgebra k K) (a : ξ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn ξ (a : K) ↔ IsUnit a := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (by
      change (a : K) * (a : K)⁻¹ = 1
      exact mul_inv_cancel₀ h0)⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : ξ) : K) * ((u⁻¹ : ξˣ) : ξ) = 1 := by
      rw [← Subalgebra.coe_mul, u.mul_inv]; rfl
    refine ⟨(u : ξ).2, ?_, ?_⟩
    · intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
    · rw [inv_eq_of_mul_eq_one_right h1]; exact SetLike.coe_mem _

private lemma mem_nonUnits_iff_aux (ξ : Subalgebra k K) [IsLocalRing ξ] (x : K) :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ ↔
      ∃ a ∈ IsLocalRing.maximalIdeal ξ, (a : K) = x := by
  constructor
  · rintro ⟨hx, hnu⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; exact hnu ((isUnitIn_iff_isUnit_aux ξ ⟨x, hx⟩).2 hu)
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.2, fun h => ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    exact ha ((isUnitIn_iff_isUnit_aux ξ a).1 h)

theorem minimalGenerators_of_forall_le (ξ : Subalgebra k K) [IsLocalRing ξ] {c : ℕ} (y : Fin c → K)
    (hy : _root_.Desingularization.LogRegularModels.nonUnits ξ = _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range y))
    (hmin : ∀ (c' : ℕ) (y' : Fin c' → K), _root_.Desingularization.LogRegularModels.nonUnits ξ = _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range y') → c ≤ c') : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem ξ y := by
  classical
  refine ⟨hy, ?_⟩
  intro g hg hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨l0, hl0⟩ := hcon
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos l0).ne'
  set N : Submodule ξ K := Submodule.span ξ (Set.range y) with hN
  set N' : Submodule ξ K := Submodule.span ξ (Set.range (y ∘ l0.succAbove)) with hN'
  have hNset : (N : Set K) = _root_.Desingularization.LogRegularModels.nonUnits ξ := by
    rw [hy]; rfl
  have hspan : Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ) = N := by
    rw [← hNset, Submodule.span_eq]
  rw [hspan] at hsum
  have hgl0 : _root_.Desingularization.LogRegularModels.IsUnitIn ξ (g l0) := by
    by_contra h; exact hl0 ⟨hg l0, h⟩
  obtain ⟨-, hne, hinv⟩ := hgl0
  have hmN : N * N ≤ (IsLocalRing.maximalIdeal ξ) • N := by
    rw [Submodule.mul_le]
    intro a ha b hb
    have ha' : a ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
      rw [← hNset]; exact ha
    obtain ⟨a', ha'm, rfl⟩ := (mem_nonUnits_iff_aux ξ a).1 ha'
    have : (a' : K) * b = a' • b := by rw [Subalgebra.smul_def, smul_eq_mul]
    rw [this]
    exact Submodule.smul_mem_smul ha'm hb
  have hy0 : y l0 ∈ N' ⊔ N * N := by
    have hs := Fin.sum_univ_succAbove (fun l => g l * y l) l0
    have ht : (∑ i, g (l0.succAbove i) * y (l0.succAbove i)) ∈ N' := by
      refine Submodule.sum_mem _ (fun i _ => ?_)
      have : g (l0.succAbove i) * y (l0.succAbove i) =
          (⟨g (l0.succAbove i), hg _⟩ : ξ) • y (l0.succAbove i) := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have heq : y l0 = (⟨(g l0)⁻¹, hinv⟩ : ξ) •
        ((∑ l, g l * y l) - ∑ i, g (l0.succAbove i) * y (l0.succAbove i)) := by
      rw [Subalgebra.smul_def, smul_eq_mul, hs, add_sub_cancel_right]
      change y l0 = (g l0)⁻¹ * (g l0 * y l0)
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.mem_sup_right hsum) (Submodule.mem_sup_left ht))
  have hle : N ≤ N' ⊔ (IsLocalRing.maximalIdeal ξ) • N := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = l0
    · subst hl
      exact (sup_le_sup_left hmN N') hy0
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have hFG : N.FG := Submodule.fg_span (Set.finite_range y)
  have hNN' : N ≤ N' :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hFG (IsLocalRing.maximalIdeal_le_jacobson _) hle
  have hN'N : N' ≤ N := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have key := hmin n (y ∘ l0.succAbove) (by
    rw [← hNset]
    change (N : Set K) = (N' : Set K)
    rw [le_antisymm hNN' hN'N])
  omega

theorem exists_minimalGenerators (ξ : Subalgebra k K) [IsLocalRing ξ] [IsNoetherianRing ξ] :
    ∃ (c : ℕ) (y : Fin c → K), Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem ξ y := by
  classical
  have hex : ∃ c, ∃ y : Fin c → K, _root_.Desingularization.LogRegularModels.nonUnits ξ =
      _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range y) := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (IsLocalRing.maximalIdeal ξ) :
      (IsLocalRing.maximalIdeal ξ).FG)
    refine ⟨s.card, fun i => ((s.equivFin.symm i : ξ) : K), ?_⟩
    have hr : Set.range (fun i => ((s.equivFin.symm i : ξ) : K)) =
        (Algebra.linearMap ξ K) '' (s : Set ξ) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (s.equivFin.symm i).2, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩
    ext x
    rw [mem_nonUnits_iff_aux]
    change _ ↔ x ∈ Submodule.span ξ _
    rw [hr, ← Submodule.map_span, hs, Submodule.mem_map]
    rfl
  obtain ⟨y, hy⟩ := Nat.find_spec hex
  exact ⟨_, y, minimalGenerators_of_forall_le ξ y hy (fun c' y' h => Nat.find_min' hex ⟨y', h⟩)⟩

theorem card_minimalGenerators_pos_of_ne_genericPoint [Desingularization.PerfectBaseField k] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (x : S)
    (hx : x ≠ genericPoint S) {c : ℕ} (y : Fin c → K) (hy : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (M.stalkSubalgebra x) y) : 0 < c := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exfalso
    have hnu := hy.1
    have hzero : ∀ z ∈ _root_.Desingularization.LogRegularModels.nonUnits (M.stalkSubalgebra x), z = 0 := by
      intro z hz
      rw [hnu] at hz
      have hr : Set.range y = ∅ := Set.range_eq_empty y
      change z ∈ Submodule.span _ _ at hz
      rw [hr, Submodule.span_empty, Submodule.mem_bot] at hz
      exact hz
    obtain ⟨s, hsm, hs0⟩ : ∃ s ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x), s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hbot : IsLocalRing.maximalIdeal (S.presheaf.stalk x) = ⊥ := (Submodule.eq_bot_iff _).2 hcon
      obtain ⟨p, hp⟩ : genericPoint S ∈ Set.range (S.fromSpecStalk x) := by
        rw [Scheme.range_fromSpecStalk]
        exact (genericPoint_spec S).specializes (Set.mem_univ x)
      have hpc : p = IsLocalRing.closedPoint _ := by
        apply PrimeSpectrum.ext
        change p.asIdeal = IsLocalRing.maximalIdeal _
        rw [hbot]
        exact le_bot_iff.1 (hbot ▸ IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
      apply hx
      rw [← hp, hpc, Scheme.fromSpecStalk_closedPoint]
    have hmem : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M x s ∈
        _root_.Desingularization.LogRegularModels.nonUnits (M.stalkSubalgebra x) := by
      refine ⟨Algebra.subset_adjoin ⟨s, rfl⟩, ?_⟩
      rw [Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.isUnitIn_stalkToField_iff]
      exact (IsLocalRing.mem_maximalIdeal _).1 hsm
    exact hs0 (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField_injective M x
      (by rw [hzero _ hmem, map_zero]))
  · exact hc

end

section

theorem exists_blowup_of_embeddedResolutionOfModel (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hG : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel k n) (Y : Scheme.{u})
    (f : Y ⟶ Spec (CommRingCat.of k)) [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hn : topologicalKrullDim Y ≤ n) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (ISg : Y.IdealSheafData) (hgen : genericPoint Y ∉ ISg.support)
    {h : ℕ} (η : Fin h → Y) (T : Set Y) (hT : ∀ y, y ∈ T ↔ ∃ i, η i ⤳ y) (hηinj : ∀ i j, η i ⤳ η j → i = j)
    (hηS : ∀ i, η i ∉ ISg.support) (hηgen : ∀ i, η i ≠ genericPoint Y)
    (htwo : ∀ y i j, i ≠ j → η i ⤳ y → η j ⤳ y → y ∈ ISg.support)
    (hq : ∀ i y (hy : η i ⤳ y), y ∉ ISg.support →
      IsRegularLocalRing (Y.presheaf.stalk y ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (η i))).comap (Y.presheaf.stalkSpecializes hy).hom)) :
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Y),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set Y) ⊆ ISg.support ∧ IsIntegral W ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ IsIso (π ∣_ Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg) ∧
      ∀ w : W, ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S S' : Finset (Fin m)),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
        Disjoint S S' ∧
        (∀ (w' : W) (h : w' ⤳ w), w' ∈ π ⁻¹ᵁ Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg ↔
          IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))) ∧
        (w ∈ closure (π.base ⁻¹' (T ∩ (Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg : Set Y))) →
          ∀ (w' : W) (h : w' ⤳ w), w' ∈ closure (π.base ⁻¹' (T ∩ (Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg : Set Y))) ↔
            ∀ i ∈ S', W.presheaf.stalkSpecializes h (z i) ∈ IsLocalRing.maximalIdeal _) := by
  classical
  let _ : Algebra k Y.functionField :=
    (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToFunctionField f).toAlgebra
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨M₀⟩ : Nonempty (Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k Y.functionField) :=
    ⟨Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.modelOfMorphismToSpec f⟩
  have hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k
  have hPL := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  have hDU := Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k
  have hgens : ∀ i, ∃ (c : ℕ) (y : Fin c → Y.functionField),
      Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem
        (M₀.stalkSubalgebra (η i)) y := by
    intro i
    have := Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalRing_stalkSubalgebra
      M₀ (η i)
    have : IsRegularLocalRing (Y.presheaf.stalk (η i)) := hreg (η i)
    have : IsNoetherianRing (M₀.stalkSubalgebra (η i)) := by
      refine isNoetherianRing_of_surjective (Y.presheaf.stalk (η i)) _
        ((Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M₀ (η i)).codRestrict
          (M₀.stalkSubalgebra (η i))
          (fun a => (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mem_stalkSubalgebra M₀).2
            ⟨a, rfl⟩)) ?_
      rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ :=
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mem_stalkSubalgebra M₀).1 hb
      exact ⟨a, rfl⟩
    exact exists_minimalGenerators _
  choose c z hz using hgens
  have htr : Algebra.trdeg k Y.functionField ≤ n :=
    Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le
      f n hn
  obtain ⟨J, hVn, hJ, hJreg, hJsnc, hJprinc, hJone, hJcut, hJuniq⟩ :=
    hG Y.functionField Y M₀ hNF ISg h (fun i => M₀.stalkSubalgebra (η i)) c htr hreg hgen
      (fun i => ⟨η i, rfl⟩)
      (fun i => card_minimalGenerators_pos_of_ne_genericPoint M₀ (η i) (hηgen i) (z i) (hz i))
      (fun i j hij => (hηinj j i
        ((Desingularization.LogResolution.RegularSystemMonomials.pt_le_iff_specializes M₀ (η i) (η j)).1 hij)).symm)
      (fun i => Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_idealOfIdealSheaf_of_not_mem_support
        M₀ (hηS i))
      (by
        rintro i _ ⟨y, rfl⟩ hle h1
        have hy : η i ⤳ y :=
          (Desingularization.LogResolution.RegularSystemMonomials.pt_le_iff_specializes M₀ y (η i)).1 hle
        have hyS : y ∉ ISg.support :=
          Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.not_mem_support_of_one_mem
            M₀ hDU hPL ISg y h1
        exact Desingularization.LogResolution.RegularSystemMonomials.isTransverseCut_of_regular_quotient
          M₀ y (η i) hy (hreg y) (hq i y hy hyS) _ h1 (c i) (z i) (hz i))
      (by
        rintro _ ⟨y, rfl⟩ i j hij hi hj h1
        have hyS :=
          Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.not_mem_support_of_one_mem
            M₀ hDU hPL ISg y h1
        exact hyS (htwo y i j hij
          ((Desingularization.LogResolution.RegularSystemMonomials.pt_le_iff_specializes M₀ y (η i)).1 hi)
          ((Desingularization.LogResolution.RegularSystemMonomials.pt_le_iff_specializes M₀ y (η j)).1 hj)))
  obtain ⟨a, W, hWint, M', π, hbl, -, hasupp, hC, hmem, hdom, hWreg, hprop, hiso⟩ :=
    Desingularization.LogResolution.SingleBlowupResolution.exists_blowup_le_of_normalizedBlowup_isRegular k
      (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.specBlowupChartMemNormalizedChart k)
      (Desingularization.SemistableReduction.RegularSncBlowups.conductorContainsPow k)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.blowupChartLocalToGlobal k)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powMulIntegralClosurePowEqSpan k)
      (Desingularization.SemistableReduction.RegularSncBlowups.pushforwardIdealEqSpan_of_idealEqSpan k
        (Desingularization.SemistableReduction.RegularSncBlowups.ideal_eq_span_affineSections k))
      (Desingularization.SemistableReduction.RegularSncBlowups.ideal_eq_span_affineSections k)
      M₀ hNF ISg ISg (fun x hx => absurd (hreg x) hx) hgen (fun _ hx => hx)
      J hVn hJ hJreg hJprinc hJone
  refine ⟨a, W, π, hbl, hasupp, hWint, hWreg, hprop, hiso, fun w => ?_⟩
  have hVw : ∀ (w' : W), w' ⤳ w → ∀ g ∈ M'.stalkSubalgebra w,
      _root_.Desingularization.LogRegularModels.radical (M'.stalkSubalgebra w)
          (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf ISg)
            (M'.stalkSubalgebra w)) =
        _root_.Desingularization.LogRegularModels.radical (M'.stalkSubalgebra w) {g} →
      (w' ∈ π ⁻¹ᵁ Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg ↔
        _root_.Desingularization.LogRegularModels.IsUnitIn (M'.stalkSubalgebra w') g) := by
    intro w' hw' g hg hrad
    rw [← Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.one_mem_idealOfIdealSheaf_iff_isUnit_of_dominates
      M₀ hPL hDU ISg (hw'.map π.continuous) M' hw' (hdom w) (hdom w') hg hrad]
    constructor
    · intro hw
      exact Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_idealOfIdealSheaf_of_not_mem_support
        M₀ hw
    · intro h1
      exact Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.not_mem_support_of_one_mem
        M₀ hDU hPL ISg _ h1
  have hnv := (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.var
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    hVn hJ).1
  have hpt := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hnv (hmem w)
  by_cases hcl : w ∈ closure (π.base ⁻¹' (T ∩ (Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg : Set Y)))
  · have hclosure := fun w' =>
      Desingularization.LogResolution.RegularSystemMonomials.mem_closure_preimage_iff_pt_le M₀ M' π hC hdom
        (Desingularization.SemistableReduction.RegularSncBlowups.supportCompl ISg) hiso T η hT (fun i => hηS i) w'
    obtain ⟨i0, hi0⟩ := (hclosure w).1 hcl
    obtain ⟨-, m, zz, S, S', hspan, hdim, hdisj, hV, hcut⟩ :=
      Desingularization.LogResolution.RegularSystemMonomials.exists_regular_system_of_isTransverseCut
        (Desingularization.LogResolution.RegularSystemMonomials.regularOfTransverseCut_of_perfect k) M' w
        _ (M₀.stalkSubalgebra (η i0)) (c i0) hpt (hJcut i0 _ (hmem w) hi0) hi0 _ hVw
    refine ⟨m, zz, S, S', hspan, hdim, hdisj, hV, fun _ w' hw' => ?_⟩
    rw [hclosure w', ← hcut w' hw']
    constructor
    · rintro ⟨j, hj⟩
      have hji := hJuniq j i0 _ (hmem w)
        ((Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.stalkSubalgebra_le_of_specializes
          M' hw').trans hj) hi0
      rwa [hji] at hj
    · intro hle
      exact ⟨i0, hle⟩
  · obtain ⟨-, m, zz, S, hspan, hdim, hV⟩ :=
      Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.exists_regularSystemOfParameters_of_normalCrossings
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k)
        M' w _ hpt (hJsnc _ (hmem w)) _ hVw
    exact ⟨m, zz, S, ∅, hspan, hdim, Finset.disjoint_empty_right S, hV, fun hw => absurd hw hcl⟩

end

end Desingularization.LogResolution.RegularSystemMonomials.ModelsOverVarieties
