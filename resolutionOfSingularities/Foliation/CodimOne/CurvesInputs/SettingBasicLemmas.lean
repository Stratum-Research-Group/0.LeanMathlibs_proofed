import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem _root_.Foliation.CodimOne.CurvesInputs.henselizationIn_mono_of_subset {O : Subalgebra k E} {P C C' : Set E} (h : C ⊆ C') :
    henselizationIn O P C ≤ henselizationIn O P C' :=
  sInf_le_sInf (fun _ hH => ⟨hH.1, h.trans hH.2.1, hH.2.2⟩)

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem ev_one_of_isStdRg' (hS : S.IsStandardRings) : S.residueEval 1 = 1 := by
  simpa using hS.residueEval_algebraMap 1

theorem ev_zero_of_isStdRg' (hS : S.IsStandardRings) : S.residueEval 0 = 0 := by
  simpa using hS.residueEval_algebraMap 0

def normLeOneSubalgebra_of_IsStandardRings (hS : S.IsStandardRings) : Subalgebra k E where
  carrier := {h | h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨S.strictHenselization.mul_mem ha hb, ?_⟩
    rw [hS.residueEval_mul a ha b hb, norm_mul]
    exact mul_le_one₀ ha' (norm_nonneg _) hb'
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨S.strictHenselization.add_mem ha hb, ?_⟩
    rw [hS.residueEval_add a ha b hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' hb')
  algebraMap_mem' := by
    intro c
    refine ⟨S.strictHenselization.algebraMap_mem c, ?_⟩
    rw [hS.residueEval_algebraMap c]
    by_cases hc : c = 0
    · subst hc; simp
    · exact (hS.frame_standard.1.2.2.norm_algebraMap_eq_one c hc).le

theorem coe_Oc_eq_norm_ev_le_one_of_isStdRg (hS : S.IsStandardRings) : (S.valuationRingPreimage : Set E) = {h | h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1} := by
  apply Set.Subset.antisymm
  · have : S.valuationRingPreimage ≤ normLeOneSubalgebra_of_IsStandardRings hS := Algebra.adjoin_le (fun _ hh => hh)
    exact this
  · intro h hh
    exact Algebra.subset_adjoin hh

theorem w_semivaluation_nonneg_pos_on_Oc_of_isStdRg (hS : S.IsStandardRings) :
    (∀ a ∈ S.valuationRingPreimage, ∀ b ∈ S.valuationRingPreimage, S.residueValuation (a * b) = S.residueValuation a + S.residueValuation b ∧ min (S.residueValuation a) (S.residueValuation b) ≤ S.residueValuation (a + b)) ∧
    S.residueValuation 1 = 0 ∧ S.residueValuation 0 = ⊤ ∧ (∀ a ∈ S.valuationRingPreimage, 0 ≤ S.residueValuation a) ∧ (∀ a ∈ S.valuationRingPreimage, a ∈ S.positiveValuationSet → 0 < S.residueValuation a) := by
  have hc := coe_Oc_eq_norm_ev_le_one_of_isStdRg hS
  have mem : ∀ a ∈ S.valuationRingPreimage, a ∈ S.strictHenselization ∧ ‖S.residueEval a‖ ≤ 1 := fun a ha => by
    have : a ∈ (S.valuationRingPreimage : Set E) := ha
    rw [hc] at this; exact this
  refine ⟨fun a ha b hb => ⟨?_, ?_⟩, ?_, ?_, fun a ha => ?_, fun a ha hP => ?_⟩
  · unfold residueValuation; rw [hS.residueEval_mul a (mem a ha).1 b (mem b hb).1]; exact nu_mul' _ _
  · unfold residueValuation; rw [hS.residueEval_add a (mem a ha).1 b (mem b hb).1]; exact min_le_nu_add' _ _
  · unfold residueValuation; rw [ev_one_of_isStdRg' hS, nu_of_ne one_ne_zero]; simp [addValReal]
  · unfold residueValuation; rw [ev_zero_of_isStdRg' hS]; exact nu_zero'
  · unfold residueValuation
    have := (coe_le_nu_iff' (S.residueEval a) 0).mpr (by simpa using (mem a ha).2)
    simpa using this
  · unfold residueValuation
    have := (coe_lt_nu_iff' (S.residueEval a) 0).mpr (by simpa using (show ‖S.residueEval a‖ < 1 from hP))
    simpa using this

theorem R_le_valuationRingScaledHenselization_of_chart_topRing_subset_normLeOneIn' (c : TowerChart S.frame S.extendedTower) (hR : (c.stageRing S.extendedTower.numBlocks : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField)) (M : Fin S.dim → ℝ) :
    S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M :=
  CodimOne.CurvesInputs.henselizationIn_mono_of_subset (Set.union_subset_union_left _ (fun _ h => ⟨h.1, hR h.2⟩))

theorem one_mem_valuationRingScaledHenselization_satisfies_memScaledHenselizationForLargeExponents_of_isStdRg (hS : S.IsStandardRings) (M : Fin S.dim → ℝ) :
    ∃ hA : (1 : E) ∈ S.valuationRingScaledHenselization M, (S.residueEval 1 = 0 → (⟨1, hA⟩ : S.valuationRingScaledHenselization M) ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M) ∧
      (0 < S.residueValuation 1 → (⟨1, hA⟩ : S.valuationRingScaledHenselization M) ∈ S.positiveValuationIdeal (S.valuationRingScaledHenselization M)) := by
  refine ⟨(S.valuationRingScaledHenselization M).one_mem, fun h => ?_, fun h => ?_⟩
  · rw [ev_one_of_isStdRg' hS] at h; exact absurd h one_ne_zero
  · have : S.residueValuation 1 = 0 := (w_semivaluation_nonneg_pos_on_Oc_of_isStdRg hS).2.1
    rw [this] at h; exact absurd h (lt_irrefl _)

theorem normalizedDerivation_eq_inv_normalizingMonomial_smul_Dc' (S : StrictHenselianSetting k Ω E) : S.normalizedDerivation = (S.normalizingMonomial)⁻¹ • S.foliationDerivation := by
  unfold normalizedDerivation normalizingMonomial
  congr 1
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl (fun i _ => zpow_neg _ _)

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
