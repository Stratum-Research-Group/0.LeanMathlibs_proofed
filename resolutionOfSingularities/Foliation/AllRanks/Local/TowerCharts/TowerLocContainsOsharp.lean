import Foliation.AllRanks.Local.TowerCharts.TowerChartDefs
import Foliation.AllRanks.Local.RuleLists.ChartRingOfRules
import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.LocalMapIntoNormalization
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem mem_of_isIntegral_of_mul_eq {A : Subalgebra k E} [IsIntegrallyClosed A] {y : E} (a b : A) (hb : b ≠ 0)
    (hy : y * b = a) (hint : IsIntegral A y) : y ∈ A := by
  have hinj : Function.Injective (Algebra.ofId A E) := by
    intro u v h; exact Subtype.ext h
  let f := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hbn : b ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hb
  have hbL : (b : E) ≠ 0 := fun h => hb (Subtype.ext h)
  have hf : f (IsLocalization.mk' (FractionRing A) a ⟨b, hbn⟩) = y := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
    change (a : E) / (b : E) = y
    rw [← hy, mul_div_assoc, div_self hbL, mul_one]
  rw [← hf] at hint
  have hz := (isIntegral_algHom_iff f f.toRingHom.injective).mp hint
  obtain ⟨a0, ha0⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  have : y = (a0 : E) := by
    rw [← hf, ← ha0, AlgHom.commutes]; rfl
  rw [this]; exact a0.2

variable {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem towerRing_le_Osh (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    S.chartScaledHenselization c M ≤ S.strictHenselization :=
  CodimOne.CurvesInputs.R_le_Osh hS hP.b2L2 hP.b2D5 hm.1 (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM)

theorem towerLoc_le_Osh (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel ≤ S.strictHenselization :=
  localizationAt_Pn_le_Osh_of_isStdRg hS (towerRing_le_Osh hS hP hM hm)

theorem towerLoc_isIntegrallyClosed (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : IsIntegrallyClosed (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) := by
  have hRO := towerRing_le_Osh hS hP hM hm
  haveI := CodimOne.CurvesInputs.R_isIntegrallyClosed hP.b2D5 hm.1 (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM)
  letI : Algebra (S.chartScaledHenselization c M) (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) :=
    (Subalgebra.inclusion (le_localizationAt_Pn_of_isStdRg hS _)).toRingHom.toAlgebra
  haveI hloc := isLocalizationAtPrime_evKernelIdeal_of_between hS hRO (le_localizationAt_Pn_of_isStdRg hS _) le_rfl
    (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hRO (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)
  exact isIntegrallyClosed_of_isLocalization _ (evKernelIdeal hS _ hRO).primeCompl
    (fun x hx => mem_nonZeroDivisors_of_ne_zero fun h0 => hx (by rw [h0]; exact zero_mem _))

theorem A_le_towerRing (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : S.affineRing ≤ S.chartScaledHenselization c M := by
  have h : Algebra.adjoin k (L.affineGenerators : Set E) ≤ S.chartScaledHenselization c M :=
    Algebra.adjoin_le fun x hx => list_subset_R_of_meetsTowerChartRules hS hP hL hM hm (Or.inl (Or.inl hx))
  rwa [hL.affineGenerators_spec.2] at h

theorem O_le_towerLoc (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : S.localRing ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
  intro z hz
  have hz' : z ∈ (S.localRing : Set E) := hz
  rw [hS.localRing_eq] at hz'
  obtain ⟨a, b, hb, rfl⟩ := hz'
  exact div_mem_localizationAt_Pn_ringPart (A_le_towerRing hS hP hL hM hm a.2) (A_le_towerRing hS hP hL hM hm b.2)
    (ev_ne_zero_of_not_mem_centrePrime hS b hb)

theorem exists_div_eq_of_mem_adjoin_n (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) {h : E}
    (hh : h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i}) :
    ∃ a ∈ S.chartScaledHenselization c M, ∃ b ∈ S.chartScaledHenselization c M, b ≠ 0 ∧ h = a / b := by
  induction hh using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨_, n_mem_R_of_meetsTowerChartRules hS hP hM hm i, 1, one_mem _, one_ne_zero, (div_one _).symm⟩
  | algebraMap x =>
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hS.affineRing_fraction (x : E) x.2
    exact ⟨a, A_le_towerRing hS hP hL hM hm ha, b, A_le_towerRing hS hP hL hM hm hb, hb0, hx⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    exact ⟨a1 * b2 + a2 * b1, add_mem (mul_mem ha1 hb2) (mul_mem ha2 hb1), b1 * b2, mul_mem hb1 hb2,
      mul_ne_zero h1 h2, by field_simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a1, ha1, b1, hb1, h1, rfl⟩ := hx
    obtain ⟨a2, ha2, b2, hb2, h2, rfl⟩ := hy
    exact ⟨a1 * a2, mul_mem ha1 ha2, b1 * b2, mul_mem hb1 hb2, mul_ne_zero h1 h2, by rw [div_mul_div_comm]⟩
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, h0, rfl⟩ := hx
    by_cases ha0 : a = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem boundaryNormalization_le_towerLoc (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) : S.kummerNormalization ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
  intro h hh
  have hh' : h ∈ (S.kummerNormalization : Set E) := hh
  rw [hS.kummerNormalization_eq] at hh'
  obtain ⟨hK, hint⟩ := hh'
  haveI := towerLoc_isIntegrallyClosed hS hP hM hm
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_eq_of_mem_adjoin_n hS hP hL hM hm hK
  have hle : S.chartScaledHenselization c M ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := le_localizationAt_Pn_of_isStdRg hS _
  have hO := O_le_towerLoc hS hP hL hM hm
  letI : Algebra S.localRing (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) := (Subalgebra.inclusion hO).toRingHom.toAlgebra
  haveI : IsScalarTower S.localRing (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine mem_of_isIntegral_of_mul_eq ⟨a, hle ha⟩ ⟨b, hle hb⟩ (fun h0 => hb0 (congrArg Subtype.val h0)) ?_
    (IsIntegral.tower_top hint)
  show a / b * b = a
  rw [div_mul_cancel₀ _ hb0]

theorem ev_ne_zero_of_isUnit_towerLoc (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) (x : localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) (hx : IsUnit x) : S.residueEval (x : E) ≠ 0 := by
  obtain ⟨u, rfl⟩ := hx
  have hO := towerLoc_le_Osh hS hP hM hm
  have e := hS.residueEval_mul _ (hO (u : localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel).2) _ (hO (↑u⁻¹ : localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel).2)
  have h1 : ((u : localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) : E) * ((↑u⁻¹ : localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) : E) = 1 := by
    rw [← Subalgebra.coe_mul, u.mul_inv]; rfl
  rw [h1, StrictHenselianSetting.ev_one_of_isStdRg hS] at e
  intro h0; rw [h0, zero_mul] at e; exact one_ne_zero e

theorem boundaryNormalization_towerLoc_isLocalHom (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) :
    IsLocalHom (Subalgebra.inclusion (boundaryNormalization_le_towerLoc hS hP hL hM hm)).toRingHom :=
  ⟨fun x hx => (CodimOne.CurvesInputs.isUnit_Osharp_iff_ev_ne_zero hS x).2 (ev_ne_zero_of_isUnit_towerLoc hS hP hM hm _ hx)⟩

end Foliation.AllRanks.Local.TowerCharts
