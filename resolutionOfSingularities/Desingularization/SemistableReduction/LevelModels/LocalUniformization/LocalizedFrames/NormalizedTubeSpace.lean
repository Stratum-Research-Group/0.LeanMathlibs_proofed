import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.ExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def NormalizedTubeSpace (A : LocalizedFrame vk) : Type u := ↥A.F.normalizedTube

noncomputable instance instTopologicalSpaceNormalizedTubeSpace (A : LocalizedFrame vk) : TopologicalSpace (NormalizedTubeSpace A) :=
  A.F.normTopology.induced Subtype.val

variable {A : LocalizedFrame vk}

def NormalizedTubeSpace.mk (w : A.Point) (h : w ∈ A.F.normalizedTube) : NormalizedTubeSpace A := ⟨w, h⟩

theorem isCoherentIdealSheaf_and_isCosupportedIn {J : IdealSheaf vk A.K} (h : A.F.IsAdmissibleIdeal A.variety J) : IsCoherentIdealSheaf A.variety J ∧ IsCosupportedIn A.variety J A.F.π :=
  ⟨h.1, fun R hR _ hf => h.2.2 R hR (subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩)⟩

theorem continuous_idealNorm (J : IdealSheaf vk A.K) (h : IsCoherentIdealSheaf A.variety J ∧ IsCosupportedIn A.variety J A.F.π) :
    Continuous fun u : NormalizedTubeSpace A => idealNorm A.variety J u.1 := by
  have h1 : @Continuous _ _ A.F.normTopology _ (idealNorm A.variety J) :=
    continuous_iInf_dom (i := (⟨J, h⟩ : {J : IdealSheaf vk A.K // IsCoherentIdealSheaf A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact h1.comp continuous_induced_dom

theorem hasNormalizedTubeNeighborhood_iff_mem_interior (P : A.Point → Prop) (w : NormalizedTubeSpace A) : HasNormalizedTubeNeighborhood A.F P w.1 ↔ w ∈ interior {u : NormalizedTubeSpace A | P u.1} := by
  rw [mem_interior]
  constructor
  · rintro ⟨N, hN, hw, h⟩
    exact ⟨Subtype.val ⁻¹' N, fun u hu => h u.1 ⟨hu, u.2⟩,
      @isOpen_induced (NormalizedTubeSpace A) A.Point A.F.normTopology Subtype.val N hN, hw⟩
  · rintro ⟨U, hU, hUo, hw⟩
    obtain ⟨N, hN, e⟩ := (isOpen_induced_iff (t := A.F.normTopology)).1 hUo
    refine ⟨N, hN, ?_, fun w' hw' => hU (show (⟨w', hw'.2⟩ : NormalizedTubeSpace A) ∈ U from e ▸ hw'.1)⟩
    have : w ∈ Subtype.val ⁻¹' N := e.symm ▸ hw
    exact this

theorem idealNorm_pos (L : AlgebraicLemmas vk) {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) {w : A.Point} (hw : w ∈ A.F.tube A.variety) :
    0 < A.idealNorm J w :=
  (HasUniqueCenterIn.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses (exists_hasUniqueCenterIn L.standing_hypotheses hw).choose_spec hJ).2.1

theorem idealNorm_le_one (L : AlgebraicLemmas vk) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J) {w : A.Point} (hw : w ∈ A.F.tube A.variety) :
    A.idealNorm J w ≤ 1 :=
  (L.valuation_point.norm_ops A.F.var hJ hJ hw.2.2).2.2.2.2.2.1

theorem idealNorm_idealMul (L : AlgebraicLemmas vk) {I J : IdealSheaf vk A.K} (hI : IsCoherentIdealSheaf A.variety I) (hJ : IsCoherentIdealSheaf A.variety J) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) :
    A.idealNorm (idealMul I J) w = A.idealNorm I w * A.idealNorm J w :=
  (L.valuation_point.norm_ops A.F.var hI hJ hw.2.2).1

theorem idealNorm_idealAdd (L : AlgebraicLemmas vk) {I J : IdealSheaf vk A.K} (hI : IsCoherentIdealSheaf A.variety I) (hJ : IsCoherentIdealSheaf A.variety J) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) :
    A.idealNorm (idealAdd I J) w = max (A.idealNorm I w) (A.idealNorm J w) :=
  (L.valuation_point.norm_ops A.F.var hI hJ hw.2.2).2.1

theorem idealNorm_idealPow (L : AlgebraicLemmas vk) {I : IdealSheaf vk A.K} (hI : IsCoherentIdealSheaf A.variety I) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (n : ℕ) :
    A.idealNorm (idealPow I n) w = A.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops A.F.var hI hI hw.2.2).2.2.1 n

theorem idealNorm_unitIdeal (L : AlgebraicLemmas vk) {w : A.Point} (hw : w ∈ A.F.tube A.variety) (h1 : IsCoherentIdealSheaf A.variety A.unitIdeal) :
    A.idealNorm A.unitIdeal w = 1 := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  exact ((L.valuation_point.norm_ops A.F.var h1 h1 hw.2.2).2.2.2.2.2.2 R hR c).2 (one_mem R)

theorem idealNorm_eq_of_log_eq (L : AlgebraicLemmas vk) {I J : IdealSheaf vk A.K} (hI : A.F.IsAdmissibleIdeal A.variety I) (hJ : A.F.IsAdmissibleIdeal A.variety J)
    {w w' : A.Point}
    (hw : w ∈ A.F.tube A.variety) (hw' : w' ∈ A.F.tube A.variety)
    (h : Real.log (A.idealNorm I w) = Real.log (A.idealNorm J w')) :
    A.idealNorm I w = A.idealNorm J w' :=
  Real.log_injOn_pos (idealNorm_pos L hI hw) (idealNorm_pos L hJ hw') h

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
