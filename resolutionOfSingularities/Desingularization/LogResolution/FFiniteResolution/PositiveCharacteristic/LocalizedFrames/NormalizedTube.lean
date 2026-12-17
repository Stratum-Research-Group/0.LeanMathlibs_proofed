import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RelativeExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def NormalizedTube (A : LocalizedFrame k) : Type u := ↥A.F.normalizedTube
noncomputable instance instTopologicalSpaceNormalizedTube (A : LocalizedFrame k) : TopologicalSpace (NormalizedTube A) :=
  A.F.normTopology.induced Subtype.val

variable {A : LocalizedFrame k}

def NormalizedTube.mk (w : A.Point) (h : w ∈ A.F.normalizedTube) : NormalizedTube A := ⟨w, h⟩

theorem isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal {J : IdealSheaf k A.K} (h : A.F.IsAdmissibleIdeal A.space J) : IsCoherentIdeal A.space J ∧ IsCosupportedIn A.space J A.F.π :=
  ⟨h.1, fun R hR _ hf => h.2.2 R hR (subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩)⟩

theorem continuous_idealNorm (J : IdealSheaf k A.K) (h : IsCoherentIdeal A.space J ∧ IsCosupportedIn A.space J A.F.π) :
    Continuous fun u : NormalizedTube A => idealNorm A.space J u.1 := by
  have h1 : @Continuous _ _ A.F.normTopology _ (idealNorm A.space J) :=
    continuous_iInf_dom (i := (⟨J, h⟩ : {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact h1.comp continuous_induced_dom

theorem near_iff_mem_interior (P : A.Point → Prop) (w : NormalizedTube A) : IsEventuallyOnNormalizedTube A.F P w.1 ↔ w ∈ interior {u : NormalizedTube A | P u.1} := by
  rw [mem_interior]
  constructor
  · rintro ⟨N, hN, hw, h⟩
    exact ⟨Subtype.val ⁻¹' N, fun u hu => h u.1 ⟨hu, u.2⟩,
      @isOpen_induced (NormalizedTube A) A.Point A.F.normTopology Subtype.val N hN, hw⟩
  · rintro ⟨U, hU, hUo, hw⟩
    obtain ⟨N, hN, e⟩ := (isOpen_induced_iff (t := A.F.normTopology)).1 hUo
    refine ⟨N, hN, ?_, fun w' hw' => hU (show (⟨w', hw'.2⟩ : NormalizedTube A) ∈ U from e ▸ hw'.1)⟩
    have : w ∈ Subtype.val ⁻¹' N := e.symm ▸ hw
    exact this

theorem idealNorm_pos (L : CommutativeAlgebraHypotheses k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    0 < A.idealNorm J w :=
  (HasUniqueCenter.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses (exists_hasUniqueCenter L.localResolutionHypotheses hw).choose_spec hJ).2.1

theorem idealNorm_le_one (L : CommutativeAlgebraHypotheses k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    A.idealNorm J w ≤ 1 :=
  (L.valuation_point.norm_ops A.F.var hJ hJ hw.2.2).2.2.2.2.2.1

theorem idealNorm_mulIdeal (L : CommutativeAlgebraHypotheses k) {I J : IdealSheaf k A.K} (hI : IsCoherentIdeal A.space I) (hJ : IsCoherentIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) :
    A.idealNorm (mulIdeal I J) w = A.idealNorm I w * A.idealNorm J w :=
  (L.valuation_point.norm_ops A.F.var hI hJ hw.2.2).1

theorem idealNorm_addIdeal (L : CommutativeAlgebraHypotheses k) {I J : IdealSheaf k A.K} (hI : IsCoherentIdeal A.space I) (hJ : IsCoherentIdeal A.space J) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) :
    A.idealNorm (addIdeal I J) w = max (A.idealNorm I w) (A.idealNorm J w) :=
  (L.valuation_point.norm_ops A.F.var hI hJ hw.2.2).2.1

theorem idealNorm_powIdeal (L : CommutativeAlgebraHypotheses k) {I : IdealSheaf k A.K} (hI : IsCoherentIdeal A.space I) {w : A.Point} (hw : w ∈ A.F.tube A.space) (n : ℕ) :
    A.idealNorm (powIdeal I n) w = A.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops A.F.var hI hI hw.2.2).2.2.1 n

theorem idealNorm_oneIdeal (L : CommutativeAlgebraHypotheses k) {w : A.Point} (hw : w ∈ A.F.tube A.space) (h1 : IsCoherentIdeal A.space A.oneIdeal) :
    A.idealNorm A.oneIdeal w = 1 := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  exact ((L.valuation_point.norm_ops A.F.var h1 h1 hw.2.2).2.2.2.2.2.2 R hR c).2 (one_mem R)

theorem idealNorm_eq_of_log_eq (L : CommutativeAlgebraHypotheses k) {I J : IdealSheaf k A.K} (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J) {w w' : A.Point}
    (hw : w ∈ A.F.tube A.space) (hw' : w' ∈ A.F.tube A.space) (h : Real.log (A.idealNorm I w) = Real.log (A.idealNorm J w')) :
    A.idealNorm I w = A.idealNorm J w' :=
  Real.log_injOn_pos (idealNorm_pos L hI hw) (idealNorm_pos L hJ hw') h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
