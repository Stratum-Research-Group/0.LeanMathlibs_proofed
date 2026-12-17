import Foliation.AllRanks.Local.LieAlgebroid.ThickTowerChartStatement
import Foliation.AllRanks.Local.TerminalCase.SettingCompatibility
import Foliation.AllRanks.Local.GradedData.GradedFrameDerivations
import Foliation.AllRanks.Local.TerminalCase.TerminalCaseConclusion
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts LieAlgebroid
open GradedData

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem hasCentredUnitCharts_congr {K K' : IntermediateField k Ω} (hK : K' = K) {F : MonomialFrame K} {F' : MonomialFrame K'}
    (hF : HEq F' F) {T T' : BlockTower Ω} (hT : T' = T) {δ : Derivation k Ω Ω} {φ s : EReal} {m0 : ℕ}
    (h : HasCentredUnitCharts K F T δ φ s m0) : HasCentredUnitCharts K' F' T' δ φ s m0 := by
  subst hK; subst hT
  obtain rfl := eq_of_heq hF
  exact h

theorem derivation_eqOn_algClosure_of_eqOn [CharZero k] {K : IntermediateField k Ω} (D1 : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (D2 : Derivation k Ω Ω)
    (hK : ∀ a ∈ K, derivationToFun D1 a = D2 a) : ∀ a ∈ algClosureInCompletion K, derivationToFun D1 a = D2 a := by
  let D1' : Derivation k (algClosureInCompletion K) Ω := (Algebra.linearMap (algClosureInCompletion K) Ω).compDer D1
  let D2' : Derivation k (algClosureInCompletion K) Ω := D2.compAlgebraMap (algClosureInCompletion K)
  have hD1' : ∀ a : algClosureInCompletion K, D1' a = ((D1 a : algClosureInCompletion K) : Ω) := fun a => rfl
  have hD2' : ∀ a : algClosureInCompletion K, D2' a = D2 (a : Ω) := fun a => rfl
  have hle : K ≤ Curves.Local.Derivations.derivationKernelField (D1' - D2') := by
    intro a ha
    have haK : a ∈ algClosureInCompletion K := Curves.Local.Derivations.le_relAlgClosure K ha
    refine ⟨haK, ?_⟩
    rw [Derivation.sub_apply, hD1', hD2', sub_eq_zero]
    have := hK a ha
    rw [CoordinateDerivation.derivationToFun_eq_apply _ haK] at this
    exact this
  have hall := relAlgClosure_le_derivationKernelField (D1' - D2') hle le_rfl
  intro a ha
  have h0 := apply_eq_zero_of_mem_derivationKernelField (D := D1' - D2') (a := ⟨a, ha⟩) (hall ha)
  rw [Derivation.sub_apply, hD1', hD2', sub_eq_zero] at h0
  rw [CoordinateDerivation.derivationToFun_eq_apply _ ha]
  exact h0

variable {E : Type u} [Field E] [Algebra k E]

theorem ev_derivation_eq_anchor {n ρ : ℕ} {D : UniformizationData k Ω E} {S : StrictHenselianSetting k Ω E} (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSG : IsGradedStandard S)
    (hC : SameTowerData S D) {X : Derivation k E E} (hX : IsLogDerivation S X)
    (htan : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) {δ : Derivation k Ω Ω} (hanc : IsResidueDerivation D X δ) :
    ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun (Statement.residueDerivation S X) a = δ a := by
  have hS := hSG.toIsStandardRings
  haveI : CharZero k := hS.charZero
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  have hKT : D.residueField = S.residueField := TerminalCase.kT_eq_of_compat hS hC
  have hOs : ∀ w, w ∈ D.boundaryNormalization ↔ w ∈ S.kummerNormalization := TerminalCase.mem_boundaryNormalization_iff_of_compat hV hS hC
  refine derivation_eqOn_algClosure_of_eqOn (Statement.residueDerivation S X) δ fun a ha => ?_
  rw [← hKT] at ha
  obtain ⟨h, hh, rfl⟩ := (TerminalCase.sharpResidue_isResidueMap hV).2.1 a ha
  have hhS := (hOs h).1 hh
  have hXh : X h ∈ D.boundaryNormalization := (hOs _).2 (hX.1 h hhS)
  have e1 := (gradedFrameDerivationsExist S hSG).2.2.2 X hX htan h hhS
  rw [TerminalCase.ev_eq_sharpResidue_of_compat hV hS hC hh, TerminalCase.ev_eq_sharpResidue_of_compat hV hS hC hXh] at e1
  rw [← e1]
  exact (hanc.2 h hh _ _ (TerminalCase.sharpResidue_spec hV hh) (TerminalCase.sharpResidue_spec hV hXh)).symm

end Foliation.AllRanks.Local.LieAlgebroid
