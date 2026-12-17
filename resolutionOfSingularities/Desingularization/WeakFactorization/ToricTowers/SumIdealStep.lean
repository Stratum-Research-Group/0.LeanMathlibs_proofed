import Desingularization.WeakFactorization.ToricTowers.PrincipalizationStep
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable (k : Type u) [Field k] [PerfectField k]

theorem sum_ideal_step_of_stages (hMS : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.MonomialSum k)
    (hPB : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.PermissibleBlowup k)
    (hInv : InvariantStep' k) (hHP : LevelPersists k) (hKU : KappaLifts k) (hCF : CoefficientFamilyLift k) (hLU : LogMonomialLift k)
    (hC : GoodChartOfIsChartAt k) (hJI : TowerWeightIdealIsIdealSheaf k) (hJM : TowerWeightIdealPrincipalMonomial k) (hAS : AlphaStep k) (hOf : CentersOffBaseStep k)
    (hDU : DoneIdealsLift k) (hSP : SumPrincipal k) : SumIdealStep k := by
  have := Desingularization.PerfectBaseField.of_perfectField k
  intro K L _ _ _ _ S T r T1 done doneS Sg hy hSg hc hd hall hdS hI
  have hCO : ∀ x ∈ S.wallSpace.space, GoodChart (S.chamberIndex x) :=
    fun x hx => hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (chart_at_of_side_ok hy.side_ok hx).1
  have hsn1 := snc_tower k hPB T1 (snc_resolution_of_side_ok k hy.side_ok)
  have hX : MonomialTowers.SncSpace T1.last T1.lastDivisor := hsn1 (Fin.last _)
  have hPM : ∀ w : ℕ, w < S.bound → ∀ R ∈ T1.last,
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (pulledGradedIdeal S T Sg w) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T1.lastDivisor (pulledGradedIdeal S T Sg w) R :=
    fun w hw R hR => hI.done_principal_monomial _ (hall Sg hSg hc w hw) R hR
  let J : Fin S.bound → _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun t => towerWeightIdeal S T r Sg t
  have hJidl : ∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal T1.last (J t) :=
    fun t => hJI K L S T r T1.last T1.lastDivisor hy hX.is_variety hI.over_last hI.tracked_last Sg hSg hc hPM t t.isLt
  have hJpm : ∀ t, ∀ R ∈ T1.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T1.lastDivisor (J t) R :=
    fun t R hR => hJM K L S T r T1.last T1.lastDivisor hy hX.is_variety hI.tracked_last Sg hSg hc t t.isLt R hR (hPM t t.isLt R hR).1
      (hPM t t.isLt R hR).2
  obtain ⟨T', hAl, hOffD, hlast⟩ := hMS K T1.last T1.lastDivisor S.bound J hX hJidl hJpm
  have hsn' := snc_tower k hPB T' hX
  have hov' := over_tower_spaces T' hI.over_last
  have hkey := hAS K L S T r T1.last T1.lastDivisor T' hy (fun q => ⟨hsn' q, hov' q⟩) hAl
  have htr' := track_tower k hInv hHP hKU hCF hLU hPB hC hy T' hX hI.over_last hI.tracked_last hkey
  let T2 := towerAppend T1 T'
  have hrv : ∀ q, IsRegularSpace (T2.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T2.spaces q) := by
    intro q
    rcases towerAppend_spaces_cases T1 T' q with ⟨q1, hx, _⟩ | ⟨q2, hx, _⟩
    · rw [hx]; exact hI.regular_variety_stages q1
    · rw [hx]; exact ⟨regular_of_track hCO (hov' q2) (htr' q2), (hsn' q2).is_variety⟩
  have hDUo := hDU K L S T r T1 done doneS T' hy hI hd hdS (fun _ => hall)
    (fun q => ⟨hsn' q, hov' q, htr' q⟩)
  refine ⟨T2, ⟨hI.length_le.trans (Nat.le_add_right _ _), ?_, hrv, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    show towerAppendCenters T1 T' q = _
    rw [towerAppendCenters_of_lt T1 T' q (by have := hI.length_le; omega)]
    exact hI.centers_prefix ⟨q.val, _⟩ hq
  · apply hOf K L S T2 T1.length hy.side_ok hy.base_ideal_isIdeal hy.base_isVariety hrv
    · intro q hq
      show Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (towerAppendSpaces T1 T' q.castSucc) _ (towerAppendCenters T1 T' q)
      rw [towerAppendSpaces_of_le T1 T' q.castSucc (by simp; omega), towerAppendCenters_of_lt T1 T' q hq]
      exact hI.centers_off_base_ideal ⟨q.val, hq⟩
    · intro q hq R hR hD _
      change R ∈ towerAppendSpaces T1 T' q.castSucc at hR
      change (1 : K) ∈ towerAppendDivisors T1 T' q.castSucc R at hD
      show (1 : K) ∈ towerAppendCenters T1 T' q R
      rw [towerAppendSpaces_of_ge T1 T' q.castSucc (by simp; omega)] at hR
      rw [towerAppendDivisors_of_ge T1 T' q.castSucc (by simp; omega)] at hD
      rw [towerAppendCenters_of_ge T1 T' q hq]
      have hq' : q.val < T1.length + T'.length := q.isLt
      exact hOffD ⟨q.val - T1.length, by omega⟩ R hR hD
  · show S.LiesOver T2.last
    rw [towerAppend_last]; exact hov' _
  · intro hT q
    rcases towerAppend_spaces_cases T1 T' q with ⟨q1, hx, hdd⟩ | ⟨q2, hx, hdd⟩
    · rw [hx, hdd]; exact hI.toricAll_of_toricAll hT q1
    · rw [hx, hdd]
      intro x hx' R hR hdx
      obtain ⟨_, _, _, _, _, _, W, _⟩ := htr' q2 x hx' R hR hdx
      exact ⟨W⟩
  · intro J' hJ R hR
    rw [towerAppend_last] at hR
    rw [towerAppend_lastDivisor]
    exact hDUo.1 J' hJ R hR
  · intro J' hJ R hR
    rw [towerAppend_last] at hR
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hSP K L S T r T1 done doneS Sg T' hy hSg hc hI (hall Sg hSg hc) (fun q => ⟨hsn' q, hov' q, htr' q⟩)
        (fun R hR => (hlast R hR).1) R hR
    · exact hDUo.2 J' hJ R hR
  · show TrackedAlongTower S T r T2.last T2.lastDivisor
    rw [towerAppend_last, towerAppend_lastDivisor]; exact htr' _

end

end Desingularization.WeakFactorization.ToricTowers
