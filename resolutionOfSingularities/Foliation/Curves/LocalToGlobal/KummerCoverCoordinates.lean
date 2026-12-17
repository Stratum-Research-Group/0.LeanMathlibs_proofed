import Foliation.Curves.LocalToGlobal.KummerCoverOfChart
import Foliation.Curves.Local.Uniformization.InertiaRootsOfUnity

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem frameParam_mem_kap {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (j : Fin S.frame.residueTrdeg) : S.frame.residueCoord j ∈ c.residueField := by
  obtain ⟨s, hs⟩ := hc.isBaseChart.residueField_fg
  rw [hs]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)

theorem up_frameParam_mem_henselRing (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (j : Fin S.frame.residueTrdeg) : S.residueEvalInv (S.frame.residueCoord j) ∈ S.chartScaledHenselization c M :=
  up_mem_henselRing h1 hS h7 hc M (towerRing_mono c (Nat.zero_le _)
    (show S.frame.residueCoord j ∈ c.toBaseChart.baseRing from Local.Derivations.subset_henselizationIn' _ (Or.inl (frameParam_mem_kap hc j))))

theorem up_frameParam_mem_baseField (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (j : Fin S.frame.residueTrdeg) : S.residueEvalInv (S.frame.residueCoord j) ∈ S.functionField := by
  rw [show S.frame.residueCoord j = S.residueCoord (.inr (.inl j)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]
  exact Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _)

theorem up_towerElement_mem_baseField (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (p : S.extendedTower.Index) : S.residueEvalInv (S.extendedTower.elemAt p) ∈ S.functionField := by
  rw [show S.extendedTower.elemAt p = S.residueCoord (.inr (.inr p)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]
  exact Foliation.Curves.LocalToGlobal.mem_functionField_of_mem_liftField hS h1 (Foliation.Curves.LocalToGlobal.residueCoordLift_mem_liftField _)

theorem up_towerCoord_eq (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord p) = (S.residueEvalInv (S.extendedTower.elemAt p) - S.residueEvalInv (c.center p)) * (S.liftedMonomial (c.radius p))⁻¹ := by
  have hρQ := lat_subset_divisibleValueGroup hc _ (hc.radius_mem_lattice p)
  have hyK : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField := Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 (.inr (.inr p)))
  have haK := Foliation.Curves.LocalToGlobal.towerChart_center_mem_algClosureInCompletion hS h1 hc p
  have hxρK : S.frame.valuePow (c.radius p) ∈ algClosureInCompletion S.residueField := hS.frame_standard.2.valuePow_mem _ hρQ
  show S.residueEvalInv ((S.extendedTower.elemAt p - c.center p) / S.frame.valuePow (c.radius p)) = _
  rw [div_eq_mul_inv, LiftAlgebra.up_mul h1 hS (sub_mem hyK haK) (inv_mem hxρK), LiftAlgebra.up_sub h1 hS hyK haK,
    LiftAlgebra.up_inv h1 hS hxρK]
  rfl

theorem up_towerCoord_mem_kummerExtension (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord p) ∈ S.kummerExtension c := by
  rw [up_towerCoord_eq hS h1 hc p]
  exact mul_mem (sub_mem (mem_kummerExtension_of_mem_baseField c (up_towerElement_mem_baseField hS h1 p)) (liftedCentre_mem_kummerExtension hS h1 hc p))
    (inv_mem (x_mem_kummerExtension_of_mem_Lat hS h1 hc (hc.radius_mem_lattice p)))

theorem mem_Stil_of_mem_Co (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartCoords c M) : x ∈ S.chartInterKummer c M := by
  rw [mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension]
  rcases hx with ((hx | hx) | hx) | hx
  · obtain ⟨j, rfl⟩ := hx
    exact ⟨up_frameParam_mem_henselRing hS h1 h7 hc M j, mem_kummerExtension_of_mem_baseField c (up_frameParam_mem_baseField hS h1 j)⟩
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨chartMonomialCoord_mem_henselRing h1 hS h7 hc M i, chartMonomialCoord_mem_kummerExtension c i⟩
  · obtain ⟨p, rfl⟩ := hx
    exact ⟨up_mem_henselRing h1 hS h7 hc M (towerCoord_mem_towerRing_top c p), up_towerCoord_mem_kummerExtension hS h1 hc p⟩
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨omega_mem_henselRing c M i, omega_mem_kummerExtension hS h1 hc hM i⟩

theorem rootOfUnity_mem_Stil (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) (M : Fin S.dim → ℝ) {ζ : E} (hζ : ζ ^ S.kummerDegree c = 1) :
    ζ ∈ S.chartInterKummer c M :=
  mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨rootOfUnity_mem_henselRing hS h1 h7 hc hμ M hζ,
    (show ζ ∈ S.kummerExtension c from IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl hζ))))⟩

theorem chartMonomialCoord_pow_m'_mem_Stil_and_baseField (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (i : Fin S.frame.valueRank) :
    S.chartMonomialCoord c i ^ S.kummerDegree c ∈ S.chartInterKummer c M ∧ S.chartMonomialCoord c i ^ S.kummerDegree c ∈ S.functionField := by
  obtain ⟨-, -, hN⟩ := m'_pos_and_dvd hS hc
  obtain ⟨d, hd⟩ := hN
  refine ⟨⟨pow_mem (chartMonomialCoord_mem_henselRing h1 hS h7 hc M i) _, pow_mem (chartMonomialCoord_mem_kummerExtension c i) _⟩, ?_⟩
  rw [hd, pow_mul]
  exact pow_mem (X_pow_NL_mem_K hS h1 hc (AddSubgroup.subset_closure (Set.mem_range_self i))) _

theorem omega_pow_m'_mem_Stil_and_baseField (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) :
    S.scaledParam M i ^ S.kummerDegree c ∈ S.chartInterKummer c M ∧ S.scaledParam M i ^ S.kummerDegree c ∈ S.functionField := by
  obtain ⟨-, hm, hN⟩ := m'_pos_and_dvd hS hc
  refine ⟨⟨pow_mem (omega_mem_henselRing c M i) _, pow_mem (omega_mem_kummerExtension hS h1 hc hM i) _⟩, ?_⟩
  unfold scaledParam
  rw [div_pow]
  refine div_mem ?_ ?_
  · obtain ⟨d, hd⟩ := hm; rw [hd, pow_mul]; exact pow_mem (n_pow_m_mem_K_of_lt hS i hi) _
  · obtain ⟨d, hd⟩ := hN; rw [hd, pow_mul]; exact pow_mem (X_pow_NL_mem_K hS h1 hc (hM i)) _

end

end Foliation.Curves.LocalToGlobal
