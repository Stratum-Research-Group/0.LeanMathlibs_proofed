import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RankOneCharacter
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesAlgClosed
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def completedResidueAlgebra : U.K' →+* U.AA where
  toFun := residueAlgebra U
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma unit_le (m : Fin j) : ‖((U.u m : U.K') : P)‖ ≤ 1 := by
  have hp := (Fact.out : p.Prime).pos
  exact (U.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 m

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, algebraEquiv U δ) (hm : ∀ δ ∈ E, supNormBound U δ)
include hiso hm

theorem exists_embedding (hUU : Desingularization.SemistableReduction.RegularModels.HullDynamics.unitSubgroup.{u} p) (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p) {χ : U.AA} (hχ1 : ‖(χ : P)‖ ≤ 1)
    (hχ : extensionSum U E hE χ = 1) : ∃ φ : U.K' →+* U.AA, (∀ δ ∈ E, ∀ g, δ (φ g) = φ g) ∧
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ g : U.K', ‖(φ g : P) - g‖ ≤ c * ‖(g : P)‖ := by
  classical
  haveI : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete U.big.sph
  haveI : CompleteSpace U.AA := U.aff.2.1.completeSpace_coe
  obtain ⟨c, hc0, hc1, hc⟩ := uniformizer_spec U (seriesExtensionField U E hE) (fun δ hδ => hm δ ((mem_extension U E hE).1 hδ))
  have hι0 : ∀ x, ‖completedResidueAlgebra U x‖ ≤ ‖x‖ := fun x => le_rfl
  obtain ⟨-, hdisp⟩ := hUU ↥U.K' (Fin j) U.u U.opb ↥U.AA (completedResidueAlgebra U) hι0
  obtain ⟨T, hT, -⟩ := hTay ↥U.K' (Fin j) U.u U.opb
  let z : Fin j → U.AA := fun m => extensionSum U E hE (χ * completedResidueAlgebra U (U.u m)) - completedResidueAlgebra U (U.u m)
  have hz : ∀ m, ‖z m‖ ≤ c := by
    intro m
    have e : z m = ∑ δ ∈ seriesExtensionField U E hE, δ χ * (δ (completedResidueAlgebra U (U.u m)) - completedResidueAlgebra U (U.u m)) := by
      calc z m = ∑ δ ∈ seriesExtensionField U E hE, δ χ * δ (completedResidueAlgebra U (U.u m)) -
            ∑ δ ∈ seriesExtensionField U E hE, δ χ * completedResidueAlgebra U (U.u m) := by
            simp only [z, extensionSum, map_mul]
            congr 1
            rw [← Finset.sum_mul]
            change _ = extensionSum U E hE χ * _
            rw [hχ, one_mul]
        _ = _ := by rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
    rw [e]
    refine norm_sum_le _ _ hc0 fun δ hδ => ?_
    change ‖((δ χ * (δ (completedResidueAlgebra U (U.u m)) - completedResidueAlgebra U (U.u m)) : U.AA) : P)‖ ≤ c
    push_cast
    rw [norm_mul, hiso δ ((mem_extension U E hE).1 hδ)]
    have h2 := (hc δ hδ (completedResidueAlgebra U (U.u m)) (U.u m).2).2
    calc ‖(χ : P)‖ * ‖((δ (completedResidueAlgebra U (U.u m)) : U.AA) : P) - ((completedResidueAlgebra U (U.u m) : U.AA) : P)‖
        ≤ 1 * (c * 1) := mul_le_mul hχ1 (h2.trans (mul_le_mul_of_nonneg_left (unit_le U m) hc0))
          (norm_nonneg _) zero_le_one
      _ = c := by ring
  obtain ⟨φ, hφu, hφc, -⟩ := hdisp inferInstance T hT z c hc0 hc1 hz
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := by
    intro x
    have e : φ x = completedResidueAlgebra U x + (φ x - completedResidueAlgebra U x) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    exact (hφc x).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  obtain ⟨huniq, -⟩ := hUU ↥U.K' (Fin j) U.u U.opb ↥U.AA φ hφle
  refine ⟨φ, fun δ hδ => ?_, c, hc0, hc1, fun g => hφc g⟩
  have hδE : δ ∈ seriesExtensionField U E hE := (mem_extension U E hE).2 hδ
  have key := huniq ((δ : U.AA →+* U.AA).comp φ) c hc1 (by
    intro x
    change ‖δ (φ x) - φ x‖ ≤ c * ‖x‖
    have e : δ (φ x) - φ x = δ (φ x - completedResidueAlgebra U x) + (δ (completedResidueAlgebra U x) - completedResidueAlgebra U x) + -(φ x - completedResidueAlgebra U x) := by
      rw [map_sub]; ring
    rw [e]
    have h1 : ‖δ (φ x - completedResidueAlgebra U x)‖ ≤ c * ‖x‖ := by
      change ‖((δ (φ x - completedResidueAlgebra U x) : U.AA) : P)‖ ≤ _
      rw [hiso δ hδ]; exact hφc x
    have h2 : ‖δ (completedResidueAlgebra U x) - completedResidueAlgebra U x‖ ≤ c * ‖x‖ := (hc δ hδE (completedResidueAlgebra U x) x.2).2
    have h3 : ‖-(φ x - completedResidueAlgebra U x)‖ ≤ c * ‖x‖ := by rw [norm_neg]; exact hφc x
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) (by
    intro m
    change δ (φ (U.u m)) = φ (U.u m)
    have : φ (U.u m) = extensionSum U E hE (χ * completedResidueAlgebra U (U.u m)) := by rw [hφu m]; simp [z]
    rw [this, seriesSum_inv U E hE hδ])
  intro g
  exact RingHom.congr_fun key g

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
