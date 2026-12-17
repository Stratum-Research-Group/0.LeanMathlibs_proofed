import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BoundedSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InverseChangeOfVariables
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {n j : ℕ} {A B : Type u} [NormedField A] [NormedField B]

lemma map_up (hj : j ≤ n) (i : A →+* B) (f : MvPowerSeries (Fin j) A) :
    map i (chartLift hj f) = chartLift hj (map i f) := by
  unfold chartLift
  rw [map_subst (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]
  congr 1
  funext m
  rw [map_X]

lemma const_norm_map {m : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {f : series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (map i f) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact (map_ne_zero i).2 hf.1
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hf.2 I

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

theorem coords_eq [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TowerLayer L)
    (E' : FieldExtensionData k E.Q) (Q : K →ₐ[k] E'.Q) (a : Fin n → E'.Q) (ha : IsInDomain a)
    (hQ : ∀ h, Q h = evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h))) :
    IsInDomain (fun m => evalAt a (map (E'.i : E.Q →+* E'.Q) (centerCoeff Y m))) ∧
    ∀ h : Y.S.M, Q h = evalAt (fun m => evalAt a (map (E'.i : E.Q →+* E'.Q) (centerCoeff Y m)))
      (map (E'.i : E.Q →+* E'.Q) (Y.S.Φ h)) := by
  have : CompleteSpace E'.Q := completeSpace_of_sphericallyComplete E'.big.sph
  have hci : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map (E'.i : E.Q →+* E'.Q) (centerCoeff Y m)) ∧
      constantCoeff (map (E'.i : E.Q →+* E'.Q) (centerCoeff Y m)) = 0 := by
    intro m
    refine ⟨fun I => ?_, by rw [constantCoeff_map, constantCoeff_const, map_zero]⟩
    rw [coeff_map]
    show ‖E'.i _‖ ≤ 1
    rw [E'.iso]
    exact constantCoeff_mem_integers Y m I
  refine ⟨fun m => eval_mem_disk_of_integral (hci m).1 (hci m).2 ha, fun h => ?_⟩
  rw [hQ, phi_mem_preimage hroot Y h, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_const Y))]
  exact Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers.eval_subst hci (isBounded_subst_phi Y E' h) ha

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
