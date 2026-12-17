import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LinearFormRecentering
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem deckTransformation_unique {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (β : Fin j → series j P) (hb : ∀ m, IsBounded (β m)) (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (δ δ' : Fin j → series j P)
    (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ') (hf : ∀ x, comparison δ (β x) = β x) (hf' : ∀ x, comparison δ' (β x) = β x)
    (h0 : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) : δ = δ' := by
  have ha : IsInDomain fun m => constantCoeff (δ m) := fun m => (hδ.1 m).2
  have hε0 : ∀ m, constantCoeff (δ m - C (constantCoeff (δ m))) = 0 := fun m => by simp
  have hε0' : ∀ m, constantCoeff (δ' m - C (constantCoeff (δ m))) = 0 := fun m => by
    simp [h0 m]
  have he : ∀ x, comparison (fun m => δ m - C (constantCoeff (δ m)))
      (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun m => constantCoeff (δ m)) (β x)) =
      comparison (fun m => δ' m - C (constantCoeff (δ m)))
      (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun m => constantCoeff (δ m)) (β x)) := by
    intro x
    have e2 : comparison δ' (β x) = comparison (fun m => δ' m - C (constantCoeff (δ m)))
        (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun m => constantCoeff (δ m)) (β x)) := by
      rw [linearForm_recenter hδ' (hb x)]; simp only [h0]
    rw [← linearForm_recenter hδ (hb x), ← e2, hf x, hf' x]
  have hu := linearForm_unique hε0 hε0' (fun x => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun m => constantCoeff (δ m)) (β x))
    (det_linearForm_ne_zero ha hb hj) he
  funext m
  have := congrFun hu m
  simpa only [sub_left_inj] using this

theorem deckTransformation_descends {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (β : Fin j → series j P) (hb : ∀ m, IsBounded (β m)) (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    (γ : Fin j → series j Q) (hγ : IsAutomorphism γ) (hfix : ∀ x, comparison γ (map i (β x)) = map i (β x))
    (a : Fin j → P) (ha : ∀ m, constantCoeff (γ m) = i (a m)) :
    ∃ δ : Fin j → series j P, ∀ m, map i (δ m) = γ m := by
  have haD : IsInDomain a := fun m => by rw [← hi, ← ha m]; exact (hγ.1 m).2
  have hε0 : ∀ m, constantCoeff (γ m - C (constantCoeff (γ m))) = 0 := fun m => by simp
  have hH : ∀ x, map i (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (β x)) =
      comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun m => constantCoeff (γ m)) (map i (β x)) := by
    intro x
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius haD
    rw [← linearForm_comp_map i hi (isAdmissible_recenter hρ1.le hρ) hρ0 hρ1 (hb x)]
    congr 1; funext m
    simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, ha]
  have he : ∀ x J, coeff J (comparison (fun m => γ m - C (constantCoeff (γ m)))
      (map i (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (β x)))) ∈ i.range := by
    intro x J
    rw [hH x, ← linearForm_recenter hγ (isBounded_map i hi (hb x)), hfix x, coeff_map]
    exact RingHom.mem_range_self _ _
  have hd := linearForm_descent i hε0 (fun x => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) (β x)) (det_linearForm_ne_zero haD hb hj) he
  have hγr : ∀ m J, coeff J (γ m) ∈ i.range := fun m J => by
    have hc : coeff J (C (constantCoeff (γ m)) : series j Q) ∈ i.range := by
      rw [coeff_C]; split_ifs
      · rw [ha m]; exact RingHom.mem_range_self _ _
      · exact zero_mem _
    have := add_mem (hd m J) hc
    rwa [← map_add, sub_add_cancel] at this
  choose c hc using hγr
  exact ⟨fun m => (fun J => c m J : series j P), fun m => by ext J; exact hc m J⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
