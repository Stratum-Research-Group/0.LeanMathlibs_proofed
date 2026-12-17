import Desingularization.LogResolution.IsometricExtensions.CompTranslateSubst
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem isPolydiscAutomorphism_eq_of_comp_eq_of_constantCoeff_eq {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hf : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β x) = β x) (hf' : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β x) = β x)
    (h0 : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) : δ = δ' := by
  have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => constantCoeff (δ m) := fun m => (hδ.1 m).2
  have hε0 : ∀ m, constantCoeff (δ m - C (constantCoeff (δ m))) = 0 := fun m => by simp
  have hε0' : ∀ m, constantCoeff (δ' m - C (constantCoeff (δ m))) = 0 := fun m => by
    simp [h0 m]
  have he : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ m - C (constantCoeff (δ m)))
      (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ' m - C (constantCoeff (δ m)))
      (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x)) := by
    intro x
    have e2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β x) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ' m - C (constantCoeff (δ m)))
        (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x)) := by
      rw [comp_eq_comp_translateSubst_constantCoeff hδ' (hb x)]; simp only [h0]
    rw [← comp_eq_comp_translateSubst_constantCoeff hδ (hb x), ← e2, hf x, hf' x]
  have hu := eq_of_comp_eq_of_det_linearCoeff_ne_zero hε0 hε0' (fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x))
    (det_linearCoeff_comp_translateSubst_ne_zero ha hb hj) he
  funext m
  have := congrFun hu m
  simpa only [sub_left_inj] using this

theorem exists_map_eq_of_isPolydiscAutomorphism_comp_map_eq {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (γ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hγ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism γ) (hfix : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (map i (β x)) = map i (β x))
    (a : Fin j → P) (ha : ∀ m, constantCoeff (γ m) = i (a m)) :
    ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, ∀ m, map i (δ m) = γ m := by
  have haD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => by rw [← hi, ← ha m]; exact (hγ.1 m).2
  have hε0 : ∀ m, constantCoeff (γ m - C (constantCoeff (γ m))) = 0 := fun m => by simp
  have hH : ∀ x, map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (γ m)) (map i (β x)) := by
    intro x
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le haD
    rw [← comp_map_eq_map_comp i hi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρ) hρ0 hρ1 (hb x)]
    congr 1; funext m
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, ha]
  have he : ∀ x J, coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => γ m - C (constantCoeff (γ m)))
      (map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x)))) ∈ i.range := by
    intro x J
    rw [hH x, ← comp_eq_comp_translateSubst_constantCoeff hγ (hasBoundedCoeffs_map i hi (hb x)), hfix x, coeff_map]
    exact RingHom.mem_range_self _ _
  have hd := coeff_mem_range_of_coeff_comp_map_mem_range i hε0 (fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x)) (det_linearCoeff_comp_translateSubst_ne_zero haD hb hj) he
  have hγr : ∀ m J, coeff J (γ m) ∈ i.range := fun m J => by
    have hc : coeff J (C (constantCoeff (γ m)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) ∈ i.range := by
      rw [coeff_C]; split_ifs
      · rw [ha m]; exact RingHom.mem_range_self _ _
      · exact zero_mem _
    have := add_mem (hd m J) hc
    rwa [← map_add, sub_add_cancel] at this
  choose c hc using hγr
  exact ⟨fun m => (fun J => c m J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), fun m => by ext J; exact hc m J⟩

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
