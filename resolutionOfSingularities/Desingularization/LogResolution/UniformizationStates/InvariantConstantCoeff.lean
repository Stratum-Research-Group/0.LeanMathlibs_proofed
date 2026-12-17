import Desingularization.LogResolution.UniformizationStates.RecenteringJacobian
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma evalTsum_constantCoeff_eq_of_comp_eq_self {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ)
    (hdeck : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (δ l)) (β m) = constantCoeff (β m) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp hδ (hβ m), hdeck]

theorem eq_of_constantCoeff_eq_of_comp_eq_self (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {δ₁ δ₂ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (h₁ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ₁) (h₂ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ₂)
    (hc : ∀ m, constantCoeff (δ₁ m) = constantCoeff (δ₂ m))
    (hd₁ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (β m) = β m) (hd₂ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₂ (β m) = β m) : δ₁ = δ₂ := by
  set c : Fin j → F := fun l => constantCoeff (δ₁ l) with hcdef
  have hcD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c := fun m => (h₁ m).2
  have hfib := evalTsum_constantCoeff_eq_of_comp_eq_self hβ h₁ hd₁
  obtain ⟨κ, s, hκ, hs0, -, hinv⟩ := exists_inverse_recenterSubConstantCoeff_of_mem_fiber hN hon hβ hJ hcD hfib
  funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_add_subst_subConstantCoeff_of_comp_eq_self hβ hcD hfib hκ hs0 hinv h₁ (fun _ => rfl) hd₁ m,
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_add_subst_subConstantCoeff_of_comp_eq_self hβ hcD hfib hκ hs0 hinv h₂ (fun l => (hc l).symm) hd₂ m]

end

section
variable {j : ℕ} {F F' : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F'] (i : F →+* F') (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma map_translateSubst (c : Fin j → F) (m : Fin j) : map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c m) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun l => i (c l)) m := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

lemma map_subConstantCoeff (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) (m : Fin j) : map i (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff β m) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff (fun l => map i (β l)) m := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff, constantCoeff_map]

lemma map_recenterSubConstantCoeff {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (m : Fin j) :
    map i (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff (fun l => map i (β l)) (fun l => i (c l)) m := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff, map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.map_comp i hi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_translateSubst hc) (hβ m), map_C, constantCoeff_map]
  congr 2; funext l; exact map_translateSubst i hi c l

theorem exists_map_eq_of_comp_map_eq_self (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (hfib : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (β m) = constantCoeff (β m))
    {δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F'} (hδ' : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ') (hδc : ∀ m, constantCoeff (δ' m) = i (c m))
    (hd' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (map i (β m)) = map i (β m)) :
    ∃ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne D ∧ (∀ m, map i (D m) = δ' m) ∧
      (∀ m, constantCoeff (D m) = c m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (β m) = β m := by
  obtain ⟨κ, s, hκ, hs0, hinv2, hinv⟩ := exists_inverse_recenterSubConstantCoeff_of_mem_fiber hN hon hβ hJ hc hfib
  set D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F := fun m => C (c m) + subst (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff β a) (s m) with hDdef
  have hh := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasSubst_C_mul_subConstantCoeff hβ hc hfib hκ hs0
  have hf := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasSubst_C_mul_recenterSubConstantCoeff hβ hc hfib hκ hs0
  have hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β m)) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
  have hc' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => i (c l) := fun m => by rw [hi]; exact hc m
  have hfib' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i (c l)) (map i (β m)) = constantCoeff (map i (β m)) :=
    fun m => by rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_map i hi hc (hβ m), hfib, constantCoeff_map]
  have hκ' : i κ ≠ 0 := by rw [← norm_ne_zero_iff, hi, norm_ne_zero_iff]; exact hκ
  have hs0' : ∀ m, constantCoeff (map i (s m)) = 0 := fun m => by
    rw [constantCoeff_map, hs0, map_zero]
  have hinv' : ∀ m, subst (fun a => C (i κ) * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff (fun l => map i (β l)) (fun l => i (c l)) a)
      (map i (s m)) = X m := fun m => by
    have := congrArg (MvPowerSeries.map i) (hinv m)
    rw [map_subst hf] at this
    simpa [map_recenterSubConstantCoeff i hi hβ hc] using this
  have hmapD : ∀ m, map i (D m) = δ' m := fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_add_subst_subConstantCoeff_of_comp_eq_self hβ' hc' hfib' hκ' hs0' hinv' hδ' hδc hd' m, hDdef]
    simp only [map_add, map_C]
    rw [map_subst hh]
    simp [map_subConstantCoeff i hi]
  have hD0 : ∀ m, constantCoeff (subst (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff β a) (s m)) = 0 := fun m =>
    constantCoeff_subst_eq_zero hh (fun a => by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_subConstantCoeff, mul_zero]) (hs0 m)
  have hDc : ∀ m, constantCoeff (D m) = c m := fun m => by simp [hDdef, hD0 m]
  have hDi : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne D := fun m => ⟨fun I => by
      have h := (hδ' m).1 I
      rw [← hmapD m, coeff_map, hi] at h; exact h,
    by rw [hDc]; exact hc m⟩
  exact ⟨D, hDi, hmapD, hDc, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.comp_subst_subConstantCoeff_eq_self hβ hc hfib hκ hs0 hinv2 hDi⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
