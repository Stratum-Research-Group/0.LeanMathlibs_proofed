import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorComposition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DeckTransformationConjugation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorPartner
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def taylorDerivation (G : GlobalFrame p j P) (δ : Fin j → G.O) : Fin j → series j G.E :=
  fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))

lemma taylorExpand_sub_X (G : GlobalFrame p j P) (δ : Fin j → G.O) (m : Fin j) :
    taylorDerivation G δ m - X m = G.taylor (G.ψ (δ m - G.u m)) := by
  rw [taylorDerivation, map_sub, map_sub, G.taylor_unit]; ring

lemma norm_fiberMap_sub (G : GlobalFrame p j P) (δ : Fin j → G.O) (m : Fin j) :
    ‖G.ψ (δ m - G.u m)‖ = supNorm ((δ m : series j P) - X m) := by
  rw [G.iso]
  congr 1
  rw [Subalgebra.coe_sub, G.u_eq]

lemma taylorExpand_displacement (G : GlobalFrame p j P) (δ : Fin j → G.O) {ρ : ℝ}
    (hdisp : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) (m : Fin j) :
    IsBounded (taylorDerivation G δ m - X m) ∧ supNorm (taylorDerivation G δ m - X m) ≤ ρ := by
  rw [taylorExpand_sub_X]
  have h := norm_fiberMap_sub G δ m
  refine ⟨isBounded_taylor G _, supNorm_le ((supNorm_nonneg _).trans (hdisp m)) fun I => ?_⟩
  exact (G.taylor_le _ I).trans (h ▸ hdisp m)

lemma taylorExpand_of_invariant [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P) (δ : Fin j → G.O)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m : series j P))
    (hdisp : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) (f : G.O)
    (hf : comparison (fun m => (δ m : series j P)) (f : series j P) = f) :
    comparison (taylorDerivation G δ) (G.taylor (G.ψ f)) = G.taylor (G.ψ f) :=
  taylor_comp G δ hρ0 hρ1 hint hdisp f f hf.symm

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma map_taylorExpand (G : GlobalFrame p j P) (δ : Fin j → G.O) (ξ : G.E →+* Q) (m : Fin j) :
    map ξ (taylorDerivation G δ m) = map ξ (G.taylor (G.ψ (δ m))) - C (ξ (G.ψ (G.u m))) := by
  rw [taylorDerivation, map_sub, map_C]

lemma map_taylorExpand_displacement (G : GlobalFrame p j P) (δ : Fin j → G.O) (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    {ρ : ℝ} (hdisp : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) (m : Fin j) :
    IsBounded (map ξ (taylorDerivation G δ m) - X m) ∧ supNorm (map ξ (taylorDerivation G δ m) - X m) ≤ ρ := by
  have e : map ξ (taylorDerivation G δ m) - X m = map ξ (taylorDerivation G δ m - X m) := by rw [map_sub, map_X]
  rw [e, supNorm_map ξ hξ]
  exact ⟨isBounded_map ξ hξ (taylorExpand_displacement G δ hdisp m).1, (taylorExpand_displacement G δ hdisp m).2⟩

lemma map_taylorExpand_of_invariant [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P)
    (δ : Fin j → G.O) (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hint : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m : series j P))
    (hdisp : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) (f : G.O)
    (hf : comparison (fun m => (δ m : series j P)) (f : series j P) = f) :
    comparison (fun m => map ξ (taylorDerivation G δ m)) (map ξ (G.taylor (G.ψ f))) = map ξ (G.taylor (G.ψ f)) := by
  have hA : IsAdmissible ρ (taylorDerivation G δ) :=
    (isAutomorphism_of_displacement hρ1 (fun m => (taylorExpand_displacement G δ hdisp m).1) fun m => (taylorExpand_displacement G δ hdisp m).2).2
  rw [← map_comp ξ hξ hA hρ0 hρ1 (isBounded_taylor G _), taylorExpand_of_invariant G δ hρ0 hρ1 hint hdisp f hf]

lemma fiberMap_injective (G : GlobalFrame p j P) {a b : G.O} (h : G.ψ a = G.ψ b) : a = b := by
  have h1 : ‖G.ψ (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [G.iso] at h1
  have hb : IsBounded ((a - b : G.O) : series j P) := (G.O_eq _).mp (a - b).2
  have := eq_zero_of_supNorm_eq_zero hb h1
  exact sub_eq_zero.1 (Subtype.ext (by simpa using this))

lemma taylorExpand_injective (G : GlobalFrame p j P) (ξ : G.E →+* Q) {δ δ' : Fin j → G.O}
    (h : ∀ m, map ξ (taylorDerivation G δ m) = map ξ (taylorDerivation G δ' m)) : δ = δ' := by
  funext m
  have h1 := congrArg constantCoeff (h m)
  simp only [constantCoeff_map, taylorDerivation, map_sub, G.taylor_coeff, constantCoeff_C, sub_left_inj] at h1
  exact fiberMap_injective G (ξ.injective h1)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
