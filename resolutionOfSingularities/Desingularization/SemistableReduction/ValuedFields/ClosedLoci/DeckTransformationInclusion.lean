import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DeckTransformationSets
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P]

noncomputable def inclusion (G : GlobalFrame p j P) {Q : Type u} [NormedField Q] (ξ : G.E →+* Q) : P →+* Q :=
  (ξ.comp G.ψ).comp (algebraMap P G.O)

lemma norm_inclusion (G : GlobalFrame p j P) {Q : Type u} [NormedField Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (c : P) : ‖inclusion G ξ c‖ = ‖c‖ := by
  show ‖ξ (G.ψ (algebraMap P G.O c))‖ = ‖c‖
  rw [hξ, norm_psi_C]

theorem deckTransformation_symm [CompleteSpace P] [CharP P p] [PerfectRing P p] (hFZ : FiniteZeros.{u})
    (hP : LargeAction k P) (G : GlobalFrame p j P) (β : Fin j → G.O) (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : series j P)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ σ : Fin j → series j Q}
    (hτ : IsAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hσ : IsAutomorphism σ)
    (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, comparison σ (τ m) = X m)
    (hτσ : ∀ m, comparison τ (σ m) = X m)
    (hβ' : ∀ m, comparison τ (map ξ (G.taylor (G.ψ (β m)))) =
      map (g : Q →+* Q) (map (inclusion G ξ) (β m : series j P)))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {Δ : Set (Fin j → G.O)} (hΔ : IsDeckTransformationSet G β ρ Δ)
    (δ0 : Fin j → G.O) (hδ0 : δ0 ∈ Δ) :
    ∃ δ1 ∈ Δ, ∀ m, comparison τ (map ξ (taylorDerivation G δ0 m)) =
      comparison (fun a => map (g : Q →+* Q) (map (inclusion G ξ) (δ1 a : series j P))) (τ m) := by
  obtain ⟨hA0, hd0, hf0⟩ := (hΔ δ0).1 hδ0
  have hι := norm_inclusion G ξ hξ
  have hDd := map_taylorExpand_displacement G δ0 ξ hξ hd0
  obtain ⟨h1, h2, h3, h4⟩ := conj_deckTransformation hτ hτ0 hσ hσ0 hστ hτσ hρ0 hρ1
    (D := fun m => map ξ (taylorDerivation G δ0 m)) (fun m => (hDd m).1) (fun m => (hDd m).2)
  have hAγ : IsAdmissible ρ (conjugate τ σ fun m => map ξ (taylorDerivation G δ0 m)) := (isAutomorphism_of_displacement hρ1 h2 h3).2
  have hbβ : ∀ m, IsBounded (β m : series j P) := fun m => hasBoundedCoeffs_integers G (β m)
  have hbB : ∀ x, IsBounded (map (inclusion G ξ) (β x : series j P)) := fun x => isBounded_map _ hι (hbβ x)
  have hγfix : ∀ x, comparison (conjugate τ σ fun m => map ξ (taylorDerivation G δ0 m))
      (map (g : Q →+* Q) (map (inclusion G ξ) (β x : series j P))) =
      map (g : Q →+* Q) (map (inclusion G ξ) (β x : series j P)) := fun x => by
    rw [← hβ' x]
    exact h4 _ (isBounded_map ξ hξ (isBounded_taylor G _))
      (map_taylorExpand_of_invariant G δ0 ξ hξ hρ0 hρ1 (fun m => (hA0.1 m).1) hd0 (β x) (hf0 x))
  let gs : Q →+* Q := (g.symm : Q →+* Q)
  have hgs : ∀ y, ‖gs y‖ = ‖y‖ := fun y => by
    rw [← hg (gs y)]; simp [gs]
  have hgg : ∀ F : series j Q, map gs (map (g : Q →+* Q) F) = F := fun F => by
    ext I; simp [gs, coeff_map]
  have hgg' : ∀ F : series j Q, map (g : Q →+* Q) (map gs F) = F := fun F => by
    ext I; simp [gs, coeff_map]
  set γ := conjugate τ σ fun m => map ξ (taylorDerivation G δ0 m) with hγdef
  set D1 : Fin j → series j Q := fun m => map gs (γ m) with hD1def
  have hD1d : ∀ m, IsBounded (D1 m - X m) ∧ supNorm (D1 m - X m) ≤ ρ := fun m => by
    have e : D1 m - X m = map gs (γ m - X m) := by rw [map_sub, map_X]
    rw [e, supNorm_map gs hgs]; exact ⟨isBounded_map gs hgs (h2 m), h3 m⟩
  obtain ⟨hD1aut, hD1adm⟩ := isAutomorphism_of_displacement hρ1 (fun m => (hD1d m).1) (fun m => (hD1d m).2)
  have hD1fix : ∀ x, comparison D1 (map (inclusion G ξ) (β x : series j P)) = map (inclusion G ξ) (β x : series j P) :=
    fun x => by
      have := map_comp gs hgs hAγ hρ0 hρ1 (isBounded_map (g : Q →+* Q) hg (hbB x))
      rw [hγfix x, hgg] at this
      exact this.symm
  have hfib : (fun m => constantCoeff (D1 m)) ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => map (inclusion G ξ) (β m : series j P) := by
    refine ⟨fun m => (hD1aut.1 m).2, fun x => ?_⟩
    rw [← constantCoeff_comp hD1adm hρ0 hρ1 (hbB x), hD1fix x]
  rw [fiber_map hFZ hP hbβ hj Q (inclusion G ξ) hι] at hfib
  obtain ⟨a0, -, ha0⟩ := hfib
  obtain ⟨δr, hδr⟩ := deckTransformation_descends (inclusion G ξ) hι (fun m => (β m : series j P)) hbβ hj D1 hD1aut
    hD1fix a0 (fun m => by have := congrFun ha0 m; simpa using this.symm)
  have hδrb : ∀ m, IsBounded (δr m) := fun m => by
    obtain ⟨B, hB⟩ := hD1adm.isBounded m
    exact ⟨B, fun I => by rw [← hι, ← coeff_map, hδr]; exact hB I⟩
  have hδrd : ∀ m, IsBounded (δr m - X m) ∧ supNorm (δr m - X m) ≤ ρ := fun m => by
    have e : map (inclusion G ξ) (δr m - X m) = D1 m - X m := by rw [map_sub, map_X, hδr]
    refine ⟨hasBoundedCoeffs_sub (hδrb m) (hasBoundedCoeffs_X m), ?_⟩
    rw [← supNorm_map (inclusion G ξ) hι, e]; exact (hD1d m).2
  obtain ⟨hδraut, hδradm⟩ := isAutomorphism_of_displacement hρ1 (fun m => (hδrd m).1) (fun m => (hδrd m).2)
  let δ1 : Fin j → G.O := fun m => ⟨δr m, (G.O_eq _).2 (hδrb m)⟩
  have hmapinj : ∀ F F' : series j P, map (inclusion G ξ) F = map (inclusion G ξ) F' → F = F' := fun F F' h => by
    ext I; apply (inclusion G ξ).injective; rw [← coeff_map, ← coeff_map, h]
  refine ⟨δ1, (hΔ δ1).2 ⟨hδraut, fun m => (hδrd m).2, fun x => ?_⟩, fun m => ?_⟩
  · apply hmapinj
    show map (inclusion G ξ) (comparison δr (β x : series j P)) = map (inclusion G ξ) (β x : series j P)
    rw [map_comp (inclusion G ξ) hι hδradm hρ0 hρ1 (hbβ x)]
    have : (fun m => map (inclusion G ξ) (δr m)) = D1 := funext hδr
    rw [this, hD1fix x]
  · have : (fun a => map (g : Q →+* Q) (map (inclusion G ξ) (δ1 a : series j P))) = γ := by
      funext a
      show map (g : Q →+* Q) (map (inclusion G ξ) (δr a)) = γ a
      rw [hδr, hD1def, hgg']
    rw [this]
    exact (h1 m).symm

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
