import Desingularization.LogResolution.IsometricExtensions.DeckSet
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P]

noncomputable def baseRingHom (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] (ξ : G.E →+* Q) : P →+* Q :=
  (ξ.comp G.ψ).comp (algebraMap P G.O)

lemma norm_baseRingHom (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (c : P) : ‖baseRingHom G ξ c‖ = ‖c‖ := by
  show ‖ξ (G.ψ (algebraMap P G.O c))‖ = ‖c‖
  rw [hξ, norm_embedding_algebraMap]

theorem exists_mem_deckSet_comp_taylorSubConstTuple_eq [CompleteSpace P] [CharP P p] [PerfectRing P p] (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m)
    (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m)))) =
      map (g : Q →+* Q) (map (baseRingHom G ξ) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {Δ : Set (Fin j → G.O)} (hΔ : IsDeckSet G β ρ Δ)
    (δ0 : Fin j → G.O) (hδ0 : δ0 ∈ Δ) :
    ∃ δ1 ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (taylorSubConstTuple G δ0 m)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g : Q →+* Q) (map (baseRingHom G ξ) (δ1 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) (τ m) := by
  obtain ⟨hA0, hd0, hf0⟩ := (hΔ δ0).1 hδ0
  have hι := norm_baseRingHom G ξ hξ
  have hDd := map_taylorSubConstTuple_sub_X_supNorm_le G δ0 ξ hξ hd0
  obtain ⟨h1, h2, h3, h4⟩ := conjugate_comp_eq_and_supNorm_sub_X_le hτ hτ0 hσ hσ0 hστ hτσ hρ0 hρ1
    (D := fun m => map ξ (taylorSubConstTuple G δ0 m)) (fun m => (hDd m).1) (fun m => (hDd m).2)
  have hAγ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (conjugate τ σ fun m => map ξ (taylorSubConstTuple G δ0 m)) := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 h2 h3).2
  have hbβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => hasBoundedCoeffs_boundedSubalgebra G (β m)
  have hbB : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun x => hasBoundedCoeffs_map _ hι (hbβ x)
  have hγfix : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ fun m => map ξ (taylorSubConstTuple G δ0 m))
      (map (g : Q →+* Q) (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
      map (g : Q →+* Q) (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun x => by
    rw [← hβ' x]
    exact h4 _ (hasBoundedCoeffs_map ξ hξ (hasBoundedCoeffs_taylor G _))
      (comp_map_taylorSubConstTuple_map_taylor_eq G δ0 ξ hξ hρ0 hρ1 (fun m => (hA0.1 m).1) hd0 (β x) (hf0 x))
  let gs : Q →+* Q := (g.symm : Q →+* Q)
  have hgs : ∀ y, ‖gs y‖ = ‖y‖ := fun y => by
    rw [← hg (gs y)]; simp [gs]
  have hgg : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map gs (map (g : Q →+* Q) F) = F := fun F => by
    ext I; simp [gs, coeff_map]
  have hgg' : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map (g : Q →+* Q) (map gs F) = F := fun F => by
    ext I; simp [gs, coeff_map]
  set γ := conjugate τ σ fun m => map ξ (taylorSubConstTuple G δ0 m) with hγdef
  set D1 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map gs (γ m) with hD1def
  have hD1d : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D1 m - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (D1 m - X m) ≤ ρ := fun m => by
    have e : D1 m - X m = map gs (γ m - X m) := by rw [map_sub, map_X]
    rw [e, supNorm_map gs hgs]; exact ⟨hasBoundedCoeffs_map gs hgs (h2 m), h3 m⟩
  obtain ⟨hD1aut, hD1adm⟩ := isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => (hD1d m).1) (fun m => (hD1d m).2)
  have hD1fix : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D1 (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    fun x => by
      have := map_comp gs hgs hAγ hρ0 hρ1 (hasBoundedCoeffs_map (g : Q →+* Q) hg (hbB x))
      rw [hγfix x, hgg] at this
      exact this.symm
  have hfib : (fun m => constantCoeff (D1 m)) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => map (baseRingHom G ξ) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    refine ⟨fun m => (hD1aut.1 m).2, fun x => ?_⟩
    rw [← constantCoeff_comp hD1adm hρ0 hρ1 (hbB x), hD1fix x]
  rw [fiberThroughOrigin_map hFZ hP hbβ hj Q (baseRingHom G ξ) hι] at hfib
  obtain ⟨a0, -, ha0⟩ := hfib
  obtain ⟨δr, hδr⟩ := exists_map_eq_of_isPolydiscAutomorphism_comp_map_eq (baseRingHom G ξ) hι (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) hbβ hj D1 hD1aut
    hD1fix a0 (fun m => by have := congrFun ha0 m; simpa using this.symm)
  have hδrb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δr m) := fun m => by
    obtain ⟨B, hB⟩ := hD1adm.hasBoundedCoeffs m
    exact ⟨B, fun I => by rw [← hι, ← coeff_map, hδr]; exact hB I⟩
  have hδrd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δr m - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δr m - X m) ≤ ρ := fun m => by
    have e : map (baseRingHom G ξ) (δr m - X m) = D1 m - X m := by rw [map_sub, map_X, hδr]
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδrb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), ?_⟩
    rw [← supNorm_map (baseRingHom G ξ) hι, e]; exact (hD1d m).2
  obtain ⟨hδraut, hδradm⟩ := isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => (hδrd m).1) (fun m => (hδrd m).2)
  let δ1 : Fin j → G.O := fun m => ⟨δr m, (G.O_eq _).2 (hδrb m)⟩
  have hmapinj : ∀ F F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (baseRingHom G ξ) F = map (baseRingHom G ξ) F' → F = F' := fun F F' h => by
    ext I; apply (baseRingHom G ξ).injective; rw [← coeff_map, ← coeff_map, h]
  refine ⟨δ1, (hΔ δ1).2 ⟨hδraut, fun m => (hδrd m).2, fun x => ?_⟩, fun m => ?_⟩
  · apply hmapinj
    show map (baseRingHom G ξ) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δr (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [map_comp (baseRingHom G ξ) hι hδradm hρ0 hρ1 (hbβ x)]
    have : (fun m => map (baseRingHom G ξ) (δr m)) = D1 := funext hδr
    rw [this, hD1fix x]
  · have : (fun a => map (g : Q →+* Q) (map (baseRingHom G ξ) (δ1 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) = γ := by
      funext a
      show map (g : Q →+* Q) (map (baseRingHom G ξ) (δr a)) = γ a
      rw [hδr, hD1def, hgg']
    rw [this]
    exact (h1 m).symm

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
