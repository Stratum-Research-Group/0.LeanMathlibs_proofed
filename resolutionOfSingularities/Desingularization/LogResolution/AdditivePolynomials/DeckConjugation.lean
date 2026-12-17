import Desingularization.LogResolution.AdditivePolynomials.DeckBaseChange
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}
  {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
  (hbl : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockNorm S hj a₀ c h)
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)

omit [CompleteSpace P] in
lemma norm_symm_apply_eq (hg : ∀ x, ‖g x‖ = ‖x‖) (x : P) : ‖g.symm x‖ = ‖x‖ := by
  rw [← hg, g.apply_symm_apply]

include hg hτ hσ hτσ in
lemma evalTsum_transport {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (σ i)) = fun i => g (x i) := by
  funext i
  rw [show transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) from rfl,
    ← evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hσ.1 i).1.hasBoundedCoeffs, hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

include hg hτ hσ hστ in
lemma transport_symm_evalTsum_eq {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) : transport g τ (fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i))) = y := by
  funext m
  rw [show transport g τ (fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i))) =
      fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)))) (τ m) from rfl]
  simp only [g.apply_symm_apply]
  rw [← evalTsum_comp hσ hy (hτ.1 m).1.hasBoundedCoeffs, hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

include hg hσ in
lemma inOpenUnitPolydisc_symm_evalTsum {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum y (σ i)) := fun i => by
  rw [norm_symm_apply_eq hg]; exact inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hσ hy i

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto hg hτ hβ hbl hσ hτσ hστ

theorem isDeckTransformation_conjugate {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hD : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D) (hDβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (baseMap S hj m) = baseMap S hj m)
    (hDs : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) :
    IsDeckTransformation S hj (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m))) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m))) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m)) ∧
    ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (D i)) (τ m)))) =
      transport g τ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m) := by
  set gd : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => map (g : P →+* P) (D i) with hgd
  have hgdA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism gd := isPolydiscAutomorphism_map (g : P →+* P) hg hD
  set C : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp gd (τ m)) with hC
  have hCA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism C := isPolydiscAutomorphism_comp hσ (isPolydiscAutomorphism_comp hgdA hτ)
  have key : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (C m)) = transport g τ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m) := by
    intro x hx; funext m
    rw [hC]; simp only
    rw [evalTsum_comp hσ (inOpenUnitPolydisc_transport hg hτ hx) (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.hasBoundedCoeffs), evalTsum_transport hg hτ hσ hτσ hx,
      evalTsum_comp hgdA (inOpenUnitPolydisc_comp hg hx) (hτ.1 m).1.hasBoundedCoeffs]
    rw [show transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (Desingularization.NonarchimedeanAnalysis.evalTsum x (D i))) (τ m) from rfl]
    congr 1; funext i
    rw [hgd]; exact evalTsum_map_of_hasBoundedCoeffs hg hx (hD.1 i).1.hasBoundedCoeffs
  have hCβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp C (baseMap S hj m) = baseMap S hj m := by
    intro m
    rw [hC, ← comp_comp_of_hasBoundedCoeffs hσ (isPolydiscAutomorphism_comp hgdA hτ) (hasBoundedCoeffs_baseMap m), ← comp_comp_of_hasBoundedCoeffs hgdA hτ (hasBoundedCoeffs_baseMap m), hβ,
      hgd, comp_map (g : P →+* P) hg hD (hasBoundedCoeffs_baseMap m), hDβ, ← hβ, comp_comp_of_hasBoundedCoeffs hσ hτ (hasBoundedCoeffs_baseMap m),
      funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  have hCs : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → SameBlock S hj y fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (C m) := by
    intro y hy
    have hx := inOpenUnitPolydisc_symm_evalTsum hg hσ hy
    have e := key _ hx
    rw [transport_symm_evalTsum_eq hg hτ hσ hστ hy] at e
    have := (sameBlock_transport_iff hg hτ hβ hbl hx (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hD hx)).1 (hDs _ hx)
    rw [transport_symm_evalTsum_eq hg hτ hσ hστ hy] at this
    rw [e]; exact this
  refine ⟨isDeckTransformation_of_sameBlock honto hCA hCβ hCs, fun m => ?_, key⟩
  rw [comp_comp_of_hasBoundedCoeffs hτ hσ (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.hasBoundedCoeffs), funext hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
