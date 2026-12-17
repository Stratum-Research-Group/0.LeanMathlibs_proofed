import Desingularization.LogResolution.AdditivePolynomials.DeckConjugation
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

omit [CompleteSpace P] [IsUltrametricDist P] in
lemma map_map_symm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp [coeff_map]

omit [CompleteSpace P] [IsUltrametricDist P] in
lemma map_symm_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp [coeff_map]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto hg hτ hβ hbl hσ hτσ hστ

theorem isDeckTransformation_conjugate_symm {E : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hE : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism E) (hEβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (baseMap S hj m) = baseMap S hj m)
    (hEs : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (E m)) :
    IsDeckTransformation S hj (fun m => map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ m)))) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ i))))) (τ m) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (E m)) ∧
    ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ m))))) =
      fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (E m) := by
  have hgs := norm_symm_apply_eq hg
  set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ m) with hG
  have hGA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism G := isPolydiscAutomorphism_comp hE hσ
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m) with hF
  have hFA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism F := isPolydiscAutomorphism_comp hτ hGA
  set D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => map (g.symm : P →+* P) (F m) with hD
  have hDA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D := isPolydiscAutomorphism_map (g.symm : P →+* P) hgs hFA
  have hFτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp F (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (E m) := by
    intro m
    rw [hF, ← comp_comp_of_hasBoundedCoeffs hτ hGA (hτ.1 m).1.hasBoundedCoeffs, hG, ← comp_comp_of_hasBoundedCoeffs hE hσ (hτ.1 m).1.hasBoundedCoeffs, hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  have hgD : (fun i => map (g : P →+* P) (D i)) = F := funext fun i => map_map_symm _
  have hval : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) =
      fun i => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (E m)) (σ i)) := by
    intro x hx; funext i
    have e1 := evalTsum_map (g.symm : P →+* P) hgs (inOpenUnitPolydisc_comp hg hx) (hFA.1 i).1.hasBoundedCoeffs
    rw [hD]; simp only
    rw [show (fun m => (g.symm : P →+* P) (g (x m))) = x from funext fun m => by simp] at e1
    rw [e1]
    change g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (F i)) = g.symm _
    congr 1
    rw [hF]; simp only
    rw [evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hGA.1 i).1.hasBoundedCoeffs, hG]; simp only
    exact evalTsum_comp hE (inOpenUnitPolydisc_transport hg hτ hx) (hσ.1 i).1.hasBoundedCoeffs
  have hTransportEval : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → transport g τ (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (E m) := by
    intro x hx
    rw [hval x hx]; exact transport_symm_evalTsum_eq hg hτ hσ hστ (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hE (inOpenUnitPolydisc_transport hg hτ hx))
  have hDβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (baseMap S hj m) = baseMap S hj m := by
    intro m
    have e1 : baseMap S hj m = map (g.symm : P →+* P) (map (g : P →+* P) (baseMap S hj m)) := (map_symm_map _).symm
    conv_lhs => rw [e1]
    rw [hD, comp_map (g.symm : P →+* P) hgs hFA (hasBoundedCoeffs_map _ hg (hasBoundedCoeffs_baseMap m)), ← hβ,
      comp_comp_of_hasBoundedCoeffs hFA hτ (hasBoundedCoeffs_baseMap m), funext hFτ, ← comp_comp_of_hasBoundedCoeffs hτ hE (hasBoundedCoeffs_baseMap m), hEβ, hβ, map_symm_map]
  have hDs : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → SameBlock S hj x fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (D m) := by
    intro x hx
    rw [sameBlock_transport_iff hg hτ hβ hbl hx (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hDA hx), hTransportEval x hx]
    exact hEs _ (inOpenUnitPolydisc_transport hg hτ hx)
  refine ⟨isDeckTransformation_of_sameBlock honto hDA hDβ hDs, fun m => ?_, hTransportEval⟩
  rw [show (fun i => map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp E (σ i))))) = F from hgD]
  exact hFτ m

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
