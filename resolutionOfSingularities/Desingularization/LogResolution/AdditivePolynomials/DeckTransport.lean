import Desingularization.LogResolution.AdditivePolynomials.SeriesMapIsometry
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

noncomputable def transport (g : P ≃ₐ[k] P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : Fin j → P) : Fin j → P :=
  fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m)

variable {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
  (hbl : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockNorm S hj a₀ c h)
include hg

omit [CompleteSpace P] in
lemma inOpenUnitPolydisc_comp {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (x i) := by
  intro m
  rw [hg]
  exact hx m

include hτ in
lemma inOpenUnitPolydisc_transport {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (transport g τ x) :=
  inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ (inOpenUnitPolydisc_comp hg hx)

lemma evalTsum_map_of_hasBoundedCoeffs {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (map (g : P →+* P) f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum x f) :=
  evalTsum_map (g : P →+* P) hg hx hf

include hτ hβ in
lemma evalTsum_transport_baseMap {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (transport g τ x) (baseMap S hj m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum x (baseMap S hj m)) := by
  have e : transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) := rfl
  rw [e, ← evalTsum_comp hτ (inOpenUnitPolydisc_comp hg hx) (hasBoundedCoeffs_baseMap m), hβ m,
    evalTsum_map_of_hasBoundedCoeffs hg hx (hasBoundedCoeffs_baseMap m)]

include hτ hβ hbl in
lemma sameBlock_transport_iff {x y : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    SameBlock S hj x y ↔ SameBlock S hj (transport g τ x) (transport g τ y) := by
  have hgs : ∀ c : P, g (g.symm c) = c := fun c => g.apply_symm_apply c
  constructor
  · rintro ⟨⟨-, -, hp⟩, hb⟩
    refine ⟨⟨inOpenUnitPolydisc_transport hg hτ hx, inOpenUnitPolydisc_transport hg hτ hy, fun m => ?_⟩, fun r c h => ?_⟩
    · rw [evalTsum_transport_baseMap hg hτ hβ hx, evalTsum_transport_baseMap hg hτ hβ hy, hp]
    · have e1 := hbl x hx r (fun s => g.symm (c s)) h
      have e2 := hbl y hy r (fun s => g.symm (c s)) h
      simp only [hgs] at e1 e2
      have ex : transport g τ x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (x i)) (τ m) := rfl
      have ey : transport g τ y = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (y i)) (τ m) := rfl
      rw [ex, ey, e1, e2, hb]
  · rintro ⟨⟨-, -, hp⟩, hb⟩
    refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
    · have := hp m
      rw [evalTsum_transport_baseMap hg hτ hβ hx, evalTsum_transport_baseMap hg hτ hβ hy] at this
      exact g.injective this
    · have e1 := hbl x hx r c h
      have e2 := hbl y hy r c h
      rw [← e1, ← e2]
      exact hb r _ h

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
