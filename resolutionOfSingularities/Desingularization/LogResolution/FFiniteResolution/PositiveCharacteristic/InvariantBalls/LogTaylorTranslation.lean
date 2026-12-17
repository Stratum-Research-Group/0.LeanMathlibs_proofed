import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialsAtLogBlowupPoint
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem mem_tube_and_hasCenter_of_mem_tube_singleton (A : LocalizedFrame k) {W : IdealSheaf k A.K} {x : Subalgebra k A.K} (hx : x ∈ normalizedBlowup A.space W) {w : A.Point}
    (hw : w ∈ A.F.tube {x}) : w ∈ A.F.tube A.space ∧ w.HasCenterOn x := by
  obtain ⟨hwR, hw1, R, hR, hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR
  subst hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hx
  exact ⟨⟨hwR, hw1, R₀, hR₀, hasCenter_of_dominates hc hd⟩, hc⟩

theorem forall_coeff_le_idealNorm_iff_ballSup_le (hC : OrderCalculus k) (A : LocalizedFrame k) {t W : IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {y : Subalgebra k A.K} (hy : IsCenterOnBlowup A.F t w y) (c : LogCoordinates y (A.boundaryIdeal y))
    (τ : PowerSeriesHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsConstantCoeffSection τ) (hT : IsLogTaylorTranslation c 1 τ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ((∀ f ∈ pullback A.space W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
      ballSup A.F t W r w ≤ A.idealNorm W w) := by
  have hTay := (hC.taylor A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  constructor
  · intro h
    obtain ⟨f, hf, d, hfd⟩ := hTay.2
    rw [← hfd]
    exact h f hf d
  · intro h f hf d
    exact (hTay.1 f hf d).trans h

theorem exists_isLogTaylorTranslation (hL : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {y : Subalgebra k K}
    (hy : IsPoint y) (c : LogCoordinates y (π y)) :
    ∃ τ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ ∧ IsLogTaylorTranslation c 1 τ := by
  obtain ⟨τ, h0, hT, -⟩ := (hL.taylorPt K π y hy c).1 1
  exact ⟨τ, h0, hT⟩

theorem apply_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {x : Subalgebra k K} (hc : w.HasCenterOn x) {u : K}
    (hu : IsUnitIn x u) : w.v u = 1 := by
  have h1 := (hc.2 u hu.1).1
  by_contra hne
  exact ((hc.2 u hu.1).2.1 (lt_of_le_of_ne h1 hne)) hu

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormConstantOnBallIff
