import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.VisibleMovement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isExtensionFixing_apply_eq_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'}
    {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ K'} (h : IsExtensionFixing i v τ τ') (f : K) :
    τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isDeformationMap_scaling_variable (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
    [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') (hind : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (a : ι) :
    ∃ θ : PowerSeriesHom vk K' Unit, IsDeformationMap θ ∧ (∀ f, θ (i f) = C (i f)) ∧
      ∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b) := by
  let ψ : K →ₐ[k] MvPowerSeries Unit K' :=
    ((Algebra.ofId K' (MvPowerSeries Unit K')).restrictScalars k).comp i
  have hψ : ∀ f, ψ f = C (i f) := fun f => rfl
  obtain ⟨θ, hθm, hθi, hθv⟩ := hPowerSeriesExtension.ext i v ψ
    (fun b => if b = a then C (v b) * (1 + X ()) else C (v b)) hind hgen
    (fun f => by rw [hψ, constantCoeff_C]) (fun b => by split_ifs <;> simp)
  refine ⟨θ, hθm, ?_, hθv⟩
  intro f
  rw [hθi, hψ]

theorem scalesByUnit_div (hSA : CoeffSpanProperties vk) {K : Type u} [Field K] [Algebra k K] {σ : Type} {S : Subalgebra vk.integer K}
    {τ : PowerSeriesHom vk K σ} {a b : K} (ha : ScalesByUnit (S : Set K) τ a) (hb : ScalesByUnit (S : Set K) τ b) (hb0 : b ≠ 0) :
    ScalesByUnit (S : Set K) τ (a / b) := by
  rw [div_eq_mul_inv]
  exact scalesByUnit_mul ha (scalesByUnit_inv hSA hb0 hb)

theorem rescaleBy_one {K : Type u} [Field K] {σ : Type} (τ : K → MvPowerSeries σ K) : rescaleBy (fun _ => (1 : K)) τ = τ := by
  funext f
  show rescale (fun _ => (1 : K)) (τ f) = τ f
  ext d
  rw [coeff_rescale_const]
  simp

theorem movesVisibly_rescaleBy_of_axis {K : Type u} [Field K] [Algebra k K] {σ : Type} {q : K → MvPowerSeries σ K}
    {α : K → MvPowerSeries Unit K} (l : σ)
    (hcoef : ∀ f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α f))
    {R : Subalgebra vk.integer K} {M : Set K} {v : K} (h : MovesVisibly R M (rescaleBy (fun _ => v) α)) : MovesVisibly R M (rescaleBy (fun _ => v) q) := by
  obtain ⟨d, hd, hc⟩ := h
  have hdd : d = Finsupp.single () (d ()) := by
    refine Finsupp.ext fun t => ?_
    cases t
    simp
  have ha : d () ≠ 0 := by
    intro h0
    apply hd
    rw [hdd, h0, Finsupp.single_zero]
  have key : ∀ f, coeff (Finsupp.single l (d ())) (rescaleBy (fun _ => v) q f) = coeff d (rescaleBy (fun _ => v) α f) := by
    intro f
    simp only [rescaleBy]
    rw [coeff_rescale_const, coeff_rescale_const, hcoef f (d ()), hdd]
    simp
  refine ⟨Finsupp.single l (d ()), Finsupp.single_ne_zero.2 ha, ?_⟩
  rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
  · exact Or.inl ⟨f, hf, by rw [key]; exact hu⟩
  · exact Or.inr ⟨m, hm, by rw [key]; exact hu⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
