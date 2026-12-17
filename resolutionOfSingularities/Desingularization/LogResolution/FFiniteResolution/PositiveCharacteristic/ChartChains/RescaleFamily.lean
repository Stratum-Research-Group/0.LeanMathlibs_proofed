import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.SeminormUnits
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isExtensionFixing_apply_eq_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'}
    {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ K'} (h : IsExtensionFixing i v τ τ') (f : K) :
    τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isConstantCoeffSection_mul_one_add_X (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
    [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') (hind : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (a : ι) :
    ∃ θ : PowerSeriesHom k K' Unit, IsConstantCoeffSection θ ∧ (∀ f, θ (i f) = C (i f)) ∧
      ∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit K' :=
    (((Algebra.ofId K' (MvPowerSeries Unit K')).restrictScalars k).comp i).restrictScalars (⊥ : Subfield k)
  have hψ : ∀ f, ψ f = C (i f) := fun f => rfl
  obtain ⟨θ, hθm, hθi, hθv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun b => if b = a then C (v b) * (1 + X ()) else C (v b)) hind hgen
    (fun f => by rw [hψ, constantCoeff_C]) (fun b => by split_ifs <;> simp)
  exact ⟨θ, hθm, fun f => by rw [hθi, hψ], hθv⟩

theorem isUnitMultiple_div (hSA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {S : Subalgebra k K}
    {τ : PowerSeriesHom k K σ} {a b : K} (ha : IsUnitMultiple (S : Set K) τ a) (hb : IsUnitMultiple (S : Set K) τ b) (hb0 : b ≠ 0) :
    IsUnitMultiple (S : Set K) τ (a / b) := by
  rw [div_eq_mul_inv]
  exact isUnitMultiple_mul ha (isUnitMultiple_inv hSA hb0 hb)

theorem rescaleFamily_one {K : Type u} [Field K] {σ : Type} (τ : K → MvPowerSeries σ K) : rescaleFamily (fun _ => (1 : K)) τ = τ := by
  funext f
  show rescale (fun _ => (1 : K)) (τ f) = τ f
  ext d
  rw [coeff_rescale_const]
  simp

theorem movesVisibly_rescaleFamily_of_axis {K : Type u} [Field K] [Algebra k K] {σ : Type} {q : K → MvPowerSeries σ K}
    {α : K → MvPowerSeries Unit K} (l : σ)
    (hcoef : ∀ f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α f))
    {R : Subalgebra k K} {M : Set K} {v : K} (h : MovesVisibly R M (rescaleFamily (fun _ => v) α)) : MovesVisibly R M (rescaleFamily (fun _ => v) q) := by
  obtain ⟨d, hd, hc⟩ := h
  have hdd : d = Finsupp.single () (d ()) := by
    refine Finsupp.ext fun t => ?_
    cases t
    simp
  have ha : d () ≠ 0 := by
    intro h0
    apply hd
    rw [hdd, h0, Finsupp.single_zero]
  have key : ∀ f, coeff (Finsupp.single l (d ())) (rescaleFamily (fun _ => v) q f) = coeff d (rescaleFamily (fun _ => v) α f) := by
    intro f
    simp only [rescaleFamily]
    rw [coeff_rescale_const, coeff_rescale_const, hcoef f (d ()), hdd]
    simp
  refine ⟨Finsupp.single l (d ()), Finsupp.single_ne_zero.2 ha, ?_⟩
  rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
  · exact Or.inl ⟨f, hf, by rw [key]; exact hu⟩
  · exact Or.inr ⟨m, hm, by rw [key]; exact hu⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
