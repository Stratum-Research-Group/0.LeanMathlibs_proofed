import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.SeminormPointUnits
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem extendsFixing_apply_eq_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι σ : Type} {i : K →ₐ[k] K'}
    {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ K'} (h : ExtendsFixing i v τ τ') (f : K) :
    τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isDeformation_mul_one_add_X (hDeformationExtensionProperties : DeformationExtensionProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}
    [DecidableEq ι] (i : K →ₐ[k] K') (v : ι → K') (hind : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (a : ι) :
    ∃ θ : SeriesAlgHom k K' Unit, IsDeformation θ ∧ (∀ f, θ (i f) = C (i f)) ∧
      ∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b) := by
  let ψ : K →ₐ[k] MvPowerSeries Unit K' :=
    ((Algebra.ofId K' (MvPowerSeries Unit K')).restrictScalars k).comp i
  have hψ : ∀ f, ψ f = C (i f) := fun f => rfl
  obtain ⟨θ, hθm, hθi, hθv⟩ := hDeformationExtensionProperties.ext i v ψ (fun b => if b = a then C (v b) * (1 + X ()) else C (v b)) hind hgen
    (fun f => by rw [hψ, constantCoeff_C]) (fun b => by split_ifs <;> simp)
  exact ⟨θ, hθm, fun f => by rw [hθi, hψ], hθv⟩

theorem mapsToUnitMultiple_div (hSA : CoeffSpanProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {S : Subalgebra k K}
    {τ : SeriesAlgHom k K σ} {a b : K} (ha : MapsToUnitMultiple (S : Set K) τ a) (hb : MapsToUnitMultiple (S : Set K) τ b) (hb0 : b ≠ 0) :
    MapsToUnitMultiple (S : Set K) τ (a / b) := by
  rw [div_eq_mul_inv]
  exact mapsToUnitMultiple_mul ha (mapsToUnitMultiple_inv hSA hb0 hb)

theorem rescaleSeries_one {K : Type u} [Field K] {σ : Type} (τ : K → MvPowerSeries σ K) : rescaleSeries (fun _ => (1 : K)) τ = τ := by
  funext f
  show rescale (fun _ => (1 : K)) (τ f) = τ f
  ext d
  rw [coeff_rescale_const]
  simp

theorem movesVisibly_rescaleSeries_of_axis {K : Type u} [Field K] [Algebra k K] {σ : Type} {q : K → MvPowerSeries σ K}
    {α : K → MvPowerSeries Unit K} (l : σ)
    (hcoef : ∀ f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α f))
    {R : Subalgebra k K} {M : Set K} {v : K} (h : MovesVisibly R M (rescaleSeries (fun _ => v) α)) : MovesVisibly R M (rescaleSeries (fun _ => v) q) := by
  obtain ⟨d, hd, hc⟩ := h
  have hdd : d = Finsupp.single () (d ()) := by
    refine Finsupp.ext fun t => ?_
    cases t
    simp
  have ha : d () ≠ 0 := by
    intro h0
    apply hd
    rw [hdd, h0, Finsupp.single_zero]
  have key : ∀ f, coeff (Finsupp.single l (d ())) (rescaleSeries (fun _ => v) q f) = coeff d (rescaleSeries (fun _ => v) α f) := by
    intro f
    simp only [rescaleSeries]
    rw [coeff_rescale_const, coeff_rescale_const, hcoef f (d ()), hdd]
    simp
  refine ⟨Finsupp.single l (d ()), Finsupp.single_ne_zero.2 ha, ?_⟩
  rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
  · exact Or.inl ⟨f, hf, by rw [key]; exact hu⟩
  · exact Or.inr ⟨m, hm, by rw [key]; exact hu⟩

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
