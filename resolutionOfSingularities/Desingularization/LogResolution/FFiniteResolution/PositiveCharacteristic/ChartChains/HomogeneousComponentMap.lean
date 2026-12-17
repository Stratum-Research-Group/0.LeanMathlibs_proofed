import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.HasCoeffsInPreservation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isLocalizationOf_mono {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K} (h : IsLocalizationOf A R) (hAB : A ≤ B)
    (hBR : B ≤ R) : IsLocalizationOf B R :=
  ⟨hBR, fun x hx => by
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 x hx
    exact ⟨a, hAB ha, b, hAB hb, hu, rfl⟩⟩

theorem prod_pow_ite_fst_eq {Γ ι : Type} [Fintype Γ] [Fintype ι] [DecidableEq Γ] {K : Type u} [Field K]
    (v : Γ × ι → K) (γ : Γ) (e : ι → ℤ) :
    ∏ x : Γ × ι, v x ^ (if x.1 = γ then e x.2 else 0) = ∏ b, v (γ, b) ^ e b := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single γ]
  · simp
  · intro γ' _ h
    simp [h]
  · simp

theorem isHomogeneous_map_of_mem_component {A₀ Ac A₁ : BallAppending.LocalizedFrame k} {ι Γ : Type} [Fintype ι] [Fintype Γ] [DecidableEq ι] [DecidableEq Γ]
    {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {i₁ : A₀.K →ₐ[k] A₁.K} {v : Γ × ι → A₁.K}
    (hc : IsCube A₀ Ac ic μ (fun _ => 1)) (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1)) (κ : Ac.K →ₐ[k] A₁.K) (γ : Γ)
    (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (γ, b)) :
    ∀ y l, y ∈ Ac.F.G.pc l → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (κ y) := by
  intro y l hy
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, map_zero]; exact zero_mem _⟩
  obtain ⟨σc, hwc⟩ := hc.wt
  have hμ : ∀ b, μ b ≠ 0 := fun b => hc.indep.ne_zero b
  obtain ⟨l', e, g, hg, rfl, -⟩ := exists_eq_mul_monomial_of_mem_component A₀.F.G Ac.F.G σc ic μ hμ ⟨hc.indep, hc.gen⟩ hwc hy hy0
  obtain ⟨σ₁, hw₁⟩ := h1.wt
  have := hw₁ l' (fun x => if x.1 = γ then e x.2 else 0) g hg
  have e1 : κ (ic g * monomial μ e) = i₁ g * ∏ a, v a ^ (if a.1 = γ then e a.2 else 0) := by
    rw [map_mul, hκ1, prod_pow_ite_fst_eq]
    congr 1
    simp only [monomial, map_prod, map_zpow₀, hκ2]
  rw [e1]
  exact ⟨_, this⟩

theorem preserves_adjoin_image_union_range (hA : PowerSeriesMapProperties k) (hGrad : GradedSubalgebraProperties k) (hBase : SubalgebraSpecProperties k) (hKeep : PreservationProperties k) {Kc K' : Type u} [Field Kc]
    [Algebra k Kc] [Field K'] [Algebra k K'] {jc j₁ : ℕ} {σ : Type} (Gc : TorusGrading k Kc jc) (G₁ : TorusGrading k K' j₁)
    (κ : Kc →ₐ[k] K') (hκhom : ∀ y l, y ∈ Gc.pc l → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G₁ (κ y)) (t : PowerSeriesHom k K' σ) (hmove : IsConstantCoeffSection t)
    (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G₁ f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') t f) (Ac Rc : Subalgebra k Kc) (hAc : Gc.IsGradedSubalgebra Ac)
    (hRc : Rc ∈ spec Ac) {ιv : Type} (v : ιv → K') (hv : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G₁ (v a)) :
    Preserves t (Algebra.adjoin k (κ '' (Rc : Set Kc) ∪ Set.range v)) := by
  set E := Algebra.adjoin k (κ '' (Rc : Set Kc) ∪ Set.range v)
  have hloc := (hBase.spec_iff.1 hRc).2
  have hκE : ∀ y ∈ Rc, κ y ∈ E := fun y hy => Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
  have hAcE : ∀ a ∈ Ac, HasCoeffsIn (E : Set K') (t (κ a)) := by
    intro a ha
    obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hAc ha
    rw [map_sum, map_sum]
    exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_isUnitMultiple_bot (hκE _ (hloc.1 (hc l).2))
      (hsc _ (hκhom _ _ (hc l).1))
  refine hKeep.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) t fun f hf => ?_
  rcases hf with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc.2 y hy
    have hb0 : b ≠ 0 := hu.2.1
    have hU : IsUnitIn E (constantCoeff (t (κ b))) := by
      rw [hmove]
      refine ⟨hκE _ (hloc.1 hb), by simpa using hb0, ?_⟩
      rw [← map_inv₀]
      exact hκE _ hu.2.2
    refine hasCoeffsIn_of_mul_eq hA (hAcE a ha) (hAcE b hb) hU ?_
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hb0]
  · exact hasCoeffsIn_apply_of_isUnitMultiple_bot (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)) (hsc _ (hv a))
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
