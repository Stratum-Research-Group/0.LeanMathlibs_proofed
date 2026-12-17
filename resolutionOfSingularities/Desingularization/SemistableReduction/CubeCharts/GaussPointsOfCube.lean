import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.CubeChartProperties
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem seminormPoint_ext {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w; cases w'; cases hR; cases hv; rfl

theorem isRestriction_unique {i : K →ₐ[k] K'} {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsRestriction i u w)
    (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) (funext fun f => (h.2 f).trans (h'.2 f).symm)

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra k K) : Desingularization.LogRegularModels.Dominates a a := ⟨le_rfl, subset_rfl⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenter x) (hd : Desingularization.LogRegularModels.Dominates x y) :
    w.HasCenter y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hfx : f ∈ x := hd.1 hf
  refine ⟨(hw.2 f hfx).1, ?_⟩
  rw [(hw.2 f hfx).2]
  constructor
  · intro h hu; exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu; exact (hd.2 ⟨hf, h⟩).2 hu

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {S : Subalgebra k K'} {f : K} :
    Desingularization.LogRegularModels.IsUnitIn (S.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn S (i f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero i).2 h2, by simpa [map_inv₀] using h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show i f⁻¹ ∈ S
    rw [map_inv₀]; exact h3

theorem hasCenter_comap_of_isRestriction (i : K →ₐ[k] K') {w' : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hr : IsRestriction i w' w)
    {S : Subalgebra k K'} (hS : w'.HasCenter S) : w.HasCenter (S.comap i) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hS.1 hf
  · rw [hr.2 f, isUnitIn_comap_iff]
    exact hS.2 (i f) hf

theorem isUnitIn_of_toFun_eq_one {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {f : K} (hf : f ∈ R)
    (h1 : w.v f = 1) : Desingularization.LogRegularModels.IsUnitIn R f := by
  by_contra hn
  have := ((hc.2 f hf).2).2 hn
  linarith

theorem toFun_eq_one_of_isUnitIn {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenter R) {f : K} (hu : Desingularization.LogRegularModels.IsUnitIn R f) :
    w.v f = 1 := by
  have h1 := (hc.2 f hu.1).1
  have h2 : ¬ w.v f < 1 := fun h => ((hc.2 f hu.1).2).1 h hu
  linarith
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem cellRadius_mem_Ioo (hin : CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (γ : X.Γ) (b : ι) :
    Real.exp (-1) < X.r γ b ∧ X.r γ b < 1 :=
  hin.rng _ (X.cell γ).1 b

theorem idealNorm_uniformizerIdeal_eq_exp_neg_one (hin : CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hin.mem.2

theorem isGaussPoint_and_idealNorm_eq_exp_neg_one_of_isCube (hFL : CubeTorusBallProperties k) (hGC : CubeGaussPoints k) (hin : CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point}
    (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1)) (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    η₁ ∈ A₁.F.tube A₁.space ∧ IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ = Real.exp (-1) := by
  have hr : ∀ a : X.Γ × ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) a ≤ X.r a.1 a.2 ∧ X.r a.1 a.2 ≤ 1 := by
    intro a
    have := cellRadius_mem_Ioo hin X a.1 a.2
    rw [idealNorm_uniformizerIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨ht, hG, -⟩ := (hGC A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube).2 η η₁ _ hin.mem.1 hr hg
  refine ⟨ht, hG hin.isG, ?_⟩
  obtain ⟨w, -, hw, hn, -⟩ := (hFL.cubeProperties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube).2.2.2.2.2.2.1 η₁ ht
  rw [hn, isRestriction_unique hw hg.1, idealNorm_uniformizerIdeal_eq_exp_neg_one hin]
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
