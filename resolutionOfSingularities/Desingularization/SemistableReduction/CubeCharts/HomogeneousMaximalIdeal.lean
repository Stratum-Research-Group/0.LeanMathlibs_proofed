import Desingularization.SemistableReduction.CubeCharts.CellDecompositionProperties
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem weightPow_const_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  simp [radiusPow]

theorem preservesCoeffs_maximalIdeal_of_fixes {σ : Type} {τ : K → MvPowerSeries σ K} {w : Desingularization.LogRegularModels.SeminormPoint k K} {x : Subalgebra k K} (hcen : w.HasCenter x)
    (hfix : IsInvariantUnderUnitPolydisc w τ) (hk : PreservesCoeffs τ x) : PreservesCoeffs τ (Desingularization.LogRegularModels.nonUnits x) := by
  intro f hf d
  have hfx : f ∈ x := hf.1
  have hv : w.v f < 1 := ((hcen.2 f hfx).2).2 hf.2
  have hc : coeff d (τ f) ∈ x := hk f hfx d
  have hb := (hfix f (hcen.1 hfx)).2 d
  rw [weightPow_const_one, mul_one] at hb
  exact ⟨hc, ((hcen.2 _ hc).2).1 (lt_of_le_of_lt hb hv)⟩

theorem isUnitIn_of_eq_div {x : Subalgebra k K} {f a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn x a) (hb : Desingularization.LogRegularModels.IsUnitIn x b) (hf : f = a / b) : Desingularization.LogRegularModels.IsUnitIn x f := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  subst hf
  refine ⟨?_, div_ne_zero ha2 hb2, ?_⟩
  · rw [div_eq_mul_inv]
    exact x.mul_mem ha1 hb3
  · rw [inv_div, div_eq_mul_inv]
    exact x.mul_mem hb1 ha3

theorem maximalIdeal_eq_spanIn_homogeneous (hB : SubalgebraSpectrumProperties k) (hT : HasTorusPresentations k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p)
    {A x : Subalgebra k K} (hA : G.IsInvariant A) (hx : x ∈ Desingularization.LogRegularModels.spec A) (hkA : PreservesCoeffs p.τ A) (hkN : PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits x)) :
    Desingularization.LogRegularModels.nonUnits x = Desingularization.LogRegularModels.spanIn x {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits x ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} := by
  have hloc := hB.spec_iff.1 hx
  have hnon : Desingularization.LogRegularModels.spanIn x (Desingularization.LogRegularModels.nonUnits x) = Desingularization.LogRegularModels.nonUnits x := hB.nonU_add hloc.1
  have hAx : A ≤ x := hloc.2.1
  let I : Set K := {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits x}
  have hIsub : I ⊆ A := fun f hf => hf.1
  have hspan : Desingularization.LogRegularModels.spanIn A I = I := by
    ext f
    constructor
    · intro hf
      change f ∈ Submodule.span A I at hf
      induction hf using Submodule.span_induction with
      | mem g hg => exact hg
      | zero => exact ⟨A.zero_mem, x.zero_mem, fun h => h.2.1 rfl⟩
      | add g h _ _ hg hh =>
        refine ⟨A.add_mem hg.1 hh.1, ?_⟩
        rw [← hnon]
        exact Submodule.add_mem _ (Submodule.subset_span hg.2) (Submodule.subset_span hh.2)
      | smul a g _ hg =>
        refine ⟨A.mul_mem a.2 hg.1, ?_⟩
        rw [← hnon]
        have : ((⟨(a : K), hAx a.2⟩ : x) • g : K) ∈ Submodule.span x (Desingularization.LogRegularModels.nonUnits x) :=
          Submodule.smul_mem _ _ (Submodule.subset_span hg.2)
        exact this
    · intro hf
      exact Submodule.subset_span hf
  have hkI : PreservesCoeffs p.τ I := fun f hf d => ⟨hkA f hf.1 d, hkN f hf.2 d⟩
  have hhom := hT.hom_of_keeps hp hA hIsub hspan hkI
  have hH : {f ∈ I | Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} = {f | f ∈ A ∧ f ∈ Desingularization.LogRegularModels.nonUnits x ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f} :=
    Set.ext fun f => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  rw [hH] at hhom
  ext f
  constructor
  · intro hf
    obtain ⟨a, haA, b, hbA, hbU, rfl⟩ := hloc.2.2 f hf.1
    refine (hB.span_loc hloc.2).2 ⟨b, hbA, hbU, ?_⟩
    have hb0 : b ≠ 0 := hbU.2.1
    have hba : b * (a / b) = a := by field_simp
    rw [hba]
    have haI : a ∈ I := by
      refine ⟨haA, hAx haA, fun hau => hf.2 (isUnitIn_of_eq_div hau hbU rfl)⟩
    rw [hhom] at haI
    exact haI
  · intro hf
    rw [← hnon]
    exact Submodule.span_mono (by intro g hg; exact hg.2.1) hf

end Desingularization.SemistableReduction.CubeTranslations.HomogeneousCells
