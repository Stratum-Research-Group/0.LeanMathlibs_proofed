import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CellConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem radiusPow_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  simp [radiusPow]

theorem mapsCoeffsInto_nonunitsIn_of_hasCenter {σ : Type} {τ : K → MvPowerSeries σ K} {w : SeminormPoint vk K} {x : Subalgebra vk.integer K} (hcen : w.HasCenter x)
    (hfix : IsInvariantUnderUnitPolydisc w τ) (hk : MapsCoeffsInto τ x) : MapsCoeffsInto τ (nonunitsIn x) := by
  intro f hf d
  have hfx : f ∈ x := hf.1
  have hv : w.v f < 1 := ((hcen.2 f hfx).2).2 hf.2
  have hc : coeff d (τ f) ∈ x := hk f hfx d
  have hb := (hfix f (hcen.1 hfx)).2 d
  rw [radiusPow_one, mul_one] at hb
  exact ⟨hc, ((hcen.2 _ hc).2).1 (lt_of_le_of_lt hb hv)⟩

theorem isUnitIn_of_eq_div {x : Subalgebra vk.integer K} {f a b : K} (ha : IsUnitIn x a) (hb : IsUnitIn x b) (hf : f = a / b) : IsUnitIn x f := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  subst hf
  refine ⟨?_, div_ne_zero ha2 hb2, ?_⟩
  · rw [div_eq_mul_inv]; exact x.mul_mem ha1 hb3
  · rw [inv_div, div_eq_mul_inv]; exact x.mul_mem hb1 ha3

theorem nonunitsIn_eq_span_isHomogeneous (hB : SpecLocalizationProperties vk) (hT : TorusPresentationProperties vk) {j : ℕ} {G : TorusGrading vk K j} {p : LocalPresentation vk K} (hp : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G p)
    {A x : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) (hx : x ∈ spec A) (hkA : MapsCoeffsInto p.τ A) (hkN : MapsCoeffsInto p.τ (nonunitsIn x)) :
    nonunitsIn x = span x {f | f ∈ A ∧ f ∈ nonunitsIn x ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} := by
  have hloc := hB.spec_iff.1 hx
  have hnon : span x (nonunitsIn x) = nonunitsIn x := hB.nonU_add hloc.1
  have hAx : A ≤ x := hloc.2.1
  let I : Set K := {f | f ∈ A ∧ f ∈ nonunitsIn x}
  have hIsub : I ⊆ A := fun f hf => hf.1
  have hspan : span A I = I := by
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
        have : ((⟨(a : K), hAx a.2⟩ : x) • g : K) ∈ Submodule.span x (nonunitsIn x) :=
          Submodule.smul_mem _ _ (Submodule.subset_span hg.2)
        exact this
    · intro hf
      exact Submodule.subset_span hf
  have hkI : MapsCoeffsInto p.τ I := fun f hf d => ⟨hkA f hf.1 d, hkN f hf.2 d⟩
  have hhom := hT.hom_of_keeps hp hA hIsub hspan hkI
  have hH : {f ∈ I | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} = {f | f ∈ A ∧ f ∈ nonunitsIn x ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f} :=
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

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousNonunits
