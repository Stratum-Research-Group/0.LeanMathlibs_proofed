import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.HomogeneousComponentMap
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem trdeg_finite_of_isAffineChart {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (hA : GlobalPresentations.IsAffineChart A) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  have hfg : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  have h1 : Algebra.trdeg k A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  haveI : Algebra.IsAlgebraic A K := ⟨fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 1) h
      simp at this
      exact hb0 (by simpa using congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show b * (a / b) - a = 0
      field_simp; ring⟩
  have h2 := trdeg_add_eq k A (A := K)
  rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h2
  rw [← h2]; exact h1

theorem coe_adjoin_component_zero {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) :
    ((IntermediateField.adjoin k (G.pc 0 : Set K) : IntermediateField k K) : Set K) = G.pc 0 := by
  let L : IntermediateField k K :=
    { carrier := G.pc 0
      mul_mem' := fun {a b} ha hb => by simpa using G.mul 0 0 a b ha hb
      one_mem' := G.one
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
      inv_mem' := fun a ha => by simpa using G.inv 0 a ha }
  apply le_antisymm
  · have : IntermediateField.adjoin k (G.pc 0 : Set K) ≤ L :=
      IntermediateField.adjoin_le_iff.2 (fun x hx => hx)
    exact this
  · exact IntermediateField.subset_adjoin _ _

theorem trdeg_adjoin_component_zero_le_effectiveDim {A₀ A₁ : BallAppending.LocalizedFrame k} {ι : Type} [Fintype ι] [DecidableEq ι] {i₁ : A₀.K →ₐ[k] A₁.K} {v : ι → A₁.K}
    (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1)) :
    Algebra.trdeg k (IntermediateField.adjoin k (A₁.F.G.pc 0 : Set A₁.K)) ≤ (A₀.effectiveDim : Cardinal) := by
  obtain ⟨σ₁, hw⟩ := h1.wt
  have hv : ∀ a, v a ≠ 0 := fun a => h1.indep.ne_zero a
  rw [trdeg_adjoin_component_zero_eq_effectiveDimension A₀.F.G A₁.F.G σ₁ i₁ v hv ⟨h1.indep, h1.gen⟩ hw, LocalizedFrame.effectiveDim, TorusGrading.effectiveDimension]
  obtain ⟨s, -, ⟨A, hA⟩, hch, -⟩ := A₀.F.var.1
  have hK := trdeg_finite_of_isAffineChart A (hch A hA)
  have hle : Algebra.trdeg k (IntermediateField.adjoin k (A₀.F.G.pc 0 : Set A₀.K)) ≤ Algebra.trdeg k A₀.K :=
    trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective
  rw [Cardinal.cast_toNat_of_lt_aleph0 (lt_of_le_of_lt hle hK)]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
