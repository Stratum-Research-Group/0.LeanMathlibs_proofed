import Desingularization.SemistableReduction.EquivariantFamilies.HenselianActionSubring
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {e : Desingularization.AbsorbingWords.RealHahnSeries κ} {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)}
  [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem exists_shiftAction_eq_mul_henselianFunction (hO : Desingularization.HenselianFunctions.HenselianFunctionOverconvergence.{u}) (hgp : ∃ s₀ : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ,
      Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer) s₀)
    (H : ShiftHypotheses Ch j r u) (he : e = 1 ∨ e = -1)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u))
    (f : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) (hf : f ≠ 0) :
    ∃ c : (valuationAdjoin K u).integer, valuationAdjoin K u c.1 = 1 ∧
      ∃ g : (ValuationIntegerPolynomialRing K u →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (maxIdealPolynomial K u) g (C c) ∧
        ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ),
          IsPointOverValuation (valuationAdjoin K u) P → (∀ i, ‖s i‖ ≤ 1) →
          shiftAction (C := Ch) (j := j) (r := r) P (e * s 0) f = P f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (valuationAdjoin K u).integer) s) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (mem_closure_henselianActionSubring H he htriv hstd hS f.2)
  rw [Subring.closure_eq] at hy hz
  have hz0 : z ≠ 0 := by
    rintro rfl; apply hf; apply Subtype.ext; rw [← hyz, div_zero]; rfl
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hf; apply Subtype.ext; rw [← hyz, zero_div]; rfl
  obtain ⟨hy1, gy, hgy, hgy'⟩ := exists_shiftAction_factor_of_actsThroughHenselianFunction hO hgp H he hy hy0
  obtain ⟨hz1, gz, hgz, hgz'⟩ := exists_shiftAction_factor_of_actsThroughHenselianFunction hO hgp H he hz hz0
  have hfyz : f = ⟨y, hy1⟩ / ⟨z, hz1⟩ := Subtype.ext (by rw [IntermediateField.coe_div]; exact hyz.symm)
  refine ⟨1, by simp, fun π => gy π * (gz π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hgy (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv (u := 1) hgz (by simp))
    rw [map_one]; simpa using this
  · rw [hfyz, map_div₀, map_div₀, hgy' P s hP (hs 0), hgz' P s hP (hs 0), div_eq_mul_inv, mul_inv,
      div_eq_mul_inv]
    ring

noncomputable def shiftHenselianPointAction (hO : Desingularization.HenselianFunctions.HenselianFunctionOverconvergence.{u}) (hgp : ∃ s₀ : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ,
      Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer) s₀)
    (H : ShiftHypotheses Ch j r u) (e : Desingularization.AbsorbingWords.RealHahnSeries κ) (he : e = 1 ∨ e = -1)
    (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1) (hstd : Ch.IsStandardEtale θ G)
    (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u)) : HenselianPointAction k (valuationAdjoin K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1 where
  act := fun P s => shiftAction (C := Ch) (j := j) (r := r) P (e * s 0)
  hf := fun f hf => by
    obtain ⟨c, hc, g, hg, hg'⟩ := exists_shiftAction_eq_mul_henselianFunction hO hgp H he htriv hstd hS f hf
    exact ⟨c, hc, g, hg, hg'⟩

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
