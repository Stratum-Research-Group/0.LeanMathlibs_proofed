import Desingularization.LogResolution.StableChartRefinement.EvalThroughSecondChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

abbrev secondChartAdjoin (X : ChartTower p K a FF ℓA) : Subalgebra k Ω := X.C₂.R ⊔ Algebra.adjoin k (Set.range a)

def secondChartAdjoinPoint (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) : secondChartAdjoin X →ₐ[k] Ω :=
  MonomialElements.pointOnAdjoin X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin (secondChartPoint Z π) (valuesAt Z π)

theorem secondChartAdjoinPoint_eq_eval₂ (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (g : secondChartAdjoin X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (hg : (g : Ω) = eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π g = eval₂ (secondChartPoint Z π : X.C₂.R →+* Ω) (valuesAt Z π) Pg :=
  MonomialElements.pointOnAdjoin_eq_eval₂ X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin (secondChartPoint Z π) (valuesAt Z π) g Pg hg

theorem secondChartAdjoinPoint_eq_apply_evalThroughSecondChart (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (g : secondChartAdjoin X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (hg : (g : Ω) = eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π g = π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π g Pg hg, map_evalThroughSecondChart]

theorem apply_evalThroughSecondChart_ne_zero [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) : π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ ≠ 0 := by
  have hu := nnnorm_evalThroughSecondChart_eq_one hB Z hGQ Pg h1
  have hw : normValuation Ω (evalThroughSecondChart Z Pg) = 1 := by rw [normValuation_apply]; exact hu
  have h0 : evalThroughSecondChart Z Pg ≠ 0 := by intro h; rw [h, nnnorm_zero] at hu; exact zero_ne_one hu
  exact map_ne_zero_of_inv_mem π _ (inv_mem_centerSubalgebra (evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg) hw) h0

theorem norm_apply_evalThroughSecondChart_eq_one [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) : ‖π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩‖ = 1 :=
  MonomialElements.norm_centerSubalgebra_point_eq_one (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) π (fun f => (hπ.1 f).1) _ (evalThroughSecondChart_mem_sup_adjoin Z Pg)
    (nnnorm_evalThroughSecondChart_eq_one hB Z hGQ Pg h1)

theorem secondChartAdjoinPoint_ne_zero [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (h : secondChartAdjoin X) (h1 : ‖(h : Ω)‖₊ = 1) : secondChartAdjoinPoint Z hGaussTupleAdjoin π h ≠ 0 := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin X.C₂.R a h.2
  rw [secondChartAdjoinPoint_eq_apply_evalThroughSecondChart Z hGaussTupleAdjoin π h Pg hPg]
  exact apply_evalThroughSecondChart_ne_zero hB Z hGQ π Pg (by rw [← hPg]; exact h1)

section
variable [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
  (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
  (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)

def extendedSecondChartPoint : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω :=
  Classical.choose (MonomialElements.exists_extend_to_centerSubalgebra (secondChartAdjoin X) (secondChartAdjoinPoint Z hGaussTupleAdjoin π) (secondChartAdjoinPoint_ne_zero hB Z hGaussTupleAdjoin hGQ π))

theorem extendedSecondChartPoint_inclusion (g : secondChartAdjoin X) :
    extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π (Subalgebra.inclusion (MonomialElements.le_centerSubalgebra (secondChartAdjoin X)) g) = secondChartAdjoinPoint Z hGaussTupleAdjoin π g :=
  Classical.choose_spec (MonomialElements.exists_extend_to_centerSubalgebra (secondChartAdjoin X) (secondChartAdjoinPoint Z hGaussTupleAdjoin π) (secondChartAdjoinPoint_ne_zero hB Z hGaussTupleAdjoin hGQ π)) g

theorem extendedSecondChartPoint_eq_secondChartAdjoinPoint (f : centerSubalgebraSupAdjoin X.C₂ a) (hf : (f : Ω) ∈ secondChartAdjoin X) :
    extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π f = secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨f, hf⟩ := by
  rw [← extendedSecondChartPoint_inclusion]; rfl

theorem norm_extendedSecondChartPoint_le_one_and_lt_one (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) : ∀ z : centerSubalgebraSupAdjoin X.C₂ a,
    ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π z‖ ≤ 1 ∧ (‖(z : Ω)‖ < 1 → ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π z‖ < 1) := by
  intro z
  obtain ⟨g, hg, h, hh, h1, hz⟩ := z.2
  have h1' : ‖h‖₊ = 1 := by rw [← normValuation_apply]; exact h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, nnnorm_zero] at h1'; exact zero_ne_one h1'
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin X.C₂.R a hg
  obtain ⟨Ph, hPh⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin X.C₂.R a hh
  have hgR : g ∈ centerSubalgebraSupAdjoin X.C₂ a := Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra _ hg
  have hhR : h ∈ centerSubalgebraSupAdjoin X.C₂ a := Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra _ hh
  have e : z * ⟨h, hhR⟩ = ⟨g, hgR⟩ := Subtype.ext (by
    show (z : Ω) * h = g; rw [hz, div_mul_cancel₀ _ h0])
  have vg : extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨g, hgR⟩ = π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ := by
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hg]; exact secondChartAdjoinPoint_eq_apply_evalThroughSecondChart Z hGaussTupleAdjoin π _ Pg hPg
  have vh : ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨h, hhR⟩‖ = 1 := by
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hh, secondChartAdjoinPoint_eq_apply_evalThroughSecondChart Z hGaussTupleAdjoin π _ Ph hPh]
    exact norm_apply_evalThroughSecondChart_eq_one hB Z hGQ π hπ Ph (by rw [← hPh]; exact h1')
  have key : ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π z‖ = ‖π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩‖ := by
    have := congrArg (fun w => ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π w‖) e
    simp only [map_mul, norm_mul, vh, mul_one] at this
    rw [this, vg]
  rw [key]
  refine ⟨(hπ.1 _).1, fun hlt => (hπ.1 _).2 ?_⟩
  apply norm_evalThroughSecondChart_lt_one Z hGaussTupleAdjoin Pg
  rw [← hPg]
  have : ‖g‖ = ‖(z : Ω)‖ := by
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, h1']; rfl
    rw [hz, norm_div, hn, div_one]
  rw [this]; exact hlt
end
