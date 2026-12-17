import Desingularization.SemistableReduction.StableCharts.HomogeneousDecomposition
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
universe u
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def boundaryParam (C : MonomialChart w K) : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩

def nonBoundaryParam (C : MonomialChart w K) : Fin C.c → C.R := fun j => ⟨C.y j, (C.y_mem j).1⟩

noncomputable def supNormBoundaryParam (C : MonomialChart w K) : ℝ≥0 := Finset.univ.sup fun i => w (C.x i)

theorem valuation_le_supNormBoundaryParam (C : MonomialChart w K) (i : Fin C.r) : w (C.x i) ≤ supNormBoundaryParam C :=
  Finset.le_sup (f := fun i => w (C.x i)) (Finset.mem_univ i)

theorem supNormBoundaryParam_lt_one (C : MonomialChart w K) : supNormBoundaryParam C < 1 :=
  (Finset.sup_lt_iff zero_lt_one).2 fun i _ => (C.x_mem i).2

theorem valuation_le_one (C : MonomialChart w K) (f : C.R) : w (f : Ω) ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf : (f : Ω) ∈ localizationSetAtCenter w B := by rw [← hR]; exact f.2
  obtain ⟨g, hg, h, -, h1, e⟩ := hf
  rw [e, map_div₀, h1, div_one]
  exact hB.2.1 g hg

theorem monomialCoordinates_ne_zero (C : MonomialChart w K) (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem valuation_apply_le_one_of_close (C : MonomialChart w K) (Q : C.R →ₐ[k] Ω) (hQ : ∀ f, w (Q f - f) < 1) (f : C.R) :
    w (Q f) ≤ 1 := by
  have : Q f = (Q f - f) + f := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le (hQ f).le (valuation_le_one C f))

theorem inUnitBall_val (C : MonomialChart w K) : InUnitBall w C.R C.x C.R.val := by
  refine ⟨fun f => by simp, fun i f _ => ?_⟩
  simp only [Subalgebra.coe_val, sub_self, map_zero]
  exact (Valuation.pos_iff w).2 (monomialCoordinates_ne_zero C i)

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
