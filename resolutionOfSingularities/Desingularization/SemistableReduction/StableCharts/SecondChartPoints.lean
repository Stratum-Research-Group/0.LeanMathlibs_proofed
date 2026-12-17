import Desingularization.SemistableReduction.StableCharts.SecondToFirstChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

abbrev secondChartAdjoinParams (X : ChartTowerData p K a FF ℓA) : Subalgebra k Ω := X.C₂.R ⊔ Algebra.adjoin k (Set.range a)

def secondChartAdjoinPoint (Z : LaterGaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) : secondChartAdjoinParams X →ₐ[k] Ω :=
  MonomialElements.pointOnAdjoin X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin (secondChartPoint Z π) (paramValues Z π)

theorem secondChartAdjoinPoint_eq_eval₂ (Z : LaterGaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (g : secondChartAdjoinParams X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (hg : (g : Ω) = eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π g = eval₂ (secondChartPoint Z π : X.C₂.R →+* Ω) (paramValues Z π) Pg :=
  MonomialElements.pointOnAdjoin_eq_eval₂ X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin (secondChartPoint Z π) (paramValues Z π) g Pg hg

theorem secondChartAdjoinPoint_eq_apply_evalPolyViaQ (Z : LaterGaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (g : secondChartAdjoinParams X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (hg : (g : Ω) = eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π g = π ⟨evalPolyViaQ Z Pg, evalPolyViaQ_mem_productChartRing Z Pg⟩ := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π g Pg hg, apply_evalPolyViaQ_eq_eval₂]

theorem apply_evalPolyViaQ_ne_zero [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) : π ⟨evalPolyViaQ Z Pg, evalPolyViaQ_mem_productChartRing Z Pg⟩ ≠ 0 := by
  have hu := nnnorm_evalPolyViaQ_eq_one hB Z hGQ Pg h1
  have hw : normValuation Ω (evalPolyViaQ Z Pg) = 1 := by rw [normValuation_apply]; exact hu
  have h0 : evalPolyViaQ Z Pg ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at hu
    exact zero_ne_one hu
  exact apply_ne_zero_of_inv_mem π _ (inv_mem_localizationAtCenterSubalgebra (evalPolyViaQ_mem_productChartRing Z Pg) hw) h0

theorem norm_apply_evalPolyViaQ_eq_one [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) : ‖π ⟨evalPolyViaQ Z Pg, evalPolyViaQ_mem_productChartRing Z Pg⟩‖ = 1 :=
  MonomialElements.norm_apply_centerSubalgebra_eq_one (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) π (fun f => (hπ.1 f).1) _ (evalPolyViaQ_mem_sup_adjoin Z Pg)
    (nnnorm_evalPolyViaQ_eq_one hB Z hGQ Pg h1)

theorem secondChartAdjoinPoint_ne_zero [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (h : secondChartAdjoinParams X) (h1 : ‖(h : Ω)‖₊ = 1) : secondChartAdjoinPoint Z hGaussTupleAdjoin π h ≠ 0 := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eq_eval₂_of_mem_sup_adjoin X.C₂.R a h.2
  rw [secondChartAdjoinPoint_eq_apply_evalPolyViaQ Z hGaussTupleAdjoin π h Pg hPg]
  exact apply_evalPolyViaQ_ne_zero hB Z hGQ π Pg (by rw [← hPg]; exact h1)

section
variable [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
  (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
  (π : productChartRing Z.R₁ a →ₐ[k] Ω)

def secondChartLocPoint : productChartRing X.C₂ a →ₐ[k] Ω :=
  Classical.choose (MonomialElements.exists_extend_of_map_ne_zero_of_nnnorm_eq_one (secondChartAdjoinParams X) (secondChartAdjoinPoint Z hGaussTupleAdjoin π) (secondChartAdjoinPoint_ne_zero hB Z hGaussTupleAdjoin hGQ π))

theorem secondChartLocPoint_inclusion (g : secondChartAdjoinParams X) :
    secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π (Subalgebra.inclusion (MonomialElements.le_centerSubalgebra (secondChartAdjoinParams X)) g) = secondChartAdjoinPoint Z hGaussTupleAdjoin π g :=
  Classical.choose_spec (MonomialElements.exists_extend_of_map_ne_zero_of_nnnorm_eq_one (secondChartAdjoinParams X) (secondChartAdjoinPoint Z hGaussTupleAdjoin π) (secondChartAdjoinPoint_ne_zero hB Z hGaussTupleAdjoin hGQ π)) g

theorem secondChartLocPoint_eq_secondChartAdjoinPoint (f : productChartRing X.C₂ a) (hf : (f : Ω) ∈ secondChartAdjoinParams X) :
    secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π f = secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨f, hf⟩ := by
  rw [← secondChartLocPoint_inclusion]; rfl

theorem norm_secondChartLocPoint_le_one_and_lt (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) : ∀ z : productChartRing X.C₂ a,
    ‖secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π z‖ ≤ 1 ∧ (‖(z : Ω)‖ < 1 → ‖secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π z‖ < 1) := by
  intro z
  obtain ⟨g, hg, h, hh, h1, hz⟩ := z.2
  have h1' : ‖h‖₊ = 1 := by rw [← normValuation_apply]; exact h1
  have h0 : h ≠ 0 := by
    intro h0
    rw [h0, nnnorm_zero] at h1'
    exact zero_ne_one h1'
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eq_eval₂_of_mem_sup_adjoin X.C₂.R a hg
  obtain ⟨Ph, hPh⟩ := MonomialElements.exists_eq_eval₂_of_mem_sup_adjoin X.C₂.R a hh
  have hgR : g ∈ productChartRing X.C₂ a := Desingularization.SemistableReduction.LocalMonomialization.le_localizationAtCenterSubalgebra _ hg
  have hhR : h ∈ productChartRing X.C₂ a := Desingularization.SemistableReduction.LocalMonomialization.le_localizationAtCenterSubalgebra _ hh
  have e : z * ⟨h, hhR⟩ = ⟨g, hgR⟩ := Subtype.ext (by
    show (z : Ω) * h = g; rw [hz, div_mul_cancel₀ _ h0])
  have vg : secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π ⟨g, hgR⟩ = π ⟨evalPolyViaQ Z Pg, evalPolyViaQ_mem_productChartRing Z Pg⟩ := by
    rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hg]; exact secondChartAdjoinPoint_eq_apply_evalPolyViaQ Z hGaussTupleAdjoin π _ Pg hPg
  have vh : ‖secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π ⟨h, hhR⟩‖ = 1 := by
    rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hh, secondChartAdjoinPoint_eq_apply_evalPolyViaQ Z hGaussTupleAdjoin π _ Ph hPh]
    exact norm_apply_evalPolyViaQ_eq_one hB Z hGQ π hπ Ph (by rw [← hPh]; exact h1')
  have key : ‖secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π z‖ = ‖π ⟨evalPolyViaQ Z Pg, evalPolyViaQ_mem_productChartRing Z Pg⟩‖ := by
    have := congrArg (fun w => ‖secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π w‖) e
    simp only [map_mul, norm_mul, vh, mul_one] at this
    rw [this, vg]
  rw [key]
  refine ⟨(hπ.1 _).1, fun hlt => (hπ.1 _).2 ?_⟩
  apply norm_evalPolyViaQ_lt_one Z hGaussTupleAdjoin Pg
  rw [← hPg]
  have : ‖g‖ = ‖(z : Ω)‖ := by
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, h1']; rfl
    rw [hz, norm_div, hn, div_one]
  rw [this]; exact hlt
end
