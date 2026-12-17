import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.WeightedPolynomials
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

namespace WeightDecomposition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension

variable {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY]
  (ib : Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY) (Rb : Subalgebra kb Kb) {j : ℕ}
  (Gb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading kb Kb j) (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY j) (wβ : Fin N1 → Fin j → ℤ)

def DecomposesAsWeightZeroAdd (P : MvPolynomial (Fin N1) Rb) : Prop :=
  ∃ F, HasWeight Rb Gb wβ 0 F ∧ ∃ R ∈ (⨆ l, ⨆ (_ : l ≠ 0), G.pc l), coeffMapEval ib β Rb P = coeffMapEval ib β Rb F + R

theorem hasWeightDecomposition_add {P Q : MvPolynomial (Fin N1) Rb} (hP : DecomposesAsWeightZeroAdd ib β Rb Gb G wβ P) (hQ : DecomposesAsWeightZeroAdd ib β Rb Gb G wβ Q) :
    DecomposesAsWeightZeroAdd ib β Rb Gb G wβ (P + Q) := by
  obtain ⟨F₁, hF₁, R₁, hR₁, e₁⟩ := hP
  obtain ⟨F₂, hF₂, R₂, hR₂, e₂⟩ := hQ
  refine ⟨F₁ + F₂, isWeighted_add Rb Gb wβ hF₁ hF₂, R₁ + R₂, Submodule.add_mem _ hR₁ hR₂, ?_⟩
  rw [map_add, map_add, e₁, e₂]
  ring

theorem hasWeightDecomposition (hι : ∀ w f, f ∈ Gb.pc w → ib f ∈ G.pc w) (hβ : ∀ b, β b ∈ G.pc (wβ b)) (hinv : Gb.IsHomogeneous Rb)
    (P : MvPolynomial (Fin N1) Rb) : DecomposesAsWeightZeroAdd ib β Rb Gb G wβ P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨y, hy, hC⟩ : ∃ y : Rb, (y : Kb) = (c : Kb) ∧ DecomposesAsWeightZeroAdd ib β Rb Gb G wβ (MvPolynomial.monomial d y) := by
      refine Submodule.iSup_induction (motive := fun x =>
        ∃ y : Rb, (y : Kb) = x ∧ DecomposesAsWeightZeroAdd ib β Rb Gb G wβ (MvPolynomial.monomial d y)) _
        (hinv ((Subalgebra.mem_toSubmodule Rb).2 c.2)) ?_ ?_ ?_
      · intro l x hx
        obtain ⟨hxl, hxR⟩ := Submodule.mem_inf.1 hx
        refine ⟨⟨x, hxR⟩, rfl, ?_⟩
        by_cases hl : l + ∑ b, d b • wβ b = 0
        · refine ⟨MvPolynomial.monomial d ⟨x, hxR⟩, ?_, 0, Submodule.zero_mem _, by rw [add_zero]⟩
          rw [isWeighted_iff]
          intro d'
          rw [MvPolynomial.coeff_monomial]
          split_ifs with h
          · subst h
            rw [zero_sub, ← eq_neg_of_add_eq_zero_left hl]
            exact hxl
          · exact (Gb.pc _).zero_mem
        · refine ⟨0, isWeighted_zero Rb Gb wβ 0, _, ?_, by rw [map_zero, zero_add]⟩
          exact Submodule.mem_iSup_of_mem (l + ∑ b, d b • wβ b)
            (Submodule.mem_iSup_of_mem hl (aeval_monomial_mem_piece ib β Rb Gb G wβ hι hβ d ⟨x, hxR⟩ hxl))
      · exact ⟨0, rfl, 0, isWeighted_zero Rb Gb wβ 0, 0, Submodule.zero_mem _, by simp⟩
      · rintro x y ⟨x', hx', hx''⟩ ⟨y', hy', hy''⟩
        refine ⟨x' + y', by rw [Subalgebra.coe_add, hx', hy'], ?_⟩
        rw [map_add]
        exact hasWeightDecomposition_add ib β Rb Gb G wβ hx'' hy''
    have : y = c := Subtype.ext hy
    subst this
    exact hC
  | add p q hp hq => exact hasWeightDecomposition_add ib β Rb Gb G wβ hp hq

theorem exists_isWeighted_zero_aeval_eq (hι : ∀ w f, f ∈ Gb.pc w → ib f ∈ G.pc w) (hβ : ∀ b, β b ∈ G.pc (wβ b)) (hinv : Gb.IsHomogeneous Rb)
    (P : MvPolynomial (Fin N1) Rb) (hP : coeffMapEval ib β Rb P ∈ G.pc 0) :
    ∃ F, HasWeight Rb Gb wβ 0 F ∧ coeffMapEval ib β Rb F = coeffMapEval ib β Rb P := by
  obtain ⟨F, hF, R, hR, e⟩ := hasWeightDecomposition ib β Rb Gb G wβ hι hβ hinv P
  have hF0 := aeval_mem_piece_of_isWeighted ib β Rb Gb G wβ hι hβ hF
  have hR0 : R ∈ G.pc 0 := by
    have : R = coeffMapEval ib β Rb P - coeffMapEval ib β Rb F := by rw [e]; ring
    rw [this]
    exact Submodule.sub_mem _ hP hF0
  have hRz : R = 0 := (Submodule.disjoint_def.1 (G.indep 0)) R hR0 hR
  exact ⟨F, hF, by rw [e, hRz, add_zero]⟩

theorem not_isUnit_uniformizer_productChart (hind : AlgebraicIndependent ib.fieldRange β) {H : MvPolynomial (Fin N1) Rb}
    (hH : MvPolynomial.constantCoeff H = 1) (πb : Rb) (hπb : ¬ IsUnit πb)
    (πA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb (coeffMapEval ib β Rb H)) (hπA : (πA : KY) = ib (πb : Kb)) : ¬ IsUnit πA := by
  intro hu
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hh0 : coeffMapEval ib β Rb H ≠ 0 := by
    intro h0
    have := coeffMapEval_injective ib β Rb hind (h0.trans (map_zero _).symm)
    rw [this, map_zero] at hH
    exact zero_ne_one hH
  obtain ⟨Q, m, hQ⟩ := exists_mul_pow_eq_coeffMapEval ib β Rb (coeffMapEval ib β Rb H) H rfl hh0 a a.2
  have h1 : coeffMapEval ib β Rb (MvPolynomial.C πb * Q) = coeffMapEval ib β Rb (H ^ m) := by
    rw [map_mul, map_pow, coeffMapEval_C, ← hQ, ← hπA, ← mul_assoc, ← Subalgebra.coe_mul, ha, Subalgebra.coe_one, one_mul]
  have h2 := coeffMapEval_injective ib β Rb hind h1
  have h3 := congrArg MvPolynomial.constantCoeff h2
  rw [map_mul, MvPolynomial.constantCoeff_C, map_pow, hH, one_pow] at h3
  exact hπb (IsUnit.of_mul_eq_one _ h3)

end WeightDecomposition

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
