import Desingularization.LogResolution.StableChartRefinement.LevelSetOfChartBall
import Desingularization.LogResolution.StableChartRefinement.GenericParameterBounds
import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinExtension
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

theorem centerRing_secondChart_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1
theorem centerRing_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1

theorem mem_adjoinTuple_of_mem_thirdChart (Z : GaussExtension Y) {f : Ω} (hf : f ∈ X.C₃.R) : f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  le_adjoinTuple_gaussVariable_gaussVars Z (MonomialElements.mem_of_mem_centerRing X.C₃ hf)

theorem extendedPoint_mem_centerRing_chart (Z : GaussExtension Y) {f : Ω} (hf : f ∈ X.C₃.R) : Z.Qb ⟨f, mem_adjoinTuple_of_mem_thirdChart Z hf⟩ ∈ Z.R₁.R :=
  (Z.above ⟨f, mem_adjoinTuple_of_mem_thirdChart Z hf⟩ hf).1

def secondChartToFirstChartRing (Z : GaussExtension Y) : X.C₂.R →ₐ[k] Z.R₁.R where
  toFun f := ⟨Z.Qb ⟨f, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X f.2)⟩, extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X f.2)⟩
  map_one' := Subtype.ext (by
    show Z.Qb ⟨1, _⟩ = 1
    exact (congrArg Z.Qb (Subtype.ext rfl : (⟨1, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (one_mem _))⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = 1)).trans
      (map_one _))
  map_mul' f g := Subtype.ext (by
    show Z.Qb ⟨f * g, _⟩ = Z.Qb ⟨f, _⟩ * Z.Qb ⟨g, _⟩
    rw [← map_mul]; rfl)
  map_zero' := Subtype.ext (by
    show Z.Qb ⟨0, _⟩ = 0
    exact (congrArg Z.Qb (Subtype.ext rfl : (⟨0, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (zero_mem _))⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = 0)).trans
      (map_zero _))
  map_add' f g := Subtype.ext (by
    show Z.Qb ⟨f + g, _⟩ = Z.Qb ⟨f, _⟩ + Z.Qb ⟨g, _⟩
    rw [← map_add]; rfl)
  commutes' c := Subtype.ext (by
    show Z.Qb ⟨algebraMap k Ω c, _⟩ = algebraMap k Ω c
    exact (congrArg Z.Qb (Subtype.ext rfl :
      (⟨algebraMap k Ω c, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (Subalgebra.algebraMap_mem _ c))⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) =
        algebraMap k _ c)).trans (Z.Qb.commutes c))

theorem coe_secondChartToFirstChartRing (Z : GaussExtension Y) (f : X.C₂.R) : ((secondChartToFirstChartRing Z f : Z.R₁.R) : Ω) = Z.Qb ⟨f, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X f.2)⟩ := rfl

def evalThroughSecondChart (Z : GaussExtension Y) (Pg : MvPolynomial (Fin N) X.C₂.R) : Ω :=
  eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) a (Pg.map (secondChartToFirstChartRing Z : X.C₂.R →+* Z.R₁.R))

theorem evalThroughSecondChart_mem_sup_adjoin (Z : GaussExtension Y) (Pg : MvPolynomial (Fin N) X.C₂.R) :
    evalThroughSecondChart Z Pg ∈ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) :=
  MonomialElements.evalAt_mem_sup_adjoin Z.R₁.R a _

theorem evalThroughSecondChart_mem_centerSubalgebraAdjoin (Z : GaussExtension Y) (Pg : MvPolynomial (Fin N) X.C₂.R) : evalThroughSecondChart Z Pg ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
  le_centerSubalgebra _ (evalThroughSecondChart_mem_sup_adjoin Z Pg)

theorem nnnorm_coeff_le_nnnorm_evalThroughSecondChart (Z : GaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (Pg : MvPolynomial (Fin N) X.C₂.R) (d : Fin N →₀ ℕ) :
    ‖((secondChartToFirstChartRing Z (Pg.coeff d) : Z.R₁.R) : Ω)‖₊ ≤ ‖evalThroughSecondChart Z Pg‖₊ := by
  have h := MonomialElements.nnnorm_coeff_le_of_isGaussTuple Z.R₁.R (fun f hf => MonomialElements.mem_of_mem_centerRing Z.R₁ hf) hGQ
    (Pg.map (secondChartToFirstChartRing Z : X.C₂.R →+* Z.R₁.R)) d
  rwa [MvPolynomial.coeff_map] at h

def secondChartPoint (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) : X.C₂.R →ₐ[k] Ω :=
  (π.comp (Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z))).comp (secondChartToFirstChartRing Z)

def valuesAt (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) : Fin N → Ω := fun i => π ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩

theorem map_evalThroughSecondChart (Z : GaussExtension Y) (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Pg : MvPolynomial (Fin N) X.C₂.R) :
    π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ = eval₂ (secondChartPoint Z π : X.C₂.R →+* Ω) (valuesAt Z π) Pg := by
  let g : X.C₂.R →+* centerSubalgebraSupAdjoin Z.R₁ a := ((Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z)).comp (secondChartToFirstChartRing Z) : X.C₂.R →ₐ[k] centerSubalgebraSupAdjoin Z.R₁ a)
  let aR : Fin N → centerSubalgebraSupAdjoin Z.R₁ a := fun i => ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩
  have e : (⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ : centerSubalgebraSupAdjoin Z.R₁ a) = eval₂ g aR Pg := by
    apply Subtype.ext
    have := MvPolynomial.eval₂_comp_left ((centerSubalgebraSupAdjoin Z.R₁ a).val : centerSubalgebraSupAdjoin Z.R₁ a →+* Ω) g aR Pg
    show evalThroughSecondChart Z Pg = ((centerSubalgebraSupAdjoin Z.R₁ a).val : centerSubalgebraSupAdjoin Z.R₁ a →+* Ω) (eval₂ g aR Pg)
    rw [this]
    unfold evalThroughSecondChart
    rw [MvPolynomial.eval₂_map]
    rfl
  rw [e]
  exact MvPolynomial.eval₂_comp_left (π : centerSubalgebraSupAdjoin Z.R₁ a →+* Ω) g aR Pg

theorem mem_adjoinTuple_of_mem_secondChart (Z : GaussExtension Y) : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun _ hf => mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X hf)

theorem norm_eval₂_lt_one_of_norm_coeff_lt (Y : PushedValuationWithFamilies X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h : ∀ d, ‖((Pg.coeff d : X.C₂.R) : Ω)‖ < 1) : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖ < 1 := by
  rw [eval₂_eq']
  refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod]
  have : ∏ i, ‖a i ^ d i‖ = 1 := Finset.prod_eq_one fun i _ => by rw [norm_pow, norm_tuple_apply_eq_one Y i, one_pow]
  rw [this, mul_one]; exact h d

theorem norm_secondChartToFirstChartRing_eq_one [CompleteSpace Ω] (Z : GaussExtension Y) (e : X.C₂.R) (h1 : ‖(e : Ω)‖₊ = 1) :
    ‖((secondChartToFirstChartRing Z e : Z.R₁.R) : Ω)‖ = 1 := by
  have h3 : (e : Ω) ∈ X.C₃.R := centerRing_secondChart_le_thirdChart X e.2
  have hK : (e : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₃ h3
  have hm : X.C₃.IsMonomial (e : Ω) := MonomialElements.isMonomial_of_nnnorm_eq_one X.C₃ h3 h1
  let f : adjoinTuple K ![Y.u] := ⟨e, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
  rw [coe_secondChartToFirstChartRing, Z.Qb_Q f _ rfl]
  have := MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨⟨e, hK⟩, h3⟩ : centerSubring X.C₃) hm f rfl
  rw [this]
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa using this

theorem nnnorm_evalThroughSecondChart_eq_one [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (Pg : MvPolynomial (Fin N) X.C₂.R) (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) :
    ‖evalThroughSecondChart Z Pg‖₊ = 1 := by
  have hd : ∃ d, ‖((Pg.coeff d : X.C₂.R) : Ω)‖₊ = 1 := by
    by_contra hc
    push Not at hc
    have hlt : ∀ d, ‖((Pg.coeff d : X.C₂.R) : Ω)‖ < 1 := fun d => by
      have a1 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₂ (Pg.coeff d).2
      have : ‖((Pg.coeff d : X.C₂.R) : Ω)‖₊ < 1 := lt_of_le_of_ne a1 (hc d)
      exact_mod_cast this
    have := norm_eval₂_lt_one_of_norm_coeff_lt Y Pg hlt
    have h1' : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖ = 1 := by
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa using this
    linarith
  obtain ⟨d, hd⟩ := hd
  have hge := nnnorm_coeff_le_nnnorm_evalThroughSecondChart Z hGQ Pg d
  have hn : ‖((secondChartToFirstChartRing Z (Pg.coeff d) : Z.R₁.R) : Ω)‖₊ = 1 := by
    have := norm_secondChartToFirstChartRing_eq_one Z (Pg.coeff d) hd; ext; simpa using this
  rw [hn] at hge
  have hle : ‖evalThroughSecondChart Z Pg‖ ≤ 1 := norm_le_one_of_mem_centerSubalgebraAdjoin hB Y Z.R₁ _ (evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg)
  refine le_antisymm ?_ hge
  exact_mod_cast hle

theorem numMonomialCoords_chart_pos (Z : GaussExtension Y) : 0 < Z.R₁.r := by
  by_contra h0
  have hr : Z.R₁.r = 0 := by omega
  obtain ⟨e, -, he1, α, hu⟩ := Z.mono.1
  have hp : ∏ i, Z.R₁.x i ^ α i = 1 := by
    apply Finset.prod_eq_one; intro i _; exact absurd i.2 (by omega)
  rw [hp, mul_one] at hu
  have h1 : ‖Y.u‖₊ = 1 := by rw [hu]; simpa [normValuation_apply] using he1
  rw [nnnorm_gaussVariable Y] at h1
  exact absurd Y.ru_lt (by rw [h1]; exact lt_irrefl 1)

theorem norm_extendedPoint_lt_one (Z : GaussExtension Y) {f : Ω} (hf : f ∈ X.C₃.R) (h : ‖f‖ < 1) : ‖Z.Qb ⟨f, mem_adjoinTuple_of_mem_thirdChart Z hf⟩‖ < 1 := by
  have hin := (Z.above ⟨f, mem_adjoinTuple_of_mem_thirdChart Z hf⟩ hf).2.1 h
  set q := Z.Qb ⟨f, mem_adjoinTuple_of_mem_thirdChart Z hf⟩
  set PP := ∏ i, Z.R₁.x i with hProdEq
  have hx0 : PP ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => MonomialElements.monomialCoords_ne_zero Z.R₁ i
  have hw := MonomialElements.nnnorm_le_one_of_mem_centerRing Z.R₁ hin
  have e : q = (q / PP) * PP := by rw [div_mul_cancel₀ _ hx0]
  rw [e, norm_mul]
  have hw' : ‖q / PP‖ ≤ 1 := by exact_mod_cast hw
  have hp : ‖PP‖ < 1 := by
    rw [hProdEq]
    rw [norm_prod]
    obtain ⟨i0⟩ : Nonempty (Fin Z.R₁.r) := ⟨⟨0, numMonomialCoords_chart_pos Z⟩⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have a1 : ‖Z.R₁.x i0‖ < 1 := by
      have := (Z.R₁.x_mem i0).2; rw [normValuation_apply] at this; exact_mod_cast this
    have a2 : ∏ i ∈ Finset.univ.erase i0, ‖Z.R₁.x i‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
        have := (Z.R₁.x_mem i).2; rw [normValuation_apply] at this; exact_mod_cast this.le
    calc ‖Z.R₁.x i0‖ * _ ≤ ‖Z.R₁.x i0‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact a1
  calc ‖q / PP‖ * ‖PP‖ ≤ 1 * ‖PP‖ := mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hp

theorem norm_evalThroughSecondChart_lt_one (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (Pg : MvPolynomial (Fin N) X.C₂.R) (h : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖ < 1) :
    ‖evalThroughSecondChart Z Pg‖ < 1 := by
  unfold evalThroughSecondChart
  rw [eval₂_eq']
  refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod]
  have : ∏ i, ‖a i ^ d i‖ = 1 := Finset.prod_eq_one fun i _ => by rw [norm_pow, norm_tuple_apply_eq_one Y i, one_pow]
  rw [this, mul_one, MvPolynomial.coeff_map]
  have hc := MonomialElements.nnnorm_coeff_le_of_isGaussTuple X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin Pg d
  have hc' : ‖((Pg.coeff d : X.C₂.R) : Ω)‖ < 1 :=
    lt_of_le_of_lt (by exact_mod_cast hc) h
  exact norm_extendedPoint_lt_one Z (centerRing_secondChart_le_thirdChart X (Pg.coeff d).2) hc'

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
