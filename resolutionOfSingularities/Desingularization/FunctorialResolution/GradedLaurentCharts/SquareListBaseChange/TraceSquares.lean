import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceSquares
universe u

section

open AddMonoidAlgebra

section

variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule {S : Subalgebra k K'} {M : Submodule S K'} (s : S) {v : K'} (hv : v ∈ M) : (s : K') * v ∈ M := by
  have h := Submodule.smul_mem M s hv
  rwa [Subalgebra.smul_def] at h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.sq_mul_mem_of_mem_span {S : Subalgebra k K'} {T : Set K'} {M : Submodule S K'} {w : K'}
    (hsq : ∀ e ∈ T, e ^ 2 * w ∈ M) (hadd : ∀ e ∈ T, ∀ f ∈ T, e + f ∈ T) :
    ∀ e ∈ Submodule.span S T, e ^ 2 * w ∈ M := by
  have step1 : ∀ e ∈ T, ∀ f ∈ Submodule.span S T, 2 * e * f * w ∈ M := by
    intro e he f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      have eq : 2 * e * f * w = (e + f) ^ 2 * w - e ^ 2 * w - f ^ 2 * w := by ring
      rw [eq]
      exact sub_mem (sub_mem (hsq _ (hadd e he f hf)) (hsq e he)) (hsq f hf)
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add x y _ _ h1 h2 =>
      have eq : 2 * e * (x + y) * w = 2 * e * x * w + 2 * e * y * w := by ring
      rw [eq]; exact add_mem h1 h2
    | smul s x _ h =>
      have eq : 2 * e * (s • x) * w = (s : K') * (2 * e * x * w) := by
        rw [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [eq]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule s h
  have step2 : ∀ e ∈ Submodule.span S T, ∀ f ∈ Submodule.span S T, 2 * e * f * w ∈ M := by
    intro e he f hf
    induction he using Submodule.span_induction with
    | mem e he => exact step1 e he f hf
    | zero => rw [mul_zero, zero_mul, zero_mul]; exact zero_mem _
    | add x y _ _ h1 h2 =>
      have eq : 2 * (x + y) * f * w = 2 * x * f * w + 2 * y * f * w := by ring
      rw [eq]; exact add_mem h1 h2
    | smul s x _ h =>
      have eq : 2 * (s • x) * f * w = (s : K') * (2 * x * f * w) := by
        rw [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [eq]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule s h
  intro e he
  induction he using Submodule.span_induction with
  | mem e he => exact hsq e he
  | zero => rw [zero_pow two_ne_zero, zero_mul]; exact zero_mem _
  | add x y hx hy h1 h2 =>
    have eq : (x + y) ^ 2 * w = x ^ 2 * w + y ^ 2 * w + 2 * x * y * w := by ring
    rw [eq]; exact add_mem (add_mem h1 h2) (step2 x hx y hy)
  | smul s x _ h =>
    have eq : (s • x) ^ 2 * w = ((s * s : S) : K') * (x ^ 2 * w) := by
      rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]; ring
    rw [eq]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule _ h

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
variable {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.map_mem_span_image {C : Subalgebra A (FractionRing A)} {S : Subalgebra k K'} (φ : FractionRing A →+* K')
    (hCS : ∀ c ∈ C, φ c ∈ S) {G : Set (FractionRing A)} {x : FractionRing A} (hx : x ∈ Submodule.span C G) :
    φ x ∈ Submodule.span S (φ '' G) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule (⟨_, hCS c c.2⟩ : S) ha

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceCoefficients_square {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)} {τ : Fin r → FractionRing A}
    {D : Fin r} {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList R τ D F)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    (S : Subalgebra k K') (φ : FractionRing A →+* K') (hCS : ∀ c ∈ C, φ c ∈ S) (μ : Fin r → ℤ) :
    ∀ v ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceCoefficients φ R D μ), v ^ 2 * ∏ D : Fin r, φ (τ D) ^ (-(μ D)) ∈
      Submodule.span S (φ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F}) := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.sq_mul_mem_of_mem_span ?_ ?_
  · rintro _ ⟨e, ⟨h, ht⟩, rfl⟩
    have hsq := hF.2.2.2 e μ h ht
    have hsq2 : (single 0 (e ^ 2 * ∏ D : Fin r, τ D ^ (-(μ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun g => single 0 g) '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F}) := by
      refine Submodule.span_mono ?_ hsq
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, List.mem_map_of_mem hq, rfl⟩
    have hmap := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.map_mem_span_image φ hCS (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_span_of_single_zero_mem_span hC _ hsq2)
    simpa [map_mul, map_pow, map_prod, map_zpow₀] using hmap
  · rintro _ ⟨e, ⟨h, ht⟩, rfl⟩ _ ⟨f, ⟨h', ht'⟩, rfl⟩
    have hm : (single μ (e + f) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ R := by
      rw [single_add]; exact R.add_mem h h'
    refine ⟨e + f, ⟨hm, ?_⟩, map_add φ e f⟩
    have eq : (⟨_, hm⟩ : R) = ⟨_, h⟩ + ⟨_, h'⟩ := Subtype.ext (by simp [single_add])
    rw [eq]; exact add_mem ht ht'

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceSquares
