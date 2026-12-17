import Desingularization.SemistableReduction.PolydiscInvariance.BaseFieldAndContractionEmbeddings
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

theorem isSeparable_of_aeval_derivative_ne_zero {F L : Type*} [Field F] [Field L] [Algebra F L] (x : L) (p : Polynomial F)
    (h0 : Polynomial.aeval x p = 0) (h1 : Polynomial.aeval x (Polynomial.derivative p) ≠ 0) : IsSeparable F x := by
  have hp : p ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral F x := (IsAlgebraic.isIntegral ⟨p, hp, h0⟩)
  obtain ⟨q, hq⟩ := minpoly.dvd F x h0
  have hd : Polynomial.aeval x (Polynomial.derivative (minpoly F x)) ≠ 0 := by
    intro h; apply h1
    rw [hq, Polynomial.derivative_mul, map_add, map_mul, map_mul, h, minpoly.aeval, zero_mul, zero_mul, add_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h => hd (by rw [h, map_zero])

theorem boundedToExtension_algebraMap {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤)
    {σ : Type} [Finite σ] (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ) (c : k) : boundedToExtension hWeightedBoundProperties η hR A (algebraMap k _ c) = algebraMap k A.Ω c := by
  rw [boundedToExtension, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  exact A.ι.commutes c

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ] (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)
include hWeightedBoundProperties hR

theorem algebraicIndependent_variableImage : AlgebraicIndependent (baseFieldImage hWeightedBoundProperties η hR A) (variableImage hWeightedBoundProperties η hR A) := by
  refine algebraicIndependent_boundedToExtension hWeightedBoundProperties η hR A (fun i => ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩) ?_
  have h := (MvPolynomial.algebraicIndependent_X σ K).map' (f := MvPolynomial.coeToMvPowerSeries.algHom K) (by
    intro a b hab
    simp only [MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.algebraMap_self, map_id] at hab
    exact (MvPolynomial.coe_injective _ _) (by simpa using hab))
  convert h using 1
  funext i
  simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]

theorem algebraicIndependent_contractionEmbedding {e : ℕ} (ω : SeriesAlgHom k K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) (v : Fin e → K)
    (hind : AlgebraicIndependent K (fun a => ω (v a))) :
    AlgebraicIndependent (baseFieldImage hWeightedBoundProperties η hR A) (fun j => contractionEmbedding hWeightedBoundProperties η hR A ω hfix (v j)) :=
  algebraicIndependent_boundedToExtension hWeightedBoundProperties η hR A (fun j => contractionBounded hWeightedBoundProperties η hR ω hfix (v j)) hind

theorem polynomialSubalgebra_top_le_boundedSeries : polynomialSubalgebra (⊤ : Subalgebra k K) σ ≤ boundedSeries hWeightedBoundProperties η hR σ := by
  refine Algebra.adjoin_le ?_
  rintro F (⟨f, _, rfl⟩ | ⟨i, rfl⟩)
  · exact C_mem_boundedSeries hWeightedBoundProperties η hR f
  · exact X_mem_boundedSeries hWeightedBoundProperties η hR i

theorem boundedToExtension_mem_adjoin_variableImage (F : MvPowerSeries σ K) (hF : F ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ) (h : F ∈ boundedSeries hWeightedBoundProperties η hR σ) :
    boundedToExtension hWeightedBoundProperties η hR A ⟨F, h⟩ ∈ IntermediateField.adjoin (baseFieldImage hWeightedBoundProperties η hR A) (Set.range (variableImage hWeightedBoundProperties η hR A)) := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, _, rfl⟩ | ⟨i, rfl⟩
    · have : boundedToExtension hWeightedBoundProperties η hR A ⟨C f, h⟩ = baseFieldEmbedding hWeightedBoundProperties η hR A f := rfl
      rw [this]
      exact IntermediateField.algebraMap_mem _ (⟨baseFieldEmbedding hWeightedBoundProperties η hR A f, f, rfl⟩ : baseFieldImage hWeightedBoundProperties η hR A)
    · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  | algebraMap c =>
    have : (⟨algebraMap k (MvPowerSeries σ K) c, h⟩ : boundedSeries hWeightedBoundProperties η hR σ) = algebraMap k (boundedSeries hWeightedBoundProperties η hR σ) c := rfl
    rw [this, boundedToExtension_algebraMap]
    exact IntermediateField.algebraMap_mem _ (⟨algebraMap k A.Ω c, (baseFieldImage hWeightedBoundProperties η hR A).algebraMap_mem c⟩ : baseFieldImage hWeightedBoundProperties η hR A)
  | add x y hx hy ihx ihy =>
    have hx' := polynomialSubalgebra_top_le_boundedSeries hWeightedBoundProperties η hR hx
    have hy' := polynomialSubalgebra_top_le_boundedSeries hWeightedBoundProperties η hR hy
    have : (⟨x + y, h⟩ : boundedSeries hWeightedBoundProperties η hR σ) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [this, map_add]
    exact add_mem (ihx hx') (ihy hy')
  | mul x y hx hy ihx ihy =>
    have hx' := polynomialSubalgebra_top_le_boundedSeries hWeightedBoundProperties η hR hx
    have hy' := polynomialSubalgebra_top_le_boundedSeries hWeightedBoundProperties η hR hy
    have : (⟨x * y, h⟩ : boundedSeries hWeightedBoundProperties η hR σ) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [this, map_mul]
    exact mul_mem (ihx hx') (ihy hy')

theorem isSeparable_contractionEmbedding (ω : SeriesAlgHom k K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) (hsep : IsSeparableAlgebraic k ω) (f : K) :
    IsSeparable (IntermediateField.adjoin (baseFieldImage hWeightedBoundProperties η hR A) (Set.range (variableImage hWeightedBoundProperties η hR A))) (contractionEmbedding hWeightedBoundProperties η hR A ω hfix f) := by
  obtain ⟨G, hGc, hG0, hG1⟩ := hsep f
  set E := IntermediateField.adjoin (baseFieldImage hWeightedBoundProperties η hR A) (Set.range (variableImage hWeightedBoundProperties η hR A))
  have hl1 : G ∈ Polynomial.lifts (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (MvPowerSeries σ K)) :=
    (Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, polynomialSubalgebra_top_le_boundedSeries hWeightedBoundProperties η hR (hGc n)⟩, rfl⟩
  obtain ⟨Gb, hGb⟩ := Polynomial.mem_lifts _ |>.1 hl1
  have hcb : ∀ n, ((Gb.coeff n : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) = G.coeff n := by
    intro n; rw [← hGb, Polynomial.coeff_map]; rfl
  set GΩ := Gb.map (boundedToExtension hWeightedBoundProperties η hR A)
  have hl2 : GΩ ∈ Polynomial.lifts (algebraMap E A.Ω) := by
    refine (Polynomial.lifts_iff_coeff_lifts GΩ).2 fun n => ?_
    have hm : boundedToExtension hWeightedBoundProperties η hR A (Gb.coeff n) ∈ E := by
      have := boundedToExtension_mem_adjoin_variableImage hWeightedBoundProperties η hR A (G.coeff n) (hGc n) (polynomialSubalgebra_top_le_boundedSeries hWeightedBoundProperties η hR (hGc n))
      convert this using 2
      exact Subtype.ext (hcb n)
    exact ⟨⟨_, hm⟩, by simp [GΩ, Polynomial.coeff_map]⟩
  obtain ⟨GE, hGE⟩ := Polynomial.mem_lifts _ |>.1 hl2
  have hev : ∀ P : Polynomial (boundedSeries hWeightedBoundProperties η hR σ), ((P.eval (contractionBounded hWeightedBoundProperties η hR ω hfix f) : boundedSeries hWeightedBoundProperties η hR σ) :
      MvPowerSeries σ K) = (P.map (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (MvPowerSeries σ K))).eval (ω f) := by
    intro P
    rw [Polynomial.eval_map, ← coe_contractionBounded hWeightedBoundProperties η hR ω hfix f]
    exact (Polynomial.eval₂_at_apply (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (MvPowerSeries σ K)) _).symm
  have hE : ∀ (P : Polynomial E) (Q : Polynomial (boundedSeries hWeightedBoundProperties η hR σ)), P.map (algebraMap E A.Ω) = Q.map (boundedToExtension hWeightedBoundProperties η hR A) →
      Polynomial.aeval (contractionEmbedding hWeightedBoundProperties η hR A ω hfix f) P = boundedToExtension hWeightedBoundProperties η hR A (Q.eval (contractionBounded hWeightedBoundProperties η hR ω hfix f)) := by
    intro P Q hP
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hP, Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply _ _
  apply isSeparable_of_aeval_derivative_ne_zero _ GE
  · rw [hE GE Gb hGE]
    have : Gb.eval (contractionBounded hWeightedBoundProperties η hR ω hfix f) = 0 := Subtype.ext (by rw [hev, hGb]; exact hG0)
    rw [this, map_zero]
  · have hd : (Polynomial.derivative GE).map (algebraMap E A.Ω) = (Polynomial.derivative Gb).map (boundedToExtension hWeightedBoundProperties η hR A) := by
      rw [← Polynomial.derivative_map, hGE]; exact Polynomial.derivative_map _ _
    rw [hE _ _ hd]
    intro h
    apply hG1
    have h2 : (Polynomial.derivative Gb).eval (contractionBounded hWeightedBoundProperties η hR ω hfix f) = 0 :=
      boundedToExtension_injective hWeightedBoundProperties η hR A (by rw [h, map_zero])
    have := congrArg (fun x : boundedSeries hWeightedBoundProperties η hR σ => (x : MvPowerSeries σ K)) h2
    rw [hev, ← Polynomial.derivative_map, hGb] at this
    simpa using this

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
