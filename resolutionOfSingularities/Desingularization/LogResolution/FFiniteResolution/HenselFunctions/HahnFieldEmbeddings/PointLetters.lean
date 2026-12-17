import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundResidueMap
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.RationalFunctionEmbedding
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.MoveComposition
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.WordAction
import Desingularization.LogResolution.AdjoinedVariables.CommutingAdditiveActions
import Desingularization.LogResolution.AdjoinedVariables.LetterPairsAndTowers
import Desingularization.LogResolution.HahnFieldEmbeddings.GenericTupleTranslation
import Desingularization.LogResolution.HahnFieldEmbeddings.CoefficientLift
open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.AdditiveActions Desingularization.LogResolution.AdditiveActions.ValueWordFold Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction
universe u

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {ι₀ : g →ₐ[k] κ}

def HasPointLettersWithGround {I : Type*} {v : AbsoluteValue K ℝ} (v' : Valuation K ℝ≥0) {N n : ℕ} {E : I → Type*}
    [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (i₀ : I)
    (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n) (M : ℕ)
    (u : ∀ y₀ : PointClassOver K v ι₀, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : PointClassOver K v ι₀, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) (ω : K) (γ : Subfield K) : Prop :=
  ∀ α : Fin (M * N) → K, (∀ i, α i ∈ IntermediateField.adjoin k ({ω} : Set K)) →
    (∀ i, v' (α i) ≤ 1) →
    (∀ P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gP : HasResidueMap ι₀ P),
      MvPolynomial.aeval (fun i => (P (α i)).coeff 0) (u (pointClass v P hP gP)) ≠ 0) →
    ∃ ℓ ℓi : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, PreservesResidueClass ℓ ∧ PreservesResidueClass ℓi ∧ IsInversePointMap ℓ ℓi ∧ (ℓ.gr = γ ∧ ℓi.gr = γ) ∧
      (∀ P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
        ((h (pointClass v P hP gP) (fun i => (P (α i)).coeff 0) (s.coeff 0)).1 ⟨pointClass v P hP gP, rfl⟩).1 =
          pointClass v (ℓ.act P ![s]) hQ gQ) ∧
      ∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
          (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ s, (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem ratFuncAlgHom_mem_adjoin {K : Type u} [Field K] [Algebra k K] {v : AbsoluteValue K ℝ} {ω : K}
    (hT : ∀ g : Polynomial k, g ≠ 0 → v (Polynomial.aeval ω g) = 1) (c : RatFunc k) :
    ResidueRationalFunction.ratFuncAlgHom hT c ∈ IntermediateField.adjoin k ({ω} : Set K) := by
  have hP : ∀ g : Polynomial k, Polynomial.aeval ω g ∈ IntermediateField.adjoin k ({ω} : Set K) :=
    fun g => by
      have e := Polynomial.aeval_algHom_apply (IntermediateField.adjoin k ({ω} : Set K)).val
        (⟨ω, IntermediateField.mem_adjoin_simple_self k ω⟩ : IntermediateField.adjoin k ({ω} : Set K)) g
      have e2 : ((IntermediateField.adjoin k ({ω} : Set K)).val
        (⟨ω, IntermediateField.mem_adjoin_simple_self k ω⟩ : IntermediateField.adjoin k ({ω} : Set K))) = ω := rfl
      rw [e2] at e
      rw [e]
      exact SetLike.coe_mem _
  have e : ResidueRationalFunction.ratFuncAlgHom hT c = Polynomial.aeval ω c.num / Polynomial.aeval ω c.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    unfold ResidueRationalFunction.ratFuncAlgHom
    rw [RatFunc.liftAlgHom_apply_div]
  rw [e]
  exact div_mem (hP _) (hP _)

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}

theorem isNear_act_of_lipschitz [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
    (hlip : ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P →
      (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
      ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖)
    {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {s s' : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hn : Desingularization.LogResolution.PushedBall.IsNear P Q)
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ < 1) : Desingularization.LogResolution.PushedBall.IsNear (ℓ.act P s) (ℓ.act Q s') := by
  obtain ⟨θ, hθ, hθf⟩ := hn
  set θs : ℝ := ((Finset.univ.sup fun i => ‖s' i - s i‖₊ : ℝ≥0) : ℝ) with hθsd
  have hθs : θs < 1 := by
    have : (Finset.univ.sup fun i => ‖s' i - s i‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun i _ => by
        have := hs' i; rw [← coe_nnnorm] at this; exact_mod_cast this
    exact_mod_cast this
  have hle : ∀ i, ‖s' i - s i‖ ≤ θs := fun i => by
    rw [← coe_nnnorm, hθsd, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i => ‖s' i - s i‖₊) (Finset.mem_univ i)
  set θ' := max (max θ θs) 0
  have hθ'1 : θ' < 1 := max_lt (max_lt hθ hθs) one_pos
  refine ⟨θ', hθ'1, fun f => ?_⟩
  have h1 := hlip θ' P Q s s' (le_max_right _ _) hθ'1 (isIsometricPoint_of_mem_pointsOver hP)
    (fun f => (hθf f).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_left _ _)) (norm_nonneg _))) hs
    (fun i => (hle i).trans (le_max_of_le_left (le_max_right _ _))) f
  have h2 : ‖ℓ.act P s f‖ = ‖P f‖ := by rw [act_mem_pointsOver ℓ hP hs f, hP f]
  rw [h2]; exact h1

theorem isNear_comp_iff (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hJ : ∀ z, ‖J z‖ = ‖z‖) {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} :
    Desingularization.LogResolution.PushedBall.IsNear ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) ↔ Desingularization.LogResolution.PushedBall.IsNear P Q := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun f => ?_⟩
    have := h f
    change ‖J (Q f) - J (P f)‖ ≤ θ * ‖J (P f)‖ at this
    rwa [← map_sub, hJ, hJ] at this
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun f => ?_⟩
    change ‖J (Q f) - J (P f)‖ ≤ θ * ‖J (P f)‖
    rw [← map_sub, hJ, hJ]; exact h f

theorem movesTo_comp_isometry {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Φ : AutomorphismFamily κg K a} {b : Bool}
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : Φ.MovesTo b a' Q Q') (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hJ : ∀ z, ‖J z‖ = ‖z‖) :
    Φ.MovesTo b (fun i => J (a' i)) ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q') := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  refine ⟨j.trans J, fun z => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · rw [AlgEquiv.trans_apply, hJ, hj1]
  · rw [AlgEquiv.trans_apply, hj2]; rfl
  · rw [AlgEquiv.trans_apply, hj3]
  · rw [AlgEquiv.trans_apply, ← hj4]; rfl

theorem act_comp_eq_comp_act_symm {e : ℕ} (Θ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
    (hEq : ∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) → ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P →
      (∀ i, ‖s i‖ ≤ 1) → Θ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
        (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P s))
    (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hJ : ∀ z, ‖J z‖ = ‖z‖) (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hP₀ : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P₀) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) :
    Θ.act ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀) s =
      (J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P₀ fun i => J.symm (s i)) := by
  have hs' : ∀ i, ‖J.symm (s i)‖ ≤ 1 := fun i => by rw [← hJ, J.apply_symm_apply]; exact hs i
  have := hEq J hJ P₀ (fun i => J.symm (s i)) hP₀ hs'
  simpa only [AlgEquiv.apply_symm_apply] using this

theorem norm_algEquiv_symm_apply (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hJ : ∀ z, ‖J z‖ = ‖z‖) (z : Desingularization.AbsorbingWords.RealHahnSeries κ) : ‖J.symm z‖ = ‖z‖ := by
  rw [← hJ, J.apply_symm_apply]

theorem preservesResidueClass_of_isInversePointMap [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    {ℓ ℓi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e} (hg : PreservesResidueClass ℓ) (hi : IsInversePointMap ℓ ℓi) : PreservesResidueClass ℓi :=
  fun P s hP hs => by
    have hP' : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (ℓi.act P s) :=
      isIsometricPoint_of_mem_pointsOver (act_mem_pointsOver ℓi (mem_pointsOver_of_isIsometricPoint hP) hs)
    have := hg _ s hP' hs
    rw [(hi P s hP hs).2] at this
    exact this.symm

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
