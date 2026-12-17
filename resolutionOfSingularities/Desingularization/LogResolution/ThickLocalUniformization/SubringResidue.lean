import Desingularization.LogResolution.HahnFieldEmbeddings.AdmissibleValueSubringInverse
import Desingularization.HahnEmbedding.EvaluationAtFamily
import Desingularization.LogResolution.HahnFieldEmbeddings.FinitenessOfHenselianPresentation
import Desingularization.HahnEmbedding.NewtonSequence
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationOver
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

def HenselFunctionValueMem : Prop := ∀ {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ} [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  (G : GaussPointContext k κ v v' n) (_ : PushedBall.IsFFiniteSubfield G.γg) (_ : G.γg.toSubring ≤ v'.integer)
    {σ : Type} [Fintype σ] {J : Ideal (MvPolynomial σ v'.integer)}
    {f : (MvPolynomial σ v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {b : MvPolynomial σ v'.integer}
    (_ : PushedBall.IsPresentedFunctionWithResidue ((PushedBall.groundIn G.γg v'.integer).map C) J f b) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (_ : ∀ r : v'.integer, Q r ∈ G.admissibleValueSubring)
    (_ : ∃ θ : ℝ, θ < 1 ∧ ∀ c ∈ G.γg, ‖Q c - G.P₀ c‖ ≤ θ) (s : σ → Desingularization.AbsorbingWords.RealHahnSeries κ) (_ : ∀ i, s i ∈ G.admissibleValueSubring)
    (_ : Desingularization.HenselianFunctions.IsAdmissible J (eval₂Hom (PushedBall.restrictPoint Q v'.integer) s)), f (eval₂Hom (PushedBall.restrictPoint Q v'.integer) s) ∈ G.admissibleValueSubring

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

def subringResidueIn : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) where
  carrier := {x | x ∈ G.admissibleValueSubring ∧ x.coeff 0 ∈ residueBound G.P₀ G.α₀}
  one_mem' := ⟨G.admissibleValueSubring.one_mem, by rw [coeff_zero_one]; exact one_mem _⟩
  zero_mem' := ⟨G.admissibleValueSubring.zero_mem, by rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero]; exact zero_mem _⟩
  add_mem' := fun {a b} ha hb => ⟨G.admissibleValueSubring.add_mem ha.1 hb.1, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun {a b} ha hb => ⟨G.admissibleValueSubring.mul_mem ha.1 hb.1, by
    rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (G.norm_le_one_of_mem ha.1) (G.norm_le_one_of_mem hb.1)]; exact mul_mem ha.2 hb.2⟩
  neg_mem' := fun {a} ha => ⟨G.admissibleValueSubring.neg_mem ha.1, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_neg]; exact neg_mem ha.2⟩

theorem mem_subringResidueIn {x : Desingularization.AbsorbingWords.RealHahnSeries κ} : x ∈ G.subringResidueIn ↔ x ∈ G.admissibleValueSubring ∧ x.coeff 0 ∈ residueBound G.P₀ G.α₀ := Iff.rfl

theorem inv_mem_subringResidueIn {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.subringResidueIn) (h1 : ‖x‖ = 1) : x⁻¹ ∈ G.subringResidueIn := by
  refine ⟨G.inv_mem_admissibleValueSubring hx.1 h1 hx.2, ?_⟩
  have hx0 : x ≠ 0 := by
    intro e
    rw [e, norm_zero] at h1
    exact zero_ne_one h1
  have hi : ‖x⁻¹‖ = 1 := by rw [norm_inv, h1, inv_one]
  have e : (x⁻¹).coeff 0 * x.coeff 0 = 1 := by
    rw [← Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hi.le h1.le, inv_mul_cancel₀ hx0, coeff_zero_one]
  rw [eq_inv_of_mul_eq_one_left e]
  exact (residueBound G.P₀ G.α₀).inv_mem hx.2

def IntegralValuesMem (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop := ∀ f, v f ≤ 1 → Q f ∈ G.admissibleValueSubring

def IsUniformlyLinkedOnGround (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ c ∈ G.γg, ‖Q c - G.P₀ c‖ ≤ θ

include G in
theorem isIsometricPoint_of_mem_pointsOver {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : PushedBall.IsIsometricPoint v' Q := fun f => by
  ext
  simp only [coe_nnnorm]
  rw [hQ f, G.hv f]

include G in
theorem valuation_coe_integer_le_one (a : v'.integer) : v (a : K) ≤ 1 := by
  rw [G.hv]
  exact_mod_cast a.2

variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem integralValuesMem_act (hM : HenselFunctionValueMem.{u}) (hγ : PushedBall.IsFFiniteSubfield G.γg) (hle : G.γg.toSubring ≤ v'.integer)
    (ρ : PushedBall.ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (hρ : ρ.gr = G.γg) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hg : G.IntegralValuesMem Q) (hl : G.IsUniformlyLinkedOnGround Q) : G.IntegralValuesMem (ρ.act Q ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀]) := by
  intro f hf
  by_cases f0 : f = 0
  · rw [f0, map_zero]
    exact G.admissibleValueSubring.zero_mem
  obtain ⟨c, -, g, hg', hact⟩ := ρ.hf f f0
  rw [hρ] at hg'
  rw [hact Q _ (G.isIsometricPoint_of_mem_pointsOver hQ) (fun i => by fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)]
  have h1 : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint (PushedBall.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀] a‖ ≤ 1 := fun a =>
    norm_eval₂_le_one _ _ (fun r => by
      show ‖Q (r : K)‖ ≤ 1
      rw [hQ, G.hv]
      exact_mod_cast r.2) (fun i => by fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) a
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (Desingularization.HenselianFunctions.evalPoint (PushedBall.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀]) := by
    refine ⟨h1, fun a ha => norm_lt_one_of_mem_span _ _ h1 ?_ a ha⟩
    rintro s ⟨r, hr, rfl⟩
    show ‖eval₂ (PushedBall.restrictPoint Q v'.integer) _ (C r)‖ < 1
    rw [eval₂_C]
    show ‖Q (r : K)‖ < 1
    rw [hQ, G.hv]
    exact_mod_cast hr
  exact G.admissibleValueSubring.mul_mem (hg f hf) (hM G hγ hle hg' Q (fun r => hg _ (G.valuation_coe_integer_le_one r)) hl _
    (fun i => by fin_cases i; exact G.C_lastConstant_mem) hadm)

theorem integralValuesMem_of_isTransformedEmbedding (hM : HenselFunctionValueMem.{u}) (hγ : PushedBall.IsFFiniteSubfield G.γg) (hle : G.γg.toSubring ≤ v'.integer)
    {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) (hH : T.HasHenselPresentationOver v' G.γg) (b : Bool) {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hg : G.IntegralValuesMem Q) (hl : G.IsUniformlyLinkedOnGround Q) (hres : ∀ f, ‖Q f‖ ≤ 1 → (Q f).coeff 0 ∈ residueBound G.P₀ G.α₀) (e : Fin N → Fin n)
    (hmv : T.IsTransformedEmbedding b (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) Q Q') : G.IntegralValuesMem Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hmv
  have hjQ : (j.comp T.ι : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) = Q := AlgHom.ext hj2
  have hja : (fun i => j (T.a i)) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i)) := funext hj3
  intro f hf
  have hx : ‖(if b then T.Φ else T.Φ.symm) (T.ι f)‖ ≤ 1 := by
    rw [GenericTupleMoves.norm_aut_or_symm_apply, T.norm_ι]
    exact hf
  obtain ⟨U, hU, hV⟩ := hH _ hx
  obtain ⟨g, ⟨a₀, hg'⟩, hval⟩ := hV κ j hj1
  rw [hjQ, hja] at hval
  have hQ' : ∀ f, ‖Q f‖ = v' f := fun f => (hQ f).trans (G.hv f)
  have hUn : ‖eval₂ (PushedBall.restrictPoint Q v'.integer) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) U‖ = 1 := by
    have hEq : eval₂ (PushedBall.restrictPoint Q v'.integer) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) U =
        j (eval₂ (PushedBall.restrictPoint T.ι v'.integer) T.a U) := by
      have e1 : (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (PushedBall.restrictPoint T.ι v'.integer) = PushedBall.restrictPoint Q v'.integer :=
        RingHom.ext fun r => hj2 (r : K)
      have e2 : ((j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) ∘ T.a) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i)) := hja
      have e3 := eval₂_comp_left (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (PushedBall.restrictPoint T.ι v'.integer) T.a U
      rw [e1, e2] at e3
      exact e3.symm
    rw [hEq, hj1, hU]
  have hUm : eval₂ (PushedBall.restrictPoint Q v'.integer) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) U ∈ G.subringResidueIn := by
    have hc : ∀ r : v'.integer, PushedBall.restrictPoint Q v'.integer r ∈ G.subringResidueIn := fun r => by
      show Q (r : K) ∈ G.subringResidueIn
      refine G.mem_subringResidueIn.2 ⟨hg _ (G.valuation_coe_integer_le_one r), hres _ ?_⟩
      rw [hQ' (r : K)]
      exact_mod_cast r.2
    refine MvPolynomial.eval₂_mem (s := G.subringResidueIn) (fun m _ => hc _) fun i => G.mem_subringResidueIn.2 ⟨G.C_baseConstants_mem _, ?_⟩
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact le_sup_right (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField G.P₀) (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩)
  rw [hj4, hval]
  have hadm := isAdmissible_pointAway (U := U) hQ' (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (G.α₀ (e i))) hUn
  unfold pointAway at hadm ⊢
  refine hM G hγ hle hg' Q (fun r => hg _ (G.valuation_coe_integer_le_one r)) hl _ (fun o => ?_) hadm
  cases o with
  | none => exact (G.inv_mem_subringResidueIn hUm hUn).1
  | some i => exact G.C_baseConstants_mem _

end GaussPointContext

end Desingularization.LogResolution.AdditiveWords.HenselianValues
