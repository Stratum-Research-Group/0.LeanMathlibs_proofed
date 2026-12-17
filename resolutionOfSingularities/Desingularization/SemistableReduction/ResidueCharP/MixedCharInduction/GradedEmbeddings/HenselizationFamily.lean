import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding le_of_adjoinParams_le param_mem_of_adjoinParams_le isTranslate_of_gaussPointFamily_isMove gaussPointFamily gaussPointFamily_automorphism_embedding_apply gaussPointFamily_isMove_of_isTranslate autRestrict mem_adjoin_range_of_mem_adjoinParams normAbsoluteValue normAbsoluteValue_apply
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

noncomputable def normAbsoluteValue (K : IntermediateField k (OfResidueField κ)) : AbsoluteValue K ℝ where
  toFun f := ‖(f : OfResidueField κ)‖
  map_mul' x y := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (x : OfResidueField κ) y

theorem normAbsoluteValue_apply (K : IntermediateField k (OfResidueField κ)) (f : K) : normAbsoluteValue K f = ‖(f : OfResidueField κ)‖ := rfl

variable {K : IntermediateField k (OfResidueField κ)} {N : ℕ} {a : Fin N → OfResidueField κ}

theorem le_of_adjoinParams_le {E : IntermediateField k (OfResidueField κ)} (hKE : adjoinParams K a ≤ E) : K ≤ E := le_sup_left.trans hKE

theorem param_mem_of_adjoinParams_le {E : IntermediateField k (OfResidueField κ)} (hKE : adjoinParams K a ≤ E) (i : Fin N) : a i ∈ E :=
  hKE ((le_sup_right : adjoin k (range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩))

noncomputable def restrictHenselization (E : IntermediateField k (OfResidueField κ))
    (hE : (E : Set (OfResidueField κ)) = henselization (normValuation (OfResidueField κ)) (adjoinParams K a)) (Φ : ParameterFamily K a) : E ≃ₐ[k] E where
  toFun x := ⟨Φ.g x, by
    have : (Φ.g x) ∈ Φ.g '' henselization (normValuation (OfResidueField κ)) (adjoinParams K a) := ⟨x, by rw [← hE]; exact x.2, rfl⟩
    rw [Φ.hens_eq, ← hE] at this
    exact this⟩
  invFun x := ⟨Φ.g.symm x, by
    have : (x : OfResidueField κ) ∈ Φ.g '' henselization (normValuation (OfResidueField κ)) (adjoinParams K a) := by rw [Φ.hens_eq, ← hE]; exact x.2
    obtain ⟨y, hy, e⟩ := this
    rw [← e, AlgEquiv.symm_apply_apply]
    rw [← hE] at hy
    exact hy⟩
  left_inv x := Subtype.ext (Φ.g.symm_apply_apply x)
  right_inv x := Subtype.ext (Φ.g.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul Φ.g (x : OfResidueField κ) (y : OfResidueField κ))
  map_add' x y := Subtype.ext (map_add Φ.g (x : OfResidueField κ) (y : OfResidueField κ))
  commutes' c := Subtype.ext (Φ.g.commutes c)

theorem mem_adjoin_of_mem_adjoinParams {E : IntermediateField k (OfResidueField κ)} (hKE : adjoinParams K a ≤ E) (z : E)
    (hz : (z : OfResidueField κ) ∈ adjoinParams K a) :
    z ∈ IntermediateField.adjoin k (range (IntermediateField.inclusion (le_of_adjoinParams_le hKE)) ∪
      range fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) := by
  set M := (IntermediateField.adjoin k (range (IntermediateField.inclusion (le_of_adjoinParams_le hKE)) ∪
      range fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E))).map E.val with hM
  have h1 : adjoinParams K a ≤ M := by
    refine sup_le (fun f hf => ?_) ?_
    · exact ⟨⟨f, le_of_adjoinParams_le hKE hf⟩, subset_adjoin k _ (Or.inl ⟨⟨f, hf⟩, rfl⟩), rfl⟩
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨a i, param_mem_of_adjoinParams_le hKE i⟩, subset_adjoin k _ (Or.inr ⟨i, rfl⟩), rfl⟩
  obtain ⟨y, hy, e⟩ := h1 hz
  have : y = z := Subtype.ext e
  rwa [← this]

noncomputable def familyOfHenselization (E : IntermediateField k (OfResidueField κ))
    (hE : (E : Set (OfResidueField κ)) = henselization (normValuation (OfResidueField κ)) (adjoinParams K a)) (hKE : adjoinParams K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1) (Φ : ParameterFamily K a) : GaussPointFamily k E (normAbsoluteValue K) N where
  ι := IntermediateField.inclusion (le_of_adjoinParams_le hKE)
  a i := ⟨a i, param_mem_of_adjoinParams_le hKE i⟩
  Φ := restrictHenselization E hE Φ
  norm_ι f := rfl
  gauss := by
    refine ⟨fun j => ?_, fun f m => ?_⟩
    · change ‖a j‖ ≤ 1
      have := hG.1 j
      change ‖a j‖₊ = 1 at this
      rw [← coe_nnnorm, this]; simp
    · have h1 := hG.2 f m
      simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
      change ‖(K.val (f.coeff m))‖₊ ≤ ‖MvPolynomial.eval₂ (K.val : K →+* OfResidueField κ) a f‖₊ at h1
      have h2 : ((MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f : E) : OfResidueField κ) =
          MvPolynomial.eval₂ (K.val : K →+* OfResidueField κ) a f := by
        rw [show ((MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f : E) : OfResidueField κ) = (E.val : E →+* OfResidueField κ)
          (MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f) from rfl, MvPolynomial.eval₂_comp_left]
        rfl
      change ‖((IntermediateField.inclusion (le_of_adjoinParams_le hKE) (f.coeff m) : E) : OfResidueField κ)‖ ≤ ‖((MvPolynomial.eval₂
          ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) : K →+* E)
          (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f : E) : OfResidueField κ)‖
      rw [h2]
      exact_mod_cast h1
  dense := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨c, hc, hxc⟩ := hd x x.2 r hr
    refine ⟨⟨c, hKE hc⟩, ?_, mem_adjoin_of_mem_adjoinParams hKE _ hc⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hxc
  norm_Φ x := Φ.iso x
  Φ_a j := Subtype.ext (Φ.map_param j)

section
variable (E : IntermediateField k (OfResidueField κ)) (hE : (E : Set (OfResidueField κ)) = henselization (normValuation (OfResidueField κ)) (adjoinParams K a))
  (hKE : adjoinParams K a ≤ E) (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
  (hG : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1)

theorem familyOfHenselization_automorphism_embedding (Φ : ParameterFamily K a) (b : Bool) (f : K) :
    ((((if b then (familyOfHenselization E hE hKE hd hG Φ).Φ else (familyOfHenselization E hE hKE hd hG Φ).Φ.symm)
      ((familyOfHenselization E hE hKE hd hG Φ).ι f)) : E) : OfResidueField κ) = (if b then Φ.g else Φ.g.symm) f := by
  cases b <;> rfl

theorem familyOfHenselization_isMove_of_isTranslate {Φ : ParameterFamily K a} {b : Bool} {a' : Fin N → OfResidueField κ} {Q Q' : K →ₐ[k] OfResidueField κ}
    (h : Φ.IsTranslate b a' Q Q') : (familyOfHenselization E hE hKE hd hG Φ).IsMove b a' Q Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  refine ⟨(j : OfResidueField κ →ₐ[k] OfResidueField κ).comp E.val, fun x => hj1 x, fun f => hj2 f, fun i => hj3 i,
    fun f => ?_⟩
  rw [hj4]
  change _ = j (((((if b then (familyOfHenselization E hE hKE hd hG Φ).Φ else (familyOfHenselization E hE hKE hd hG Φ).Φ.symm)
      ((familyOfHenselization E hE hKE hd hG Φ).ι f)) : E) : OfResidueField κ))
  rw [familyOfHenselization_automorphism_embedding]

theorem isTranslate_of_familyOfHenselization_isMove (hext : ∀ σ : E →ₐ[k] OfResidueField κ, (∀ z, ‖σ z‖ = ‖(z : OfResidueField κ)‖) →
      ∃ j : OfResidueField κ ≃ₐ[k] OfResidueField κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z)
    {Φ : ParameterFamily K a} {b : Bool} {a' : Fin N → OfResidueField κ} {Q Q' : K →ₐ[k] OfResidueField κ}
    (h : (familyOfHenselization E hE hKE hd hG Φ).IsMove b a' Q Q') : Φ.IsTranslate b a' Q Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  obtain ⟨J, hJ1, hJ2⟩ := hext j hj1
  refine ⟨J, hJ1, fun f => (hJ2 _).trans (hj2 f), fun i => (hJ2 _).trans (hj3 i), fun f => ?_⟩
  rw [hj4, ← hJ2, familyOfHenselization_automorphism_embedding]

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
