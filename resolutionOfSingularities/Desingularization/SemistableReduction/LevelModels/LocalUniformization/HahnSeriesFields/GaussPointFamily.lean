import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BalancedWordSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BasePointStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TypeStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupCommutator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SolvableTorsionNilpotent
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)]

noncomputable def normAbsoluteValue (K : IntermediateField k (RealHahnSeriesField κ)) : AbsoluteValue K ℝ where
  toFun f := ‖(f : RealHahnSeriesField κ)‖
  map_mul' x y := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (x : RealHahnSeriesField κ) y

theorem normAbsoluteValue_apply (K : IntermediateField k (RealHahnSeriesField κ)) (f : K) : normAbsoluteValue K f = ‖(f : RealHahnSeriesField κ)‖ := rfl

variable {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ} {a : Fin N → RealHahnSeriesField κ}

theorem le_of_adjoinParams_le {E : IntermediateField k (RealHahnSeriesField κ)} (hKE : adjoinParams K a ≤ E) : K ≤ E :=
  le_sup_left.trans hKE

theorem param_mem_of_adjoinParams_le {E : IntermediateField k (RealHahnSeriesField κ)} (hKE : adjoinParams K a ≤ E) (i : Fin N) : a i ∈ E :=
  hKE ((le_sup_right : adjoin k (range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩))

noncomputable def autRestrict (E : IntermediateField k (RealHahnSeriesField κ))
    (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a)) (Φ : ParameterFamily K a) : E ≃ₐ[k] E where
  toFun x := ⟨Φ.g x, by
    have : (Φ.g x) ∈ Φ.g '' henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a) := ⟨x, by rw [← hE]; exact x.2, rfl⟩
    rw [Φ.hens_eq, ← hE] at this
    exact this⟩
  invFun x := ⟨Φ.g.symm x, by
    have : (x : RealHahnSeriesField κ) ∈ Φ.g '' henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a) := by rw [Φ.hens_eq, ← hE]; exact x.2
    obtain ⟨y, hy, e⟩ := this
    rw [← e, AlgEquiv.symm_apply_apply]
    rw [← hE] at hy
    exact hy⟩
  left_inv x := Subtype.ext (Φ.g.symm_apply_apply x)
  right_inv x := Subtype.ext (Φ.g.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul Φ.g (x : RealHahnSeriesField κ) (y : RealHahnSeriesField κ))
  map_add' x y := Subtype.ext (map_add Φ.g (x : RealHahnSeriesField κ) (y : RealHahnSeriesField κ))
  commutes' c := Subtype.ext (Φ.g.commutes c)

theorem autRestrict_apply (E : IntermediateField k (RealHahnSeriesField κ))
    (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a)) (Φ : ParameterFamily K a) (x : E) :
    ((autRestrict E hE Φ x : E) : RealHahnSeriesField κ) = Φ.g x := rfl

theorem autRestrict_symm_apply (E : IntermediateField k (RealHahnSeriesField κ))
    (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a)) (Φ : ParameterFamily K a) (x : E) :
    (((autRestrict E hE Φ).symm x : E) : RealHahnSeriesField κ) = Φ.g.symm x := rfl

theorem mem_adjoin_range_of_mem_adjoinParams {E : IntermediateField k (RealHahnSeriesField κ)} (hKE : adjoinParams K a ≤ E) (z : E)
    (hz : (z : RealHahnSeriesField κ) ∈ adjoinParams K a) :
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

noncomputable def gaussPointFamily (E : IntermediateField k (RealHahnSeriesField κ))
    (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a)) (hKE : adjoinParams K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (RealHahnSeriesField κ)) K.val a 1) (Φ : ParameterFamily K a) : GaussPointFamily k E (normAbsoluteValue K) N where
  ι := IntermediateField.inclusion (le_of_adjoinParams_le hKE)
  a i := ⟨a i, param_mem_of_adjoinParams_le hKE i⟩
  Φ := autRestrict E hE Φ
  norm_ι f := rfl
  gauss := by
    refine ⟨fun j => ?_, fun f m => ?_⟩
    · change ‖a j‖ ≤ 1
      have := hG.1 j
      change ‖a j‖₊ = 1 at this
      rw [← coe_nnnorm, this]; simp
    · have h1 := hG.2 f m
      simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
      change ‖(K.val (f.coeff m))‖₊ ≤ ‖MvPolynomial.eval₂ (K.val : K →+* RealHahnSeriesField κ) a f‖₊ at h1
      have h2 : ((MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f : E) : RealHahnSeriesField κ) =
          MvPolynomial.eval₂ (K.val : K →+* RealHahnSeriesField κ) a f := by
        rw [show ((MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f : E) : RealHahnSeriesField κ) = (E.val : E →+* RealHahnSeriesField κ)
          (MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f) from rfl, MvPolynomial.eval₂_comp_left]
        rfl
      change ‖((IntermediateField.inclusion (le_of_adjoinParams_le hKE) (f.coeff m) : E) : RealHahnSeriesField κ)‖ ≤
        ‖((MvPolynomial.eval₂
          ((IntermediateField.inclusion (le_of_adjoinParams_le hKE) : K →ₐ[k] E) : K →+* E)
          (fun i => (⟨a i, param_mem_of_adjoinParams_le hKE i⟩ : E)) f : E) : RealHahnSeriesField κ)‖
      rw [h2]
      exact_mod_cast h1
  dense := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨c, hc, hxc⟩ := hd x x.2 r hr
    refine ⟨⟨c, hKE hc⟩, ?_, mem_adjoin_range_of_mem_adjoinParams hKE _ hc⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hxc
  norm_Φ x := Φ.iso x
  Φ_a j := Subtype.ext (Φ.map_param j)

section
variable (E : IntermediateField k (RealHahnSeriesField κ)) (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a))
  (hKE : adjoinParams K a ≤ E) (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
  (hG : IsGaussTuple (normValuation (RealHahnSeriesField κ)) K.val a 1)

theorem gaussPointFamily_automorphism_embedding_apply (Φ : ParameterFamily K a) (b : Bool) (f : K) :
    ((((if b then (gaussPointFamily E hE hKE hd hG Φ).Φ else (gaussPointFamily E hE hKE hd hG Φ).Φ.symm)
      ((gaussPointFamily E hE hKE hd hG Φ).ι f)) : E) : RealHahnSeriesField κ) = (if b then Φ.g else Φ.g.symm) f := by
  cases b <;> rfl

theorem gaussPointFamily_isMove_of_isTranslate {Φ : ParameterFamily K a} {b : Bool} {a' : Fin N → RealHahnSeriesField κ} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}
    (h : Φ.IsTranslate b a' Q Q') : (gaussPointFamily E hE hKE hd hG Φ).IsMove b a' Q Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  refine ⟨(j : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp E.val, fun x => hj1 x, fun f => hj2 f, fun i => hj3 i,
    fun f => ?_⟩
  rw [hj4]
  change _ = j (((((if b then (gaussPointFamily E hE hKE hd hG Φ).Φ else (gaussPointFamily E hE hKE hd hG Φ).Φ.symm)
      ((gaussPointFamily E hE hKE hd hG Φ).ι f)) : E) : RealHahnSeriesField κ))
  rw [gaussPointFamily_automorphism_embedding_apply]

theorem isTranslate_of_gaussPointFamily_isMove (hext : ∀ σ : E →ₐ[k] RealHahnSeriesField κ, (∀ z, ‖σ z‖ = ‖(z : RealHahnSeriesField κ)‖) →
      ∃ j : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z)
    {Φ : ParameterFamily K a} {b : Bool} {a' : Fin N → RealHahnSeriesField κ} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}
    (h : (gaussPointFamily E hE hKE hd hG Φ).IsMove b a' Q Q') : Φ.IsTranslate b a' Q Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  obtain ⟨J, hJ1, hJ2⟩ := hext j hj1
  refine ⟨J, hJ1, fun f => (hJ2 _).trans (hj2 f), fun i => (hJ2 _).trans (hj3 i), fun f => ?_⟩
  rw [hj4, ← hJ2, gaussPointFamily_automorphism_embedding_apply]

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
