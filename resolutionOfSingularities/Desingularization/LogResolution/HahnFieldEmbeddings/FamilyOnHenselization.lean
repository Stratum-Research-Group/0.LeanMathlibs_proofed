import Desingularization.LogResolution.HahnFieldEmbeddings.BalancedWord
import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

noncomputable def normAbsoluteValue (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : AbsoluteValue K ℝ where
  toFun f := ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖
  map_mul' x y := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (x : Desingularization.AbsorbingWords.RealHahnSeries κ) y

theorem normAbsoluteValue_apply (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (f : K) : normAbsoluteValue K f = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := rfl

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem le_of_adjoinTuple_le {E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hKE : adjoinTuple K a ≤ E) : K ≤ E := le_sup_left.trans hKE

theorem tuple_mem_of_adjoinTuple_le {E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hKE : adjoinTuple K a ≤ E) (i : Fin N) : a i ∈ E :=
  hKE ((le_sup_right : adjoin k (range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩))

noncomputable def restrictAlgEquiv (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (Φ : AutomorphismFamily κg K a) : E ≃ₐ[k] E where
  toFun x := ⟨Φ.g x, by
    have : (Φ.g x) ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := ⟨x, by rw [← hE]; exact x.2, rfl⟩
    rw [Φ.hens_eq, ← hE] at this
    exact this⟩
  invFun x := ⟨Φ.g.symm x, by
    have : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := by rw [Φ.hens_eq, ← hE]; exact x.2
    obtain ⟨y, hy, e⟩ := this
    rw [← e, AlgEquiv.symm_apply_apply]
    rw [← hE] at hy
    exact hy⟩
  left_inv x := Subtype.ext (Φ.g.symm_apply_apply x)
  right_inv x := Subtype.ext (Φ.g.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul Φ.g (x : Desingularization.AbsorbingWords.RealHahnSeries κ) (y : Desingularization.AbsorbingWords.RealHahnSeries κ))
  map_add' x y := Subtype.ext (map_add Φ.g (x : Desingularization.AbsorbingWords.RealHahnSeries κ) (y : Desingularization.AbsorbingWords.RealHahnSeries κ))
  commutes' c := Subtype.ext (Φ.g.commutes c)

theorem restrictAlgEquiv_apply (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (Φ : AutomorphismFamily κg K a) (x : E) :
    ((restrictAlgEquiv E hE Φ x : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) = Φ.g x := rfl

theorem restrictAlgEquiv_symm_apply (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (Φ : AutomorphismFamily κg K a) (x : E) :
    (((restrictAlgEquiv E hE Φ).symm x : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) = Φ.g.symm x := rfl

theorem mem_adjoin_of_mem_adjoinTuple {E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hKE : adjoinTuple K a ≤ E) (z : E)
    (hz : (z : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K a) :
    z ∈ IntermediateField.adjoin k (range (IntermediateField.inclusion (le_of_adjoinTuple_le hKE)) ∪
      range fun i => (⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩ : E)) := by
  set M := (IntermediateField.adjoin k (range (IntermediateField.inclusion (le_of_adjoinTuple_le hKE)) ∪
      range fun i => (⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩ : E))).map E.val with hM
  have h1 : adjoinTuple K a ≤ M := by
    refine sup_le (fun f hf => ?_) ?_
    · exact ⟨⟨f, le_of_adjoinTuple_le hKE hf⟩, subset_adjoin k _ (Or.inl ⟨⟨f, hf⟩, rfl⟩), rfl⟩
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩, subset_adjoin k _ (Or.inr ⟨i, rfl⟩), rfl⟩
  obtain ⟨y, hy, e⟩ := h1 hz
  have : y = z := Subtype.ext e
  rwa [← this]

noncomputable def familyOnHenselization (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (hKE : adjoinTuple K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (Φ : AutomorphismFamily κg K a) : Desingularization.AbsorbingWords.GaussFamily k E (normAbsoluteValue K) N where
  ι := IntermediateField.inclusion (le_of_adjoinTuple_le hKE)
  a i := ⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩
  Φ := restrictAlgEquiv E hE Φ
  norm_ι f := rfl
  gauss := by
    refine ⟨fun j => ?_, fun f m => ?_⟩
    · change ‖a j‖ ≤ 1
      have := hG.1 j
      change ‖a j‖₊ = 1 at this
      rw [← coe_nnnorm, this]; simp
    · have h1 := hG.2 f m
      simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
      change ‖(K.val (f.coeff m))‖₊ ≤ ‖MvPolynomial.eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a f‖₊ at h1
      have h2 : ((MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinTuple_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩ : E)) f : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) =
          MvPolynomial.eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a f := by
        rw [show ((MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinTuple_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩ : E)) f : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) = (E.val : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ)
          (MvPolynomial.eval₂ ((IntermediateField.inclusion (le_of_adjoinTuple_le hKE) : K →ₐ[k] E) :
          K →+* E) (fun i => (⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩ : E)) f) from rfl, MvPolynomial.eval₂_comp_left]
        rfl
      change ‖((IntermediateField.inclusion (le_of_adjoinTuple_le hKE) (f.coeff m) : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ ‖((MvPolynomial.eval₂
          ((IntermediateField.inclusion (le_of_adjoinTuple_le hKE) : K →ₐ[k] E) : K →+* E)
          (fun i => (⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩ : E)) f : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖
      rw [h2]
      exact_mod_cast h1
  dense := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨c, hc, hxc⟩ := hd x x.2 r hr
    refine ⟨⟨c, hKE hc⟩, ?_, mem_adjoin_of_mem_adjoinTuple hKE _ hc⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hxc
  norm_Φ x := Φ.iso x
  Φ_a j := Subtype.ext (Φ.apply_param_eq j)

section
variable (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a))
  (hKE : adjoinTuple K a ≤ E) (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε)
  (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)

theorem familyOnHenselization_aut_embedding_apply (Φ : AutomorphismFamily κg K a) (b : Bool) (f : K) :
    ((((if b then (familyOnHenselization E hE hKE hd hG Φ).Φ else (familyOnHenselization E hE hKE hd hG Φ).Φ.symm)
      ((familyOnHenselization E hE hKE hd hG Φ).ι f)) : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) = (if b then Φ.g else Φ.g.symm) f := by
  cases b <;> rfl

theorem isTransformedEmbedding_of_movesTo {Φ : AutomorphismFamily κg K a} {b : Bool} {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : Φ.MovesTo b a' Q Q') : (familyOnHenselization E hE hKE hd hG Φ).IsTransformedEmbedding b a' Q Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  refine ⟨(j : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp E.val, fun x => hj1 x, fun f => hj2 f, fun i => hj3 i,
    fun f => ?_⟩
  rw [hj4]
  change _ = j (((((if b then (familyOnHenselization E hE hKE hd hG Φ).Φ else (familyOnHenselization E hE hKE hd hG Φ).Φ.symm)
      ((familyOnHenselization E hE hKE hd hG Φ).ι f)) : E) : Desingularization.AbsorbingWords.RealHahnSeries κ))
  rw [familyOnHenselization_aut_embedding_apply]

theorem movesTo_of_isTransformedEmbedding (hext : ∀ σ : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) →
      ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z)
    {Φ : AutomorphismFamily κg K a} {b : Bool} {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : (familyOnHenselization E hE hKE hd hG Φ).IsTransformedEmbedding b a' Q Q') : Φ.MovesTo b a' Q Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  obtain ⟨J, hJ1, hJ2⟩ := hext j hj1
  refine ⟨J, hJ1, fun f => (hJ2 _).trans (hj2 f), fun i => (hJ2 _).trans (hj3 i), fun f => ?_⟩
  rw [hj4, ← hJ2, familyOnHenselization_aut_embedding_apply]

end

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
