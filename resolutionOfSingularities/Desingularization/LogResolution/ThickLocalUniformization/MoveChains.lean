import Desingularization.LogResolution.ThickLocalUniformization.SubringResidue
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {v : AbsoluteValue K ℝ} {N : ℕ}
  {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F]

theorem isTransformedEmbedding_symm (T : Desingularization.AbsorbingWords.GaussFamily k E v N) {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F}
    (h : T.IsTransformedEmbedding b a Q Q') : T.IsTransformedEmbedding (!b) a Q' Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  have hsa : ∀ i, T.Φ.symm (T.a i) = T.a i := fun i => by
    conv_lhs => rw [← T.Φ_a i]
    exact T.Φ.symm_apply_apply _
  cases b
  · refine ⟨j.comp (T.Φ.symm : E →ₐ[k] E), fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
    · show ‖j (T.Φ.symm x)‖ = ‖x‖
      rw [h1]
      have := T.norm_Φ (T.Φ.symm x)
      rwa [AlgEquiv.apply_symm_apply, eq_comm] at this
    · show j (T.Φ.symm (T.ι f)) = Q' f
      rw [h4]
      rfl
    · show j (T.Φ.symm (T.a i)) = a i
      rw [hsa, h3]
    · show Q f = j (T.Φ.symm ((if (!false) = true then T.Φ else T.Φ.symm) (T.ι f)))
      simp [h2]
  · refine ⟨j.comp (T.Φ : E →ₐ[k] E), fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
    · show ‖j (T.Φ x)‖ = ‖x‖
      rw [h1, T.norm_Φ]
    · show j (T.Φ (T.ι f)) = Q' f
      rw [h4]
      rfl
    · show j (T.Φ (T.a i)) = a i
      rw [T.Φ_a, h3]
    · show Q f = j (T.Φ ((if (!true) = true then T.Φ else T.Φ.symm) (T.ι f)))
      simp [h2]

theorem isTransformedEmbedding_comp_isometry (T : Desingularization.AbsorbingWords.GaussFamily k E v N) {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F}
    (h : T.IsTransformedEmbedding b a Q Q') (γ : F ≃ₐ[k] F) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (ha : ∀ i, γ (a i) = a i) :
    T.IsTransformedEmbedding b a ((γ : F →ₐ[k] F).comp Q) ((γ : F →ₐ[k] F).comp Q') := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨(γ : F →ₐ[k] F).comp j, fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · show ‖γ (j x)‖ = ‖x‖
    rw [hγ, h1]
  · show γ (j (T.ι f)) = γ (Q f)
    rw [h2]
  · show γ (j (T.a i)) = a i
    rw [h3, ha]
  · show γ (Q' f) = γ (j _)
    rw [h4]

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (i₀ : I) {M : ℕ} (α₀ : Fin (M * N) → κ)
  (dv : Fin N → κ)

noncomputable def blockConstants (j : Fin M) : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ := fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ (finProdFinEquiv (j, m)))

def IsLetterMove : ((I × Bool) × Fin M) ⊕ Bool → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop
  | .inl ((i, b), j), Q, Q' => (T i).IsTransformedEmbedding b (blockConstants α₀ j) Q Q'
  | .inr b, Q, Q' => (T i₀).IsTransformedEmbedding b (fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) Q Q'

def MoveChain (OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop) :
    List (((I × Bool) × Fin M) ⊕ Bool) → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop
  | [], Q, Q' => Q' = Q
  | x :: l, Q, Q' => ∃ Q₁, OK Q₁ ∧ IsLetterMove T i₀ α₀ dv x Q Q₁ ∧ MoveChain OK l Q₁ Q'

def invLetter : ((I × Bool) × Fin M) ⊕ Bool → ((I × Bool) × Fin M) ⊕ Bool
  | .inl ((i, b), j) => .inl ((i, !b), j)
  | .inr b => .inr (!b)

def invWord (l : List (((I × Bool) × Fin M) ⊕ Bool)) : List (((I × Bool) × Fin M) ⊕ Bool) :=
  (l.map invLetter).reverse

variable {T i₀ α₀ dv}

theorem isLetterMove_invLetter {x : ((I × Bool) × Fin M) ⊕ Bool} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsLetterMove T i₀ α₀ dv x Q Q') : IsLetterMove T i₀ α₀ dv (invLetter x) Q' Q := by
  rcases x with ⟨⟨i, b⟩, j⟩ | b
  · exact isTransformedEmbedding_symm (T i) h
  · exact isTransformedEmbedding_symm (T i₀) h

theorem moveChain_append {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} (l₁ l₂ : List (((I × Bool) × Fin M) ⊕ Bool))
    (Q Q'' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : MoveChain T i₀ α₀ dv OK (l₁ ++ l₂) Q Q'' ↔
      ∃ Q', MoveChain T i₀ α₀ dv OK l₁ Q Q' ∧ MoveChain T i₀ α₀ dv OK l₂ Q' Q'' := by
  induction l₁ generalizing Q with
  | nil =>
    refine ⟨fun h => ⟨Q, rfl, h⟩, ?_⟩
    rintro ⟨Q', e, h⟩
    change Q' = Q at e
    subst e
    exact h
  | cons x l ih =>
    constructor
    · rintro ⟨Q₁, hOK, hs, hc⟩
      obtain ⟨Q', h1, h2⟩ := (ih Q₁).1 hc
      exact ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
    · rintro ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
      exact ⟨Q₁, hOK, hs, (ih Q₁).2 ⟨Q', h1, h2⟩⟩

theorem moveChain_invWord {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), OK Q →
      MoveChain T i₀ α₀ dv OK l Q Q' → MoveChain T i₀ α₀ dv OK (invWord l) Q' Q
  | [], Q, Q', _, h => by rw [h]; rfl
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK, hs, hc⟩ => by
    have ih := moveChain_invWord l Q₁ Q' hOK hc
    rw [invWord, List.map_cons, List.reverse_cons]
    exact (moveChain_append _ _ _ _).2 ⟨Q₁, ih, ⟨Q, hQ, isLetterMove_invLetter hs, rfl⟩⟩

theorem moveChain_map {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (hα : ∀ i, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) (hd : ∀ m, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) = Desingularization.AbsorbingWords.RealHahnSeries.C (dv m))
    (hOK : ∀ Q, OK Q → OK ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q)) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
      MoveChain T i₀ α₀ dv OK l Q Q' →
        MoveChain T i₀ α₀ dv OK l ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q')
  | [], Q, Q', h => by rw [h]; rfl
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩ => by
    refine ⟨_, hOK _ hOK₁, ?_, moveChain_map γ hγ hα hd hOK l Q₁ Q' hc⟩
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact isTransformedEmbedding_comp_isometry (T i) hs γ hγ fun m => hα _
    · exact isTransformedEmbedding_comp_isometry (T i₀) hs γ hγ hd

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
