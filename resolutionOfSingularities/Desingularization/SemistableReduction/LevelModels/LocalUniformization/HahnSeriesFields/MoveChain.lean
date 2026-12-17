import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IntegersToAdmissibleSubring
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {v : AbsoluteValue K ℝ} {N : ℕ}
  {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F]

theorem isMove_not_swap (T : GaussPointFamily k E v N) {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F}
    (h : T.IsMove b a Q Q') : T.IsMove (!b) a Q' Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  have hsa : ∀ i, T.Φ.symm (T.a i) = T.a i := fun i => by
    conv_lhs => rw [← T.Φ_a i]
    exact T.Φ.symm_apply_apply _
  cases b
  · refine ⟨j.comp (T.Φ.symm : E →ₐ[k] E), fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
    · show ‖j (T.Φ.symm x)‖ = ‖x‖
      rw [h1]; have := T.norm_Φ (T.Φ.symm x); rwa [AlgEquiv.apply_symm_apply, eq_comm] at this
    · show j (T.Φ.symm (T.ι f)) = Q' f
      rw [h4]; rfl
    · show j (T.Φ.symm (T.a i)) = a i
      rw [hsa, h3]
    · show Q f = j (T.Φ.symm ((if (!false) = true then T.Φ else T.Φ.symm) (T.ι f)))
      simp [h2]
  · refine ⟨j.comp (T.Φ : E →ₐ[k] E), fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
    · show ‖j (T.Φ x)‖ = ‖x‖
      rw [h1, T.norm_Φ]
    · show j (T.Φ (T.ι f)) = Q' f
      rw [h4]; rfl
    · show j (T.Φ (T.a i)) = a i
      rw [T.Φ_a, h3]
    · show Q f = j (T.Φ ((if (!true) = true then T.Φ else T.Φ.symm) (T.ι f)))
      simp [h2]

theorem isMove_comp_algEquiv (T : GaussPointFamily k E v N) {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F}
    (h : T.IsMove b a Q Q') (γ : F ≃ₐ[k] F) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (ha : ∀ i, γ (a i) = a i) :
    T.IsMove b a ((γ : F →ₐ[k] F).comp Q) ((γ : F →ₐ[k] F).comp Q') := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨(γ : F →ₐ[k] F).comp j, fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · show ‖γ (j x)‖ = ‖x‖; rw [hγ, h1]
  · show γ (j (T.ι f)) = γ (Q f); rw [h2]
  · show γ (j (T.a i)) = a i; rw [h3, ha]
  · show γ (Q' f) = γ (j _); rw [h4]

end

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N) (i₀ : I) {M : ℕ} (α₀ : Fin (M * N) → κ)
  (dv : Fin N → κ)

noncomputable def blockConstants (j : Fin M) : Fin N → RealHahnSeriesField κ := fun m => RealHahnSeriesField.C (α₀ (finProdFinEquiv (j, m)))

def LetterMove : ((I × Bool) × Fin M) ⊕ Bool → (K →ₐ[k] RealHahnSeriesField κ) → (K →ₐ[k] RealHahnSeriesField κ) → Prop
  | .inl ((i, b), j), Q, Q' => (T i).IsMove b (blockConstants α₀ j) Q Q'
  | .inr b, Q, Q' => (T i₀).IsMove b (fun m => RealHahnSeriesField.C (dv m)) Q Q'

def MoveChain (OK : (K →ₐ[k] RealHahnSeriesField κ) → Prop) :
    List (((I × Bool) × Fin M) ⊕ Bool) → (K →ₐ[k] RealHahnSeriesField κ) → (K →ₐ[k] RealHahnSeriesField κ) → Prop
  | [], Q, Q' => Q' = Q
  | x :: l, Q, Q' => ∃ Q₁, OK Q₁ ∧ LetterMove T i₀ α₀ dv x Q Q₁ ∧ MoveChain OK l Q₁ Q'

def flipLetter : ((I × Bool) × Fin M) ⊕ Bool → ((I × Bool) × Fin M) ⊕ Bool
  | .inl ((i, b), j) => .inl ((i, !b), j)
  | .inr b => .inr (!b)

def inverseWord (l : List (((I × Bool) × Fin M) ⊕ Bool)) : List (((I × Bool) × Fin M) ⊕ Bool) :=
  (l.map flipLetter).reverse

variable {T i₀ α₀ dv}

theorem letterMove_flipLetter {x : ((I × Bool) × Fin M) ⊕ Bool} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}
    (h : LetterMove T i₀ α₀ dv x Q Q') : LetterMove T i₀ α₀ dv (flipLetter x) Q' Q := by
  rcases x with ⟨⟨i, b⟩, j⟩ | b
  · exact isMove_not_swap (T i) h
  · exact isMove_not_swap (T i₀) h

theorem moveChain_append {OK : (K →ₐ[k] RealHahnSeriesField κ) → Prop} (l₁ l₂ : List (((I × Bool) × Fin M) ⊕ Bool))
    (Q Q'' : K →ₐ[k] RealHahnSeriesField κ) : MoveChain T i₀ α₀ dv OK (l₁ ++ l₂) Q Q'' ↔
      ∃ Q', MoveChain T i₀ α₀ dv OK l₁ Q Q' ∧ MoveChain T i₀ α₀ dv OK l₂ Q' Q'' := by
  induction l₁ generalizing Q with
  | nil =>
    refine ⟨fun h => ⟨Q, rfl, h⟩, ?_⟩
    rintro ⟨Q', e, h⟩
    change Q' = Q at e
    subst e; exact h
  | cons x l ih =>
    constructor
    · rintro ⟨Q₁, hOK, hs, hc⟩
      obtain ⟨Q', h1, h2⟩ := (ih Q₁).1 hc
      exact ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
    · rintro ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
      exact ⟨Q₁, hOK, hs, (ih Q₁).2 ⟨Q', h1, h2⟩⟩

theorem moveChain_inverseWord {OK : (K →ₐ[k] RealHahnSeriesField κ) → Prop} :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] RealHahnSeriesField κ), OK Q →
      MoveChain T i₀ α₀ dv OK l Q Q' → MoveChain T i₀ α₀ dv OK (inverseWord l) Q' Q
  | [], Q, Q', _, h => by rw [h]; rfl
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK, hs, hc⟩ => by
    have ih := moveChain_inverseWord l Q₁ Q' hOK hc
    rw [inverseWord, List.map_cons, List.reverse_cons]
    exact (moveChain_append _ _ _ _).2 ⟨Q₁, ih, ⟨Q, hQ, letterMove_flipLetter hs, rfl⟩⟩

theorem moveChain_comp_algEquiv {OK : (K →ₐ[k] RealHahnSeriesField κ) → Prop} (γ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (hα : ∀ i, γ (RealHahnSeriesField.C (α₀ i)) = RealHahnSeriesField.C (α₀ i)) (hd : ∀ m, γ (RealHahnSeriesField.C (dv m)) = RealHahnSeriesField.C (dv m))
    (hOK : ∀ Q, OK Q → OK ((γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q)) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] RealHahnSeriesField κ),
      MoveChain T i₀ α₀ dv OK l Q Q' →
        MoveChain T i₀ α₀ dv OK l ((γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q) ((γ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q')
  | [], Q, Q', h => by rw [h]; rfl
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩ => by
    refine ⟨_, hOK _ hOK₁, ?_, moveChain_comp_algEquiv γ hγ hα hd hOK l Q₁ Q' hc⟩
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact isMove_comp_algEquiv (T i) hs γ hγ fun m => hα _
    · exact isMove_comp_algEquiv (T i₀) hs γ hγ hd

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
