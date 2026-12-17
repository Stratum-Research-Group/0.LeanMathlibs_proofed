import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveChain
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {I : Type*} {N : ℕ} {E : I → Type u}
  [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, GaussPointFamily k (E i) v N} {i₀ : I} {M : ℕ} {dv : Fin N → κ}

def IsPointWithResidueIn (P₀ : K →ₐ[k] RealHahnSeriesField κ) (α₀ : Fin (M * N) → κ) (Q : K →ₐ[k] RealHahnSeriesField κ) : Prop :=
  Q ∈ pointsOverValuation k κ v ∧ residueFieldImage Q ⊆ (residueFieldAdjoin P₀ α₀ : Set κ)

theorem mapsIntegersToAdmissibleSubring_of_moveChain (G : GaussPointContext k κ v v' (M * N)) (hH : ∀ i, (T i).HasHenselianShape)
    (ρ ρi : ValuationAtlases.EntireLetter k v' (RealHahnSeriesField κ) 1) {j₀ : Fin N}
    (hρ : ∀ b a' Q Q', Q ∈ pointsOverValuation k κ v → (T i₀).IsMove b a' Q Q' →
      Q' = (if b then ρ else ρi).act Q ![a' j₀]) (hdv : dv j₀ = G.t₀) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] RealHahnSeriesField κ),
      MoveChain T i₀ G.α₀ dv (IsPointWithResidueIn (v := v) G.P₀ G.α₀) l Q Q' → IsPointWithResidueIn (v := v) G.P₀ G.α₀ Q →
        G.MapsIntegersToAdmissibleSubring Q → G.MapsIntegersToAdmissibleSubring Q'
  | [], Q, Q', h, _, hg => by rw [h]; exact hg
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩, hQ, hg => by
    refine mapsIntegersToAdmissibleSubring_of_moveChain G hH ρ ρi hρ hdv l Q₁ Q' hc hOK₁ ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact G.mapsIntegersToAdmissibleSubring_of_isMove (T i) (hH i) b hQ.1 hg (fun f hf => hQ.2 ⟨f, hf, rfl⟩)
        (fun m => finProdFinEquiv (j, m)) hs
    · have e := hρ b _ Q Q₁ hQ.1 hs
      simp only [hdv] at e
      rw [e]
      exact G.mapsIntegersToAdmissibleSubring_act_C_lastConstant _ hQ.1 hg

variable (χ : I → (Fin N → RealHahnSeriesField κ) → RealHahnSeriesField κ) (α₀ : Fin (M * N) → κ)

noncomputable def letterWeight (b : Bool) : ((I × Bool) × Fin M) ⊕ Bool → RealHahnSeriesField κ
  | .inl ((i, b'), j) => if b' = b then χ i (blockConstants α₀ j) else 1
  | .inr _ => 1

noncomputable def prodLetterWeights (b : Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool)) : RealHahnSeriesField κ :=
  (l.map (letterWeight χ α₀ b)).prod

theorem prodLetterWeights_eq_of_isBalanced {sh : List (((I × Bool) × Fin M) ⊕ Bool)} (h : IsBalanced sh) :
    prodLetterWeights χ α₀ true sh = prodLetterWeights χ α₀ false sh := by
  have e : (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).map
      (letterWeight χ α₀ true) = sh.map (letterWeight χ α₀ false) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b <;> rfl
    · rfl
  rw [prodLetterWeights, prodLetterWeights, ← e]
  exact ((h.map (letterWeight χ α₀ true)).prod_eq).symm

variable {χ α₀}

theorem moveChain_apply_mul_prodLetterWeights {OK : (K →ₐ[k] RealHahnSeriesField κ) → Prop} (hOK : ∀ Q, OK Q → Q ∈ pointsOverValuation k κ v) {f : K}
    (hχ : ∀ i, ∀ Q ∈ pointsOverValuation k κ v, ∀ a' Q', (T i).IsMove true a' Q Q' → Q' f = Q f * χ i a')
    (hΦ : (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] RealHahnSeriesField κ), Q ∈ pointsOverValuation k κ v →
      MoveChain T i₀ α₀ dv OK l Q Q' →
        Q' f * prodLetterWeights χ α₀ false l = Q f * prodLetterWeights χ α₀ true l ∧ (f ≠ 0 → prodLetterWeights χ α₀ true l ≠ 0)
  | [], Q, Q', _, h => by
    rw [show Q' = Q from h]; simp [prodLetterWeights]
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK₁, hs, hc⟩ => by
    have hQ₁ := hOK _ hOK₁
    obtain ⟨ih1, ih2⟩ := moveChain_apply_mul_prodLetterWeights hOK hχ hΦ l Q₁ Q' hQ₁ hc
    have hne : ∀ P ∈ pointsOverValuation k κ v, f ≠ 0 → P f ≠ 0 := fun P hP hf e => by
      have := hP f; rw [e, norm_zero] at this
      exact hf ((map_eq_zero v).1 this.symm)
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b
      · have e := hχ i Q₁ hQ₁ _ _ (isMove_not_swap (T i) hs)
        simp only [prodLetterWeights, List.map_cons, List.prod_cons, letterWeight, if_true, if_false] at ih1 ih2 ⊢
        simp only [Bool.false_eq_true, if_false, one_mul] at ih2 ⊢
        refine ⟨?_, ih2⟩
        rw [e, mul_left_comm, ih1]; ring
      · have e := hχ i Q hQ _ _ hs
        simp only [prodLetterWeights, List.map_cons, List.prod_cons, letterWeight] at ih1 ih2 ⊢
        simp only [Bool.true_eq_false, if_false, if_true, one_mul] at ih2 ⊢
        refine ⟨by rw [ih1, e]; ring, fun hf => mul_ne_zero ?_ (ih2 hf)⟩
        intro h0
        exact hne Q₁ hQ₁ hf (by rw [e, h0, mul_zero])
    · obtain ⟨jj, -, h2, -, h4⟩ := hs
      have hΦs : (T i₀).Φ.symm ((T i₀).ι f) = (T i₀).ι f := by
        conv_lhs => rw [← hΦ]
        exact (T i₀).Φ.symm_apply_apply _
      have e : Q₁ f = Q f := by
        rw [h4, ← h2]; cases b
        · simp only [Bool.false_eq_true, if_false]; rw [hΦs]
        · simp only [if_true]; rw [hΦ]
      simp only [prodLetterWeights, List.map_cons, List.prod_cons, letterWeight, one_mul] at ih1 ih2 ⊢
      exact ⟨by rw [ih1, e], ih2⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
