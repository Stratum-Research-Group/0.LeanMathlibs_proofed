import Desingularization.SemistableReduction.EquivariantFamilies.MoveChains
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MoveChain
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {I : Type*} {N : ℕ} {E : I → Type u}
  [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {i₀ : I} {M : ℕ} {dv : Fin N → κ}

def IsOverWithResidues (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin (M * N) → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v ∧ Desingularization.AbsorbingWords.residueFieldImage Q ⊆ (residueBoundField P₀ α₀ : Set κ)

theorem mapsIntegerToAdmissible_of_isMoveChain (G : GaussPointContext k κ v v' (M * N)) (hH : ∀ i, (T i).IsHenselianGenerated)
    (ρ ρi : FormalFlows.HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) {j₀ : Fin N}
    (hρ : ∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then ρ else ρi).act Q ![a' j₀]) (hdv : dv j₀ = G.t₀) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
      IsMoveChain T i₀ G.α₀ dv (IsOverWithResidues (v := v) G.P₀ G.α₀) l Q Q' → IsOverWithResidues (v := v) G.P₀ G.α₀ Q →
        G.MapsIntegerToAdmissible Q → G.MapsIntegerToAdmissible Q'
  | [], Q, Q', h, _, hg => by rw [h]; exact hg
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩, hQ, hg => by
    refine mapsIntegerToAdmissible_of_isMoveChain G hH ρ ρi hρ hdv l Q₁ Q' hc hOK₁ ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact G.mapsIntegerToAdmissible_of_isTransformedEmbedding (T i) (hH i) b hQ.1 hg (fun f hf => hQ.2 ⟨f, hf, rfl⟩)
        (fun m => finProdFinEquiv (j, m)) hs
    · have e := hρ b _ Q Q₁ hQ.1 hs
      simp only [hdv] at e
      rw [e]
      exact G.mapsIntegerToAdmissible_act _ hQ.1 hg

variable (χ : I → (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin (M * N) → κ)

noncomputable def letterWeight (b : Bool) : ((I × Bool) × Fin M) ⊕ Bool → Desingularization.AbsorbingWords.RealHahnSeries κ
  | .inl ((i, b'), j) => if b' = b then χ i (blockConstants α₀ j) else 1
  | .inr _ => 1

noncomputable def wordWeight (b : Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool)) : Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (l.map (letterWeight χ α₀ b)).prod

theorem wordWeight_true_eq_false_of_isBalanced {sh : List (((I × Bool) × Fin M) ⊕ Bool)} (h : IsBalanced sh) :
    wordWeight χ α₀ true sh = wordWeight χ α₀ false sh := by
  have e : (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).map
      (letterWeight χ α₀ true) = sh.map (letterWeight χ α₀ false) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b <;> rfl
    · rfl
  rw [wordWeight, wordWeight, ← e]
  exact ((h.map (letterWeight χ α₀ true)).prod_eq).symm

variable {χ α₀}

theorem mul_wordWeight_of_isMoveChain {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} (hOK : ∀ Q, OK Q → Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) {f : K}
    (hχ : ∀ i, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q', (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ i a')
    (hΦ : (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v →
      IsMoveChain T i₀ α₀ dv OK l Q Q' →
        Q' f * wordWeight χ α₀ false l = Q f * wordWeight χ α₀ true l ∧ (f ≠ 0 → wordWeight χ α₀ true l ≠ 0)
  | [], Q, Q', _, h => by
    rw [show Q' = Q from h]; simp [wordWeight]
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK₁, hs, hc⟩ => by
    have hQ₁ := hOK _ hOK₁
    obtain ⟨ih1, ih2⟩ := mul_wordWeight_of_isMoveChain hOK hχ hΦ l Q₁ Q' hQ₁ hc
    have hne : ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ v, f ≠ 0 → P f ≠ 0 := fun P hP hf e => by
      have := hP f; rw [e, norm_zero] at this
      exact hf ((map_eq_zero v).1 this.symm)
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b
      · have e := hχ i Q₁ hQ₁ _ _ (isTransformedEmbedding_symm_not (T i) hs)
        simp only [wordWeight, List.map_cons, List.prod_cons, letterWeight, if_true, if_false] at ih1 ih2 ⊢
        simp only [Bool.false_eq_true, if_false, one_mul] at ih2 ⊢
        refine ⟨?_, ih2⟩
        rw [e, mul_left_comm, ih1]; ring
      · have e := hχ i Q hQ _ _ hs
        simp only [wordWeight, List.map_cons, List.prod_cons, letterWeight] at ih1 ih2 ⊢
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
      simp only [wordWeight, List.map_cons, List.prod_cons, letterWeight, one_mul] at ih1 ih2 ⊢
      exact ⟨by rw [ih1, e], ih2⟩

end

end Desingularization.SemistableReduction.EquivariantActions.MoveChain
