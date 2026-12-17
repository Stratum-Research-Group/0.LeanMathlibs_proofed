import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationAtlas
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Classical

abbrev Word (n e M : ℕ) := List (Fin n × (Fin e → Fin M → ℤ))

def evalWord {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X) (w : Word n e M)
    (z : Fin M → F) (Q : X) : X :=
  w.foldl (fun Q l => act l.1 (fun i => ∑ m, (l.2 i m : F) * z m) Q) Q

structure WordRelationSystem (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (F : Type u) [NormedField F] [Algebra k F] (n e M M' D : ℕ) where
  ℓ : Fin n → EntireLetter k v F e
  ne : ℕ
  E₁ : Fin ne → Word n e M
  E₂ : Fin ne → Word n e M
  E_len : ∀ r, (E₁ r).length ≤ D ∧ (E₂ r).length ≤ D
  E_eq : ∀ r P z, IsIsometricPoint v P → (∀ m, ‖z m‖ ≤ 1) →
    evalWord (fun i s Q => (ℓ i).act Q s) (E₁ r) z P = evalWord (fun i s Q => (ℓ i).act Q s) (E₂ r) z P
  nr : ℕ
  N₁ : Fin nr → Word n e (M + M')
  N₂ : Fin nr → Word n e (M + M')
  N_len : ∀ r, (N₁ r).length ≤ D ∧ (N₂ r).length ≤ D
  q : ℕ
  q_pos : 0 < q
  Lo : Fin nr → Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer)
  Lo_deg : ∀ r l, ∀ d ∈ (Lo r l).support, d.degree < q ∧ ((Lo r l).coeff d).totalDegree + d.degree ≤ q
  θ : ℝ≥0
  θ_lt : θ < 1
  P₀ : K →ₐ[k] F
  P₀_iso : IsIsometricPoint v P₀
  z₀ : Fin M → F
  gauss : IsGaussPoint (restrictPoint P₀ v.integer) z₀
  near : ∀ r (z' : Fin M' → F), (∀ l, z' l ^ q + eval₂ (evalPoint (restrictPoint P₀ v.integer) z₀) z' (Lo r l) = 0) → ∀ f,
    ‖evalWord (fun i s Q => (ℓ i).act Q s) (N₁ r) (Fin.append z₀ z') P₀ f -
      evalWord (fun i s Q => (ℓ i).act Q s) (N₂ r) (Fin.append z₀ z') P₀ f‖₊ ≤ θ * v f

def ExistsChartTowerInducingWords : Prop := ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
  (𝒜 : ValuationAtlas k K v) (n e M M' D : ℕ) (W : WordRelationSystem k v F n e M M' D), ContainsGaussPoints k v F →
  (∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b) →
  ∀ (i : 𝒜.ι) (tt : Finset K) (θ' : ℝ≥0), W.θ < θ' → ∀ (L : ℕ) (Ψ : ℕ → 𝒜.ι → Finset K), D + 1 ≤ L →
  (∀ l i', 0 ∉ Ψ l i') →
  ∃ (j : ℕ → 𝒜.ι) (ρ : ℝ≥0) (m : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)),
    j 0 = i ∧ 1 < ρ ∧ (∀ l, 𝒜.le (j l) (j (l+1))) ∧ (∀ a, IsInducedPointMap 𝒜 (W.ℓ a) L j ρ (m a)) ∧
    (∀ l < L, ∀ ψ ∈ Ψ l (j l), (v ψ ≤ 1 → ψ ∈ 𝒜.R (j (l+1))) ∧
      (v ψ < 1 → ∃ ϖ : k, v (algebraMap k K ϖ) < 1 ∧ ∃ g ∈ 𝒜.R (j (l+1)), ψ = algebraMap k K ϖ * g) ∧
      ∃ γ : k, γ ≠ 0 ∧ ∃ u ∈ 𝒜.R (j (l+1)), v u = 1 ∧ ∃ a : K → ℤ,
        ψ = algebraMap k K γ * u * ∏ y ∈ 𝒜.X (j (l+1)), y ^ a y) ∧
    (∀ r, ∀ Q ∈ 𝒜.extendablePoints F (j 0) (j D), ∀ z, (∀ a, ‖z a‖₊ ≤ ρ) → evalWord m (W.E₁ r) z Q = evalWord m (W.E₂ r) z Q) ∧
    ∃ Lo' : Fin W.nr → Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j (D+1)))),
      (∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j (D+1))))) (Lo' r l) = W.Lo r l) ∧
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))), ∀ π ∈ 𝒜.centredPoints F (j (D+1)), ∀ r z z', (∀ a, ‖z a‖₊ ≤ ρ) →
        (∀ a, ‖z' a‖₊ ≤ ρ) → (∀ l, z' l ^ W.q + eval₂ (evalPoint π z) z' (Lo' r l) = 0) →
        IsCloseInChart 𝒜 (j 0) (tt.subtype _) θ' (evalWord m (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)))
          (evalWord m (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
