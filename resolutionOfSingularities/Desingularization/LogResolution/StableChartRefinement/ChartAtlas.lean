import Desingularization.LogResolution.StableChartRefinement.PresentedFunctions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall

structure ChartAtlas (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) where
  ι : Type u
  R : ι → Subring K
  X : ι → Finset K
  le : ι → ι → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ i j l, le i j → le j l → le i l
  k_mem : ∀ i (c : k), algebraMap k K c ∈ R i
  R_le : ∀ i, R i ≤ v.integer
  inv_mem : ∀ i, ∀ f ∈ R i, v f = 1 → f⁻¹ ∈ R i
  normal : ∀ i, IsIntegrallyClosed (R i)
  X_mem : ∀ i, ∀ x ∈ X i, x ∈ R i ∧ x ≠ 0
  le_R : ∀ i j, le i j → R i ≤ R j
  le_X : ∀ i j, le i j → ∀ x ∈ X i, ∃ u ∈ R j, v u = 1 ∧ ∃ a : K → ℤ, x = u * ∏ y ∈ X j, y ^ a y
  den : ∀ i j, le i j → ∀ f ∈ R j, ∃ b ∈ R i, f * b ∈ R i ∧
    ∃ u ∈ R j, v u = 1 ∧ ∃ a : K → ℤ, b = u * ∏ y ∈ X j, y ^ a y
  elu : ∀ i (Ψ : Finset K), 0 ∉ Ψ → ∃ j, le i j ∧ ∀ ψ ∈ Ψ, (v ψ ≤ 1 → ψ ∈ R j) ∧
    ∃ u ∈ R j, v u = 1 ∧ ∃ a : K → ℤ, ψ = u * ∏ y ∈ X j, y ^ a y
  gr : Subfield K
  gr_mem : ∀ i, ∀ c ∈ gr, c ∈ R i
  gr_ffin : ∃ _ : ExpChar gr (ringExpChar K), (frobenius gr (ringExpChar K)).Finite
  gr_fgr : IsFFiniteSubfield gr
  gensG : ∀ i, ∃ s : Finset K, (↑s : Set K) ⊆ R i ∧
    ∀ f ∈ R i, ∃ a ∈ Subring.closure ((gr : Set K) ∪ ↑s), ∃ b ∈ Subring.closure ((gr : Set K) ∪ ↑s), v b = 1 ∧ f = a / b
  noetherian : ∀ i, IsNoetherianRing (R i)
  D : ℕ
  t : ι → Fin D → K
  t_mem : ∀ i l, t i l ∈ R i
  pb : ∀ i, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent (ringExpChar K) (t i) ∧ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar K) (R i : Set K) (t i)
  thick : Desingularization.LogResolution.ThickLocalUniformization.IsThick (ringExpChar K) v

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F]

def IsIsometricPoint (v : Valuation K ℝ≥0) (P : K →ₐ[k] F) : Prop := ∀ f, ‖P f‖₊ = v f

def restrictPoint (P : K →ₐ[k] F) (R : Subring K) : R →+* F := (P : K →+* F).comp R.subtype

def ChartAtlas.centredPoints (𝒜 : ChartAtlas k K v) (F : Type u) [NormedField F] [Algebra k F] (j : 𝒜.ι) : Set (𝒜.R j →+* F) :=
  {π | (∀ c : k, π ⟨_, 𝒜.k_mem j c⟩ = algebraMap k F c) ∧ (∀ f, ‖π f‖ ≤ 1 ∧ (v (f : K) < 1 → ‖π f‖ < 1)) ∧
    ∀ x (hx : x ∈ 𝒜.X j), ‖π ⟨x, (𝒜.X_mem j x hx).1⟩‖₊ = v x}

def ChartAtlas.extendablePoints (𝒜 : ChartAtlas k K v) (F : Type u) [NormedField F] [Algebra k F] (i j : 𝒜.ι) : Set (𝒜.R i →+* F) :=
  {Q | ∃ (h : 𝒜.R i ≤ 𝒜.R j), ∃ π ∈ 𝒜.centredPoints F j, π.comp (Subring.inclusion h) = Q}

structure ParametrizedPointMap (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (F : Type u) [NormedField F] [Algebra k F] (e : ℕ) where
  act : (K →ₐ[k] F) → (Fin e → F) → (K →ₐ[k] F)
  gr : Subfield K
  gr_ok : IsFFiniteSubfield gr ∧ ∀ c ∈ gr, v c ≤ 1
  lnk : ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ∃ θ : ℝ, θ < 1 ∧ ∀ c ∈ gr, ‖act P s c - P c‖ ≤ θ
  hf : ∀ f : K, f ≠ 0 → ∃ c : v.integer, v (c : K) = 1 ∧
    ∃ g : (MvPolynomial (Fin e) v.integer →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial gr v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) g (C c) ∧
      ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → act P s f = P f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s)

def IsLetterExtension (𝒜 : ChartAtlas k K v) {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (i j : 𝒜.ι) (ν : 𝒜.R j)
    (T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)) : Prop :=
  (∃ τ : 𝒜.R i →+* MvPolynomial (Fin e) (𝒜.R j) ⧸ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e,
    (∀ b a, Ideal.Quotient.mk _ a = τ b → IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => T π b) a) ∧
    (∀ b : 𝒜.R i, v (b : K) < 1 → τ b = 0) ∧ (∀ b, ∃ c : 𝒜.R j, τ b = Ideal.Quotient.mk _ (C c)) ∧
    (∀ c (hc : c ∈ 𝒜.gr), τ ⟨c, 𝒜.gr_mem i c hc⟩ = Ideal.Quotient.mk _ (C ⟨c, 𝒜.gr_mem j c hc⟩)) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π → ∃ θ : ℝ, θ < 1 ∧ ∀ c (hc : c ∈ 𝒜.gr),
      ‖T π ⟨c, 𝒜.gr_mem i c hc⟩ - π (C ⟨c, 𝒜.gr_mem j c hc⟩)‖ ≤ θ) ∧
  (∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) → T (Desingularization.HenselianFunctions.evalPoint π σ) ∈ 𝒜.centredPoints F i) ∧
  ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) →
    T (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l) = restrictPoint (ℓ.act P s) (𝒜.R i)

def HasIsometricGaussPoints (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (F : Type u) [NormedField F] [Algebra k F] : Prop :=
  (∃ P : K →ₐ[k] F, IsIsometricPoint v P) ∧
  ∀ (P : K →ₐ[k] F), IsIsometricPoint v P → ∀ e : ℕ, ∃ s : Fin e → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s

def LetterExtendsUpTower : Prop := ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
  (𝒜 : ChartAtlas k K v) (e : ℕ) (ℓ : ParametrizedPointMap k v F e), ℓ.gr = 𝒜.gr → HasIsometricGaussPoints k v F → (∃ r : K, r ≠ 0 ∧ v r < 1) →
  ∀ i, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < v ν → v ν ≤ 1 → ∃ j₀, 𝒜.le i j₀ ∧ ∀ j, 𝒜.le j₀ j →
    ∃ hν : ν ∈ 𝒜.R j, (∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ν, hν⟩‖₊ = v ν) ∧ ∃ T, IsLetterExtension 𝒜 ℓ i j ⟨ν, hν⟩ T

structure InversePairRelations (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (F : Type u) [NormedField F] [Algebra k F] (e n : ℕ) where
  Θ : ParametrizedPointMap k v F e
  Θi : ParametrizedPointMap k v F e
  φ : Fin n → ParametrizedPointMap k v F 0
  φi : Fin n → ParametrizedPointMap k v F 0
  Θi_Θ : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) → Θi.act (Θ.act P s) s = P ∧ Θ.act (Θi.act P s) s = P
  φi_φ : ∀ t P, IsIsometricPoint v P → (φi t).act ((φ t).act P ![]) ![] = P ∧ (φ t).act ((φi t).act P ![]) ![] = P
  q : ℕ
  q_pos : 0 < q
  Lo : Fin n → Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin e) v.integer)
  Lo_deg : ∀ t l, ∀ d ∈ (Lo t l).support, d.degree < q ∧ ((Lo t l).coeff d).totalDegree + d.degree ≤ q
  θ : ℝ≥0
  θ_lt : θ < 1
  P₀ : K →ₐ[k] F
  P₀_iso : IsIsometricPoint v P₀
  s₀ : Fin e → F
  c₀ : Fin e → F
  gauss : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) (Fin.append s₀ c₀)
  null_k1 : ∀ f, ‖Θi.act (Θ.act (Θi.act P₀ s₀) (s₀ + c₀)) c₀ f - P₀ f‖₊ ≤ θ * v f
  null_k : ∀ t (s' : Fin e → F), (∀ l, s' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀) s' (Lo t l) = 0) →
    ∀ f, ‖Θi.act ((φi t).act (Θ.act ((φ t).act P₀ ![]) s₀) ![]) s' f - P₀ f‖₊ ≤ θ * v f

def IsCloseOnChart (𝒜 : ChartAtlas k K v) (i : 𝒜.ι) (tt : Finset (𝒜.R i)) (θ' : ℝ≥0) (Q Q' : 𝒜.R i →+* F) : Prop :=
  (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖Q' f - Q f‖ ≤ θu) ∧ (∀ t ∈ tt, ‖Q' t - Q t‖₊ ≤ θ') ∧
    ∀ x (hx : x ∈ 𝒜.X i), ‖Q' ⟨x, (𝒜.X_mem i x hx).1⟩ - Q ⟨x, (𝒜.X_mem i x hx).1⟩‖₊ ≤ θ' * v x

def IsInducedPointMap (𝒜 : ChartAtlas k K v) {e : ℕ} (ℓ : ParametrizedPointMap k v F e) (L : ℕ) (j : ℕ → 𝒜.ι) (ρ : ℝ≥0)
    (m : (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)) : Prop :=
  ∀ l < L, ∃ (ν : 𝒜.R (j (l+1))) (T : _), IsLetterExtension 𝒜 ℓ (j l) (j (l+1)) ν T ∧ ρ * v (ν : K) ≤ 1 ∧
    (∀ π ∈ 𝒜.centredPoints F (j (l+1)), ‖π ν‖₊ = v (ν : K)) ∧
    ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s : Fin e → F, (∀ a, ‖s a‖₊ ≤ ρ) →
      m s (π.comp (Subring.inclusion h)) = (T (Desingularization.HenselianFunctions.evalPoint π fun a => π ν * s a)).comp (Subring.inclusion h')

end Desingularization.LogResolution.PushedBall
