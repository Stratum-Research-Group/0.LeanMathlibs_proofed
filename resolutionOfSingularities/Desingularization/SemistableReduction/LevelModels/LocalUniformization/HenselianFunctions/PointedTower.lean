import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChainStateNnnormBound
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : ValuationAtlas k K v)

def HasMonomialFactorization (j : 𝒜.ι) (ψ : K) : Prop :=
  (v ψ ≤ 1 → ψ ∈ 𝒜.R j) ∧ (v ψ < 1 → ∃ ϖ : k, v (algebraMap k K ϖ) < 1 ∧ ∃ g ∈ 𝒜.R j, ψ = algebraMap k K ϖ * g) ∧
    ∃ γ : k, γ ≠ 0 ∧ ∃ u ∈ 𝒜.R j, v u = 1 ∧ ∃ a : K → ℤ, ψ = algebraMap k K γ * u * ∏ y ∈ 𝒜.X j, y ^ a y

variable {F 𝒜}

theorem exists_isSeenByPoints_hasMonomialFactorization (i : 𝒜.ι) (Ψs Ψe : Finset K) (hΨs : ∀ ψ ∈ Ψs, v ψ ≤ 1) (hΨe : 0 ∉ Ψe) :
    ∃ j, 𝒜.le i j ∧ (∀ ψ ∈ Ψs, IsSeenByPoints F 𝒜 j ψ) ∧ ∀ ψ ∈ Ψe, HasMonomialFactorization 𝒜 j ψ := by
  classical
  obtain ⟨j, hij, hj⟩ := 𝒜.elu i (Ψs.erase 0 ∪ Ψe) (by simp [hΨe])
  refine ⟨j, hij, fun ψ hψ => ?_, fun ψ hψ => hj ψ (Finset.mem_union_right _ hψ)⟩
  by_cases h0 : ψ = 0
  · subst h0
    exact ⟨(𝒜.R j).zero_mem, fun π _ => by
      have : (⟨0, (𝒜.R j).zero_mem⟩ : 𝒜.R j) = 0 := rfl
      rw [this, map_zero]; simp⟩
  obtain ⟨h1, -, γ, hγ, u, hu, hv, a, ha⟩ :=
    hj ψ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h0, hψ⟩))
  have hR := h1 (hΨs ψ hψ)
  exact ⟨hR, fun π hπ => ExtensionTransfer.nnnorm_eq_valuation_of_eq_mul_prod_pow 𝒜 hπ hR hγ hu hv a ha⟩

variable (F 𝒜)
variable {e n : ℕ}

def IsPointedTowerLevel (ℓ : Fin n → EntireLetter k v F e) (i j : 𝒜.ι) (ν : Option (Fin n) → K) (X : Finset K) (r : ℝ≥0)
    (Ψe : Finset K) : Prop :=
  𝒜.le i j ∧ r < v (ν none) ∧ v (ν none) < 1 ∧ IsSeenByPoints F 𝒜 j (ν none) ∧ (∀ x ∈ X, IsSeenByPoints F 𝒜 j (x / ν none)) ∧
  (∀ a, r < v (ν (some a)) ∧ v (ν (some a)) < v (ν none) ∧ LetterExtends F 𝒜 (ℓ a) i j (ν (some a)) ∧
    (∀ x ∈ X, UnitDescendsToChart (ℓ a) (𝒜.R j) x (ν (some a))) ∧ (∀ x ∈ X, IsSeenByPoints F 𝒜 j (x / ν (some a))) ∧
    IsSeenByPoints F 𝒜 j (ν (some a) / ν none)) ∧
  ∀ ψ ∈ Ψe, HasMonomialFactorization 𝒜 j ψ

def IsPointedTower (ℓ : Fin n → EntireLetter k v F e) (Ψg : Finset K) (Ψ : ℕ → 𝒜.ι → Finset K) (i : 𝒜.ι) (N : ℕ)
    (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K) : Prop :=
  j 0 = i ∧ ∀ l < N, IsPointedTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (supValuation v ν l) (Ψ l (j l)) ∧
    ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j (l+1)) ψ

variable {F 𝒜}

theorem isPointedTower_valuation_mem_chosenBelow_pos_lt_one {ℓ : Fin n → EntireLetter k v F e} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsPointedTower F 𝒜 ℓ Ψg Ψ i N j ν) :
    ∀ x ∈ chosenBelow ν N, 0 < v x ∧ v x < 1 := by
  intro x hx
  obtain ⟨l', hl', a, rfl⟩ := mem_chosenBelow_iff.1 hx
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := (hT.2 l' hl').1
  cases a with
  | none => exact ⟨lt_of_le_of_lt zero_le h1, h2⟩
  | some a => exact ⟨lt_of_le_of_lt zero_le (h3 a).1, (h3 a).2.1.trans h2⟩

theorem isPointedTower_supValuation_lt_one {ℓ : Fin n → EntireLetter k v F e} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsPointedTower F 𝒜 ℓ Ψg Ψ i N j ν) : supValuation v ν N < 1 :=
  (Finset.sup_lt_iff (by simp)).2 fun x hx => (isPointedTower_valuation_mem_chosenBelow_pos_lt_one hT x hx).2

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
