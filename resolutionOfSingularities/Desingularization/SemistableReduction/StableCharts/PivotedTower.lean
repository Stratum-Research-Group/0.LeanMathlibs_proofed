import Desingularization.SemistableReduction.StableCharts.ChainDifferenceBound
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : Atlas k K v)

def IsUnitTimesMonomialInChart (j : 𝒜.ι) (ψ : K) : Prop :=
  (v ψ ≤ 1 → ψ ∈ 𝒜.R j) ∧ ∃ u ∈ 𝒜.R j, v u = 1 ∧ ∃ a : K → ℤ, ψ = u * ∏ y ∈ 𝒜.X j, y ^ a y

variable {F 𝒜}

theorem exists_chart_normSeen_isUnitTimesMonomial (i : 𝒜.ι) (Ψs Ψe : Finset K) (hΨs : ∀ ψ ∈ Ψs, v ψ ≤ 1) (hΨe : 0 ∉ Ψe) :
    ∃ j, 𝒜.le i j ∧ (∀ ψ ∈ Ψs, NormSeenInChart F 𝒜 j ψ) ∧ ∀ ψ ∈ Ψe, IsUnitTimesMonomialInChart 𝒜 j ψ := by
  classical
  obtain ⟨j, hij, hj⟩ := 𝒜.elu i (Ψs.erase 0 ∪ Ψe) (by simp [hΨe])
  refine ⟨j, hij, fun ψ hψ => ?_, fun ψ hψ => hj ψ (Finset.mem_union_right _ hψ)⟩
  by_cases h0 : ψ = 0
  · subst h0
    exact ⟨(𝒜.R j).zero_mem, fun π _ => by
      have : (⟨0, (𝒜.R j).zero_mem⟩ : 𝒜.R j) = 0 := rfl
      rw [this, map_zero]; simp⟩
  obtain ⟨h1, u, hu, hv, a, ha⟩ := hj ψ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h0, hψ⟩))
  have hR := h1 (hΨs ψ hψ)
  exact ⟨hR, fun π hπ => HenselianExtensionMap.nnnorm_apply_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ hR hu hv a ha⟩

variable (F 𝒜)
variable {e n : ℕ}

def IsPivotedTowerLevel (ℓ : Fin n → HenselianPointAction k v F e) (i j : 𝒜.ι) (ν : Option (Fin n) → K) (X : Finset K) (r : ℝ≥0)
    (Ψe : Finset K) : Prop :=
  𝒜.le i j ∧ r < v (ν none) ∧ v (ν none) < 1 ∧ NormSeenInChart F 𝒜 j (ν none) ∧ (∀ x ∈ X, NormSeenInChart F 𝒜 j (x / ν none)) ∧
  (∀ a, r < v (ν (some a)) ∧ v (ν (some a)) < v (ν none) ∧ LetterExtendsToChart F 𝒜 (ℓ a) i j (ν (some a)) ∧
    (∀ x ∈ X, LetterUnitDescends (ℓ a) (𝒜.R j) x (ν (some a))) ∧ (∀ x ∈ X, NormSeenInChart F 𝒜 j (x / ν (some a))) ∧
    NormSeenInChart F 𝒜 j (ν (some a) / ν none)) ∧
  ∀ ψ ∈ Ψe, IsUnitTimesMonomialInChart 𝒜 j ψ

def IsPivotedTower (ℓ : Fin n → HenselianPointAction k v F e) (Ψg : Finset K) (Ψ : ℕ → 𝒜.ι → Finset K) (i : 𝒜.ι) (N : ℕ)
    (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K) : Prop :=
  j 0 = i ∧ ∀ l < N, IsPivotedTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValuationBelow v ν l) (Ψ l (j l)) ∧
    ∀ ψ ∈ Ψg, NormSeenInChart F 𝒜 (j (l+1)) ψ

variable {F 𝒜}

theorem valuation_pos_lt_one_of_mem_chosenBelow_of_isPivotedTower {ℓ : Fin n → HenselianPointAction k v F e} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsPivotedTower F 𝒜 ℓ Ψg Ψ i N j ν) :
    ∀ x ∈ chosenBelow ν N, 0 < v x ∧ v x < 1 := by
  intro x hx
  obtain ⟨l', hl', a, rfl⟩ := mem_chosenBelow.1 hx
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := (hT.2 l' hl').1
  cases a with
  | none => exact ⟨lt_of_le_of_lt zero_le h1, h2⟩
  | some a => exact ⟨lt_of_le_of_lt zero_le (h3 a).1, (h3 a).2.1.trans h2⟩

theorem maxValuationBelow_lt_one_of_isPivotedTower {ℓ : Fin n → HenselianPointAction k v F e} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsPivotedTower F 𝒜 ℓ Ψg Ψ i N j ν) : maxValuationBelow v ν N < 1 :=
  (Finset.sup_lt_iff (by simp)).2 fun x hx => (valuation_pos_lt_one_of_mem_chosenBelow_of_isPivotedTower hT x hx).2

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
