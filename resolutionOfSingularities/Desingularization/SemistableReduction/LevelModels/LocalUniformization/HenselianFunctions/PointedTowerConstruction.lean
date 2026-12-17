import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointedTower
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable {𝒜 : ValuationAtlas k K v} {e n : ℕ}

theorem exists_isPointedTower_succ_valuation_gt (hE : ExistsLetterExtension.{u}) (hL : ContainsGaussPoints k v F)
    (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b)
    (ℓ : Fin n → EntireLetter k v F e) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : IsGaussPoint (restrictPoint P₀ v.integer) s₀) (Ψg : Finset K) (hΨg : ∀ ψ ∈ Ψg, v ψ ≤ 1)
    (Ψ : ℕ → 𝒜.ι → Finset K) (hΨ : ∀ l i', 0 ∉ Ψ l i') {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsPointedTower F 𝒜 ℓ Ψg Ψ i N j ν) (r' : ℝ≥0) (hr' : r' < 1)
    (hrr : supValuation v ν N ≤ r') (Ψ' : K → Finset K) (hΨ' : ∀ τ, ∀ ψ ∈ Ψ' τ, v ψ ≤ 1) :
    ∃ j' ν', IsPointedTower F 𝒜 ℓ Ψg Ψ i (N+1) j' ν' ∧ (∀ l ≤ N, j' l = j l) ∧ (∀ l < N, ν' l = ν l) ∧
      r' < v (ν' N none) ∧ ∀ ψ ∈ Ψ' (ν' N none), IsSeenByPoints F 𝒜 (j' (N+1)) ψ := by
  classical
  have hX0 : ∀ x ∈ chosenBelow ν N, x ≠ 0 := fun x hx h => by
    have := (isPointedTower_valuation_mem_chosenBelow_pos_lt_one hT x hx).1; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hXr : ∀ x ∈ chosenBelow ν N, v x ≤ r' := fun x hx => (valuation_le_supValuation_of_mem_chosenBelow (v := v) hx).trans hrr
  obtain ⟨μ, j₀, hj₀, hμ, hall⟩ := exists_letterExtends_unitDescendsToChart (k := k) (K := K) (v := v) (F := F) (𝒜 := 𝒜) (Λ := Fin n) (eΛ := fun _ => e) hE hL hden ℓ P₀ hP₀ (fun _ => s₀) (fun _ => hs₀)
    (j N) (chosenBelow ν N) hX0 r' hr' hXr Finset.univ
  have hm : max r' (Finset.univ.sup fun a => v (μ a)) < 1 :=
    max_lt hr' ((Finset.sup_lt_iff (by simp)).2 fun a _ => (hμ a (Finset.mem_univ a)).2)
  obtain ⟨τ, hτ1, hτ2⟩ := hden _ 1 hm le_rfl
  have hrτ : r' < v τ := lt_of_le_of_lt (le_max_left _ _) hτ1
  have hμτ : ∀ a, v (μ a) < v τ := fun a =>
    lt_of_le_of_lt ((Finset.le_sup (f := fun a => v (μ a)) (Finset.mem_univ a)).trans (le_max_right _ _)) hτ1
  have hτ0 : 0 < v τ := lt_of_le_of_lt zero_le hrτ
  set Ψs := Ψg ∪ Ψ' τ ∪ {τ} ∪ Finset.univ.image (fun a => μ a / τ) ∪ (chosenBelow ν N).image (fun x => x / τ)
  have hΨs : ∀ ψ ∈ Ψs, v ψ ≤ 1 := by
    intro ψ hψ
    simp only [Ψs, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with (((h | h) | rfl) | ⟨a, rfl⟩) | ⟨x, hx, rfl⟩
    · exact hΨg ψ h
    · exact hΨ' τ ψ h
    · exact hτ2.le
    · rw [map_div₀, div_le_one₀ hτ0]; exact (hμτ a).le
    · rw [map_div₀, div_le_one₀ hτ0]; exact ((valuation_le_supValuation_of_mem_chosenBelow (v := v) hx).trans hrr).trans hrτ.le
  obtain ⟨j₁, hj₁, hseen, hMonomialFactorization⟩ := exists_isSeenByPoints_hasMonomialFactorization (F := F) j₀ Ψs (Ψ N (j N)) hΨs (hΨ N (j N))
  have hs : ∀ ψ, ψ ∈ Ψs → IsSeenByPoints F 𝒜 j₁ ψ := hseen
  refine ⟨fun l => if l = N + 1 then j₁ else j l, fun l => if l = N then (fun o => o.elim τ μ) else ν l,
    ⟨?_, ?_⟩, fun l hl => by simp [show l ≠ N + 1 by omega], fun l hl => by simp [show l ≠ N by omega], ?_, ?_⟩
  · simp [hT.1]
  · intro l hl
    have hX : chosenBelow (fun l => if l = N then (fun o : Option (Fin n) => o.elim τ μ) else ν l) l = chosenBelow ν l :=
      chosenBelow_congr fun l' hl' => by simp [show l' ≠ N by omega]
    have hr : supValuation v (fun l => if l = N then (fun o : Option (Fin n) => o.elim τ μ) else ν l) l = supValuation v ν l := by
      simp only [supValuation, hX]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · simp only [show l ≠ N + 1 by omega, show l + 1 ≠ N + 1 by omega, show l ≠ N by omega, if_false, hX, hr]
      exact hT.2 l hl
    · subst hl
      simp only [show l ≠ l + 1 by omega, if_true, hX, hr]
      refine ⟨⟨𝒜.le_trans _ _ _ hj₀ hj₁, lt_of_le_of_lt hrr hrτ, hτ2,
        hs _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self τ)))),
        fun x hx => hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)), fun a => ?_, hMonomialFactorization⟩,
        fun ψ hψ => hs ψ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hψ))))⟩
      obtain ⟨h1, h2, h3⟩ := hall j₁ hj₁ a (Finset.mem_univ a)
      exact ⟨lt_of_le_of_lt hrr (hμ a (Finset.mem_univ a)).1, hμτ a, h1, h2, h3,
        hs _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))⟩
  · simpa using hrτ
  · intro ψ hψ
    simp only [if_true, Option.elim] at hψ ⊢
    exact hs ψ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hψ))))

theorem exists_isPointedTower_add (hE : ExistsLetterExtension.{u}) (hL : ContainsGaussPoints k v F)
    (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b)
    (ℓ : Fin n → EntireLetter k v F e) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : IsGaussPoint (restrictPoint P₀ v.integer) s₀) (Ψg : Finset K) (hΨg : ∀ ψ ∈ Ψg, v ψ ≤ 1)
    (Ψ : ℕ → 𝒜.ι → Finset K) (hΨ : ∀ l i', 0 ∉ Ψ l i') {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsPointedTower F 𝒜 ℓ Ψg Ψ i N j ν) :
    ∀ d : ℕ, ∃ j' ν', IsPointedTower F 𝒜 ℓ Ψg Ψ i (N + d) j' ν' ∧ (∀ l ≤ N, j' l = j l) ∧ (∀ l < N, ν' l = ν l) := by
  intro d
  induction d with
  | zero => exact ⟨j, ν, hT, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ d IH =>
    obtain ⟨j', ν', hT', hj', hν'⟩ := IH
    obtain ⟨j'', ν'', hT'', hj'', hν'', -, -⟩ := exists_isPointedTower_succ_valuation_gt hE hL hden ℓ P₀ hP₀ s₀ hs₀ Ψg hΨg Ψ hΨ hT' _
      (isPointedTower_supValuation_lt_one hT') le_rfl (fun _ => ∅) (fun _ _ h => absurd h (Finset.notMem_empty _))
    exact ⟨j'', ν'', hT'', fun l hl => (hj'' l (by omega)).trans (hj' l hl),
      fun l hl => (hν'' l (by omega)).trans (hν' l hl)⟩

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem isPointedTower_zero (ℓ : Fin n → EntireLetter k v F e) (Ψg : Finset K) (Ψ : ℕ → 𝒜.ι → Finset K) (i : 𝒜.ι) :
    IsPointedTower F 𝒜 ℓ Ψg Ψ i 0 (fun _ => i) (fun _ _ => 1) := ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
