import Mathlib

namespace Foliation.Curves.GaloisCharts

open Submodule

section FlagChain

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def spanningIndepChainOfMonotone (F : ℕ → Submodule K V) (hF : Monotone F) :
    (j : ℕ) → {s : Set V // s ⊆ F j ∧ LinearIndepOn K id s ∧ (F j : Set V) ⊆ span K s}
  | 0 => ⟨(linearIndepOn_empty (R := K) (v := id)).extend (Set.empty_subset (F 0 : Set V)),
      LinearIndepOn.extend_subset _ _, LinearIndepOn.linearIndepOn_extend _ _,
      LinearIndepOn.subset_span_extend _ _⟩
  | j + 1 =>
    let p := spanningIndepChainOfMonotone F hF j
    have hst : p.1 ⊆ (F (j + 1) : Set V) := fun _ h => hF (Nat.le_succ j) (p.2.1 h)
    ⟨p.2.2.1.extend hst, p.2.2.1.extend_subset hst, p.2.2.1.linearIndepOn_extend hst,
      p.2.2.1.subset_span_extend hst⟩

theorem spanningIndepChainOfMonotone_subset_succ (F : ℕ → Submodule K V) (hF : Monotone F) (j : ℕ) :
    (spanningIndepChainOfMonotone F hF j).1 ⊆ (spanningIndepChainOfMonotone F hF (j + 1)).1 := by
  rw [spanningIndepChainOfMonotone]
  exact LinearIndepOn.subset_extend (spanningIndepChainOfMonotone F hF j).2.2.1
    (fun _ h => hF (Nat.le_succ j) ((spanningIndepChainOfMonotone F hF j).2.1 h))

theorem spanningIndepChainOfMonotone_monotone (F : ℕ → Submodule K V) (hF : Monotone F) :
    Monotone (fun j => (spanningIndepChainOfMonotone F hF j).1) :=
  monotone_nat_of_le_succ (spanningIndepChainOfMonotone_subset_succ F hF)

end FlagChain

theorem exists_spanning_family_adapted_to_nilpotent {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (N : V →ₗ[K] V) (r : ℕ) (hr : ∀ u, (N ^ r) u = 0) (n : ℕ) (hn : Module.finrank K V = n) (hpos : 0 < n) :
    ∃ (v : Fin n → V) (lv : Fin n → ℕ) (L : ℕ), span K (Set.range v) = ⊤ ∧ (∀ i, 1 ≤ lv i ∧ lv i ≤ L) ∧
      (∃ i, lv i = 1) ∧ (∃ j, lv j = L) ∧ ∀ i, N (v i) ∈ span K (v '' {k | lv k < lv i}) := by
  classical
  let F : ℕ → Submodule K V := fun j => LinearMap.ker (N ^ j)
  have hFmono : Monotone F := by
    refine monotone_nat_of_le_succ fun j u hu => ?_
    simp only [F, LinearMap.mem_ker] at hu ⊢
    rw [_root_.pow_succ', Module.End.mul_apply, hu, _root_.map_zero]
  let S : ℕ → Set V := fun j => (spanningIndepChainOfMonotone F hFmono j).1
  have hSF : ∀ j, S j ⊆ F j := fun j => (spanningIndepChainOfMonotone F hFmono j).2.1
  have hSli : ∀ j, LinearIndepOn K id (S j) := fun j => (spanningIndepChainOfMonotone F hFmono j).2.2.1
  have hFS : ∀ j, (F j : Set V) ⊆ span K (S j) := fun j => (spanningIndepChainOfMonotone F hFmono j).2.2.2
  have hSmono : Monotone S := spanningIndepChainOfMonotone_monotone F hFmono

  let lvl : V → ℕ := fun u => Nat.find (⟨r, hr u⟩ : ∃ j, (N ^ j) u = 0)
  have hlvl_spec : ∀ u, (N ^ lvl u) u = 0 := fun u => Nat.find_spec (⟨r, hr u⟩ : ∃ j, (N ^ j) u = 0)
  have hlvl_min : ∀ u j, (N ^ j) u = 0 → lvl u ≤ j := fun u j h => Nat.find_min' _ h
  have hlvl_lt : ∀ u j, j < lvl u → (N ^ j) u ≠ 0 := fun u j h => Nat.find_min _ h
  have hlvl_r : ∀ u, lvl u ≤ r := fun u => hlvl_min u r (hr u)
  have hFlvl : ∀ j u, u ∈ F j → lvl u ≤ j := fun j u hu => hlvl_min u j (LinearMap.mem_ker.mp hu)
  have hlvl_pos : ∀ u, u ≠ 0 → 1 ≤ lvl u := by
    intro u hu
    by_contra h
    have h0 : lvl u = 0 := by omega
    have := hlvl_spec u
    rw [h0, _root_.pow_zero, Module.End.one_apply] at this
    exact hu this

  let B : Set V := S r
  have hB0 : ∀ u ∈ B, u ≠ 0 := by
    intro u hu h0
    exact (hSli r).zero_notMem_image ⟨u, hu, by simp [h0]⟩
  have hFr : ((F r : Submodule K V) : Set V) = Set.univ := by
    ext u; simp [F, hr]
  have hBspan : ⊤ ≤ span K (Set.range ((↑) : B → V)) := by
    rw [Subtype.range_coe]
    intro u _
    exact hFS r (by rw [hFr]; trivial)
  let bB : Module.Basis B K V := Module.Basis.mk (hSli r).linearIndependent hBspan
  have hfin : Finite B := Module.Finite.finite_basis bB
  let _ : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = n := by rw [← Module.finrank_eq_card_basis bB, hn]
  let e : Fin n ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin n → V := fun i => (e i : V)
  have hvB : ∀ i, v i ∈ B := fun i => (e i).2
  have hBv : ∀ u ∈ B, ∃ k, v k = u := fun u hu => ⟨e.symm ⟨u, hu⟩, by simp [v]⟩
  let lv : Fin n → ℕ := fun i => lvl (v i)
  have hlv1 : ∀ i, 1 ≤ lv i := fun i => hlvl_pos _ (hB0 _ (hvB i))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let L : ℕ := Finset.univ.sup lv
  obtain ⟨j, -, hjL⟩ := Finset.exists_mem_eq_sup Finset.univ hne lv
  refine ⟨v, lv, L, ?_, ?_, ?_, ⟨j, hjL.symm⟩, ?_⟩
  · rw [eq_top_iff]
    refine hBspan.trans (span_mono ?_)
    rintro _ ⟨b, rfl⟩
    exact ⟨e.symm b, by simp [v]⟩
  · exact fun i => ⟨hlv1 i, Finset.le_sup (f := lv) (Finset.mem_univ i)⟩
  ·
    have hLj : L = lv j := hjL
    have hlvj : lv j = lvl (v j) := rfl
    have hL1 : 1 ≤ L := by rw [hLj]; exact hlv1 j
    have hjr : lvl (v j) ≤ r := hlvl_r (v j)
    set y := (N ^ (L - 1)) (v j) with hy
    have hy0 : y ≠ 0 := hlvl_lt _ _ (by omega)
    have hyF : y ∈ F 1 := by
      simp only [F, LinearMap.mem_ker, _root_.pow_one, y]
      rw [← Module.End.mul_apply, ← _root_.pow_succ', show L - 1 + 1 = L by omega]
      have := hlvl_spec (v j)
      rw [hLj, hlvj]; exact this
    rcases Set.eq_empty_or_nonempty (S 1) with h | ⟨b, hb⟩
    · have := hFS 1 hyF
      rw [h, span_empty, SetLike.mem_coe, mem_bot] at this
      exact absurd this hy0
    · have hbB : b ∈ B := hSmono (show 1 ≤ r by omega) hb
      obtain ⟨k, hk⟩ := hBv b hbB
      refine ⟨k, le_antisymm ?_ (hlv1 k)⟩
      simp only [lv, hk]
      exact hFlvl 1 b (hSF 1 hb)
  · intro i
    set l := lv i with hl
    have hl1 : 1 ≤ l := hlv1 i
    have hNF : N (v i) ∈ F (l - 1) := by
      simp only [F, LinearMap.mem_ker]
      rw [← Module.End.mul_apply, ← _root_.pow_succ, show l - 1 + 1 = l by omega]
      exact hlvl_spec (v i)
    refine span_mono ?_ (hFS (l - 1) hNF)
    intro b hb
    have hlr : l ≤ r := hlvl_r (v i)
    have hbB : b ∈ B := hSmono (show l - 1 ≤ r by omega) hb
    obtain ⟨k, hk⟩ := hBv b hbB
    refine ⟨k, ?_, hk⟩
    show lvl (v k) < l
    rw [hk]
    have := hFlvl (l - 1) b (hSF (l - 1) hb)
    omega

end Foliation.Curves.GaloisCharts
