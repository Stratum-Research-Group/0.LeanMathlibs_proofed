import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LinearIndependenceModulo
open Module Submodule

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg) (U : Submodule E Rg) (hUF : ∀ x ∈ U, x ^ p ∈ U)

def upperSubspace (e : ℕ) : Submodule E Rg := U ⊓ linearForms p z e

def weightSubspace (e : ℕ) : Submodule E Rg := upperSubspace p z U e ⊔ spanFamily p (upperSubspace p z U e)

instance instFiniteDimensionalUpperSubspace (e : ℕ) : FiniteDimensional E (upperSubspace (E := E) p z U e) :=
  Submodule.finiteDimensional_of_le inf_le_right

include hUF in
theorem pow_mem_upperSubspace {x : Rg} {e : ℕ} (hx : x ∈ upperSubspace p z U e) : x ^ p ∈ upperSubspace p z U (e + 1) :=
  mem_inf.2 ⟨hUF x (mem_inf.1 hx).1, (frobeniusSpan_le p).1 (frobeniusSpan_level p z e) x (mem_inf.1 hx).2⟩

include hUF in
theorem pow_pow_mem_upperSubspace {x : Rg} {e : ℕ} (hx : x ∈ upperSubspace p z U e) (j : ℕ) :
    x ^ p ^ j ∈ upperSubspace p z U (e + j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ, pow_mul, ← add_assoc]; exact pow_mem_upperSubspace p z U hUF ih

include hUF in
theorem lowerSubspace_le (e : ℕ) : weightSubspace p z U e ≤ upperSubspace p z U (e + 1) :=
  sup_le (inf_le_inf_left _ (level_monotone p z (by omega)))
    ((frobeniusSpan_le p).2 fun x hx => pow_mem_upperSubspace p z U hUF hx)

include hUF in
theorem exists_witness (e : ℕ) : ∃ (r : ℕ) (x : Fin r → Rg), (∀ k, x k ∈ upperSubspace p z U (e + 1)) ∧
    LinearIndependentModulo (weightSubspace p z U e) x ∧ upperSubspace p z U (e + 1) ≤ weightSubspace p z U e ⊔ span E (Set.range x) :=
  exists_complement_family _ _ (lowerSubspace_le p z U hUF e)

noncomputable def count (e : ℕ) : ℕ := (exists_witness p z U hUF e).choose

noncomputable def normalizedWeight (e : ℕ) : Fin (count p z U hUF e) → Rg := (exists_witness p z U hUF e).choose_spec.choose

theorem witness_spec (e : ℕ) : (∀ k, normalizedWeight p z U hUF e k ∈ upperSubspace p z U (e + 1)) ∧
    LinearIndependentModulo (weightSubspace p z U e) (normalizedWeight p z U hUF e) ∧
    upperSubspace p z U (e + 1) ≤ weightSubspace p z U e ⊔ span E (Set.range (normalizedWeight p z U hUF e)) :=
  (exists_witness p z U hUF e).choose_spec.choose_spec

abbrev generators := Σ e : ℕ, Fin (count p z U hUF e)

noncomputable def slice (l : ℕ) : Finset (generators p z U hUF) := (Finset.range (l + 1)).sigma fun _ => Finset.univ

noncomputable def coordinateLinear (l : ℕ) (g : generators p z U hUF) : Rg := normalizedWeight p z U hUF g.1 g.2 ^ p ^ (l - g.1)

theorem mem_levelSet {l : ℕ} {g : generators p z U hUF} : g ∈ slice p z U hUF l ↔ g.1 ≤ l := by
  simp [slice]

theorem levelElement_mem (l : ℕ) (g : generators p z U hUF) (hg : g.1 ≤ l) : coordinateLinear p z U hUF l g ∈ upperSubspace p z U (l + 1) := by
  have h := pow_pow_mem_upperSubspace p z U hUF ((witness_spec p z U hUF g.1).1 g.2) (l - g.1)
  rw [show g.1 + 1 + (l - g.1) = l + 1 by omega] at h
  exact h

theorem levelElement_succ (l : ℕ) (g : generators p z U hUF) (hg : g.1 ≤ l) :
    coordinateLinear p z U hUF (l + 1) g = coordinateLinear p z U hUF l g ^ p := by
  simp only [coordinateLinear]
  rw [← pow_mul, ← pow_succ, show l + 1 - g.1 = l - g.1 + 1 by omega]

theorem count_eq_zero {n : ℕ} (hU0 : U ⊓ linearForms p z (n + 1) = ⊥) {e : ℕ} (he : e ≤ n) :
    count p z U hUF e = 0 := by
  by_contra h
  have k : Fin (count p z U hUF e) := ⟨0, Nat.pos_of_ne_zero h⟩
  have h1 := (witness_spec p z U hUF e).1 k
  have h2 : normalizedWeight p z U hUF e k = 0 := by
    have : upperSubspace p z U (e + 1) ≤ U ⊓ linearForms p z (n + 1) := inf_le_inf_left _ (level_monotone p z (by omega))
    rw [hU0] at this
    exact (mem_bot E).1 (this h1)
  have h3 := (witness_spec p z U hUF e).2.1 (fun j => if j = k then 1 else 0) (by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp [h2])
  simpa using h3 k

theorem linearIndependent_level {n : ℕ} (hn : ∀ e, n ≤ e → diagonal (E := E) p z e = diagonal (E := E) p z n)
    (hU0 : U ⊓ linearForms p z (n + 1) = ⊥) :
    ∀ l, LinearIndependentModuloSubmodule (linearForms (E := E) p z l) (slice p z U hUF l) (coordinateLinear p z U hUF l) := by
  classical
  intro l
  induction l with
  | zero =>
    intro c _ g hg
    have h0 := (mem_levelSet p z U hUF).1 hg
    have := count_eq_zero p z U hUF hU0 (e := g.1) (by omega)
    have := g.2.2
    omega
  | succ l ih =>
    intro c hc
    have hsplit : ∑ g ∈ slice p z U hUF (l + 1), c g • coordinateLinear p z U hUF (l + 1) g =
        (∑ g ∈ slice p z U hUF l, c g • coordinateLinear p z U hUF (l + 1) g) +
        ∑ k, c ⟨l + 1, k⟩ • normalizedWeight p z U hUF (l + 1) k := by
      rw [slice, Finset.sum_sigma, Finset.sum_range_succ, slice, Finset.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [coordinateLinear]
    set O := ∑ g ∈ slice p z U hUF l, c g • coordinateLinear p z U hUF (l + 1) g with hO
    set T := ∑ g ∈ slice p z U hUF (l + 1), c g • coordinateLinear p z U hUF (l + 1) g with hT
    have hOF : O ∈ spanFamily p (upperSubspace p z U (l + 1)) := by
      refine sum_mem fun g hg => smul_mem _ _ ?_
      have hgl := (mem_levelSet p z U hUF).1 hg
      rw [levelElement_succ p z U hUF l g hgl]
      exact subset_span ⟨_, levelElement_mem p z U hUF l g hgl, rfl⟩
    have hTMemUpper : T ∈ upperSubspace p z U (l + 1) := by
      refine mem_inf.2 ⟨sum_mem fun g hg => smul_mem _ _ ?_, hc⟩
      exact (mem_inf.1 (levelElement_mem p z U hUF (l + 1) g ((mem_levelSet p z U hUF).1 hg))).1
    have hCoeffSuccZero : ∀ k, c ⟨l + 1, k⟩ = 0 := by
      apply (witness_spec p z U hUF (l + 1)).2.1 (fun k => c ⟨l + 1, k⟩)
      have : ∑ k, c ⟨l + 1, k⟩ • normalizedWeight p z U hUF (l + 1) k = T - O := by rw [hsplit]; abel
      rw [this]
      exact sub_mem (mem_sup_left hTMemUpper) (mem_sup_right hOF)
    have hOL : O ∈ linearForms (E := E) p z (l + 1) := by
      have : O = T := by rw [hsplit]; simp [hCoeffSuccZero]
      rw [this]; exact hc
    have hold : LinearIndependentModuloSubmodule (linearForms (E := E) p z (l + 1)) (slice p z U hUF l)
        (fun g => coordinateLinear p z U hUF l g ^ p) := by
      by_cases hl : n ≤ l
      · rw [linearIndependent_mod_iff] at ih ⊢
        exact frobenius_level p z hn hl (fun g : slice p z U hUF l => coordinateLinear p z U hUF l g)
          (fun g => (mem_inf.1 (levelElement_mem p z U hUF l g ((mem_levelSet p z U hUF).1 g.2))).2) ih
      · intro c' _ g hg
        have h0 := (mem_levelSet p z U hUF).1 hg
        have := count_eq_zero p z U hUF hU0 (e := g.1) (by omega)
        have := g.2.2
        omega
    have hOc : ∀ g ∈ slice p z U hUF l, c g = 0 := by
      apply hold c
      have : ∑ g ∈ slice p z U hUF l, c g • coordinateLinear p z U hUF l g ^ p = O :=
        Finset.sum_congr rfl fun g hg => by rw [levelElement_succ p z U hUF l g ((mem_levelSet p z U hUF).1 hg)]
      rw [this]; exact hOL
    intro g hg
    have hgl := (mem_levelSet p z U hUF).1 hg
    by_cases h : g.1 ≤ l
    · exact hOc g ((mem_levelSet p z U hUF).2 h)
    · obtain ⟨e, k⟩ := g
      have he : e = l + 1 := by simp only at hgl h; omega
      subst he
      exact hCoeffSuccZero k

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo
