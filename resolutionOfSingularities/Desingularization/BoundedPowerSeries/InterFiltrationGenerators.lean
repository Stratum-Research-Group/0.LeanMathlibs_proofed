import Desingularization.BoundedPowerSeries.LinearIndependentModOn

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg) (U : Submodule E Rg) (hUF : ∀ x ∈ U, x ^ p ∈ U)

def interFiltration (e : ℕ) : Submodule E Rg := U ⊓ powSpanFiltration p z e

def lowerLevelPart (e : ℕ) : Submodule E Rg := interFiltration p z U e ⊔ spanFrobeniusImage p (interFiltration p z U e)

instance instFiniteDimensionalInterFiltration (e : ℕ) : FiniteDimensional E (interFiltration (E := E) p z U e) :=
  Submodule.finiteDimensional_of_le inf_le_right

include hUF in
theorem pow_mem_interFiltration_succ {x : Rg} {e : ℕ} (hx : x ∈ interFiltration p z U e) : x ^ p ∈ interFiltration p z U (e + 1) :=
  mem_inf.2 ⟨hUF x (mem_inf.1 hx).1, (spanFrobeniusImage_le_iff p).1 (spanFrobeniusImage_powSpanFiltration_le p z e) x (mem_inf.1 hx).2⟩

include hUF in
theorem pow_pow_mem_interFiltration_add {x : Rg} {e : ℕ} (hx : x ∈ interFiltration p z U e) (j : ℕ) :
    x ^ p ^ j ∈ interFiltration p z U (e + j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ, pow_mul, ← add_assoc]; exact pow_mem_interFiltration_succ p z U hUF ih

include hUF in
theorem lowerLevelPart_le_interFiltration_succ (e : ℕ) : lowerLevelPart p z U e ≤ interFiltration p z U (e + 1) :=
  sup_le (inf_le_inf_left _ (powSpanFiltration_mono p z (by omega)))
    ((spanFrobeniusImage_le_iff p).2 fun x hx => pow_mem_interFiltration_succ p z U hUF hx)

include hUF in
theorem exists_linearIndependentMod_lowerLevelPart_le_sup_span (e : ℕ) : ∃ (r : ℕ) (x : Fin r → Rg), (∀ k, x k ∈ interFiltration p z U (e + 1)) ∧
    LinearIndependentMod (lowerLevelPart p z U e) x ∧ interFiltration p z U (e + 1) ≤ lowerLevelPart p z U e ⊔ span E (Set.range x) :=
  exists_linearIndependentMod_le_sup_span _ _ (lowerLevelPart_le_interFiltration_succ p z U hUF e)

noncomputable def numLevelGenerators (e : ℕ) : ℕ := (exists_linearIndependentMod_lowerLevelPart_le_sup_span p z U hUF e).choose

noncomputable def levelGenerators (e : ℕ) : Fin (numLevelGenerators p z U hUF e) → Rg :=
  (exists_linearIndependentMod_lowerLevelPart_le_sup_span p z U hUF e).choose_spec.choose

theorem levelGenerators_spec (e : ℕ) : (∀ k, levelGenerators p z U hUF e k ∈ interFiltration p z U (e + 1)) ∧
    LinearIndependentMod (lowerLevelPart p z U e) (levelGenerators p z U hUF e) ∧
    interFiltration p z U (e + 1) ≤ lowerLevelPart p z U e ⊔ span E (Set.range (levelGenerators p z U hUF e)) :=
  (exists_linearIndependentMod_lowerLevelPart_le_sup_span p z U hUF e).choose_spec.choose_spec

abbrev GeneratorIndex := Σ e : ℕ, Fin (numLevelGenerators p z U hUF e)

noncomputable def generatorsLevelLE (l : ℕ) : Finset (GeneratorIndex p z U hUF) :=
  (Finset.range (l + 1)).sigma fun _ => Finset.univ

noncomputable def levelFamily (l : ℕ) (g : GeneratorIndex p z U hUF) : Rg := levelGenerators p z U hUF g.1 g.2 ^ p ^ (l - g.1)

theorem mem_generatorsLevelLE {l : ℕ} {g : GeneratorIndex p z U hUF} : g ∈ generatorsLevelLE p z U hUF l ↔ g.1 ≤ l := by
  simp [generatorsLevelLE]

theorem levelFamily_mem_interFiltration (l : ℕ) (g : GeneratorIndex p z U hUF) (hg : g.1 ≤ l) :
    levelFamily p z U hUF l g ∈ interFiltration p z U (l + 1) := by
  have h := pow_pow_mem_interFiltration_add p z U hUF ((levelGenerators_spec p z U hUF g.1).1 g.2) (l - g.1)
  rw [show g.1 + 1 + (l - g.1) = l + 1 by omega] at h
  exact h

theorem levelFamily_succ (l : ℕ) (g : GeneratorIndex p z U hUF) (hg : g.1 ≤ l) :
    levelFamily p z U hUF (l + 1) g = levelFamily p z U hUF l g ^ p := by
  simp only [levelFamily]
  rw [← pow_mul, ← pow_succ, show l + 1 - g.1 = l - g.1 + 1 by omega]

theorem numLevelGenerators_eq_zero {n : ℕ} (hU0 : U ⊓ powSpanFiltration p z (n + 1) = ⊥) {e : ℕ} (he : e ≤ n) :
    numLevelGenerators p z U hUF e = 0 := by
  by_contra h
  have k : Fin (numLevelGenerators p z U hUF e) := ⟨0, Nat.pos_of_ne_zero h⟩
  have h1 := (levelGenerators_spec p z U hUF e).1 k
  have h2 : levelGenerators p z U hUF e k = 0 := by
    have : interFiltration p z U (e + 1) ≤ U ⊓ powSpanFiltration p z (n + 1) := inf_le_inf_left _ (powSpanFiltration_mono p z (by omega))
    rw [hU0] at this
    exact (mem_bot E).1 (this h1)
  have h3 := (levelGenerators_spec p z U hUF e).2.1 (fun j => if j = k then 1 else 0) (by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp [h2])
  simpa using h3 k

theorem linearIndependentModOn_levelFamily {n : ℕ} (hn : ∀ e, n ≤ e → gradedFinrank (E := E) p z e = gradedFinrank (E := E) p z n)
    (hU0 : U ⊓ powSpanFiltration p z (n + 1) = ⊥) :
    ∀ l, LinearIndependentModOn (powSpanFiltration (E := E) p z l) (generatorsLevelLE p z U hUF l) (levelFamily p z U hUF l) := by
  classical
  intro l
  induction l with
  | zero =>
    intro c _ g hg
    have h0 := (mem_generatorsLevelLE p z U hUF).1 hg
    have := numLevelGenerators_eq_zero p z U hUF hU0 (e := g.1) (by omega)
    have := g.2.2
    omega
  | succ l ih =>
    intro c hc
    have hsplit : ∑ g ∈ generatorsLevelLE p z U hUF (l + 1), c g • levelFamily p z U hUF (l + 1) g =
        (∑ g ∈ generatorsLevelLE p z U hUF l, c g • levelFamily p z U hUF (l + 1) g) +
        ∑ k, c ⟨l + 1, k⟩ • levelGenerators p z U hUF (l + 1) k := by
      rw [generatorsLevelLE, Finset.sum_sigma, Finset.sum_range_succ, generatorsLevelLE, Finset.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [levelFamily]
    set O := ∑ g ∈ generatorsLevelLE p z U hUF l, c g • levelFamily p z U hUF (l + 1) g with hO
    set T := ∑ g ∈ generatorsLevelLE p z U hUF (l + 1), c g • levelFamily p z U hUF (l + 1) g with hT
    have hOF : O ∈ spanFrobeniusImage p (interFiltration p z U (l + 1)) := by
      refine sum_mem fun g hg => smul_mem _ _ ?_
      have hgl := (mem_generatorsLevelLE p z U hUF).1 hg
      rw [levelFamily_succ p z U hUF l g hgl]
      exact subset_span ⟨_, levelFamily_mem_interFiltration p z U hUF l g hgl, rfl⟩
    have hTMemFiltration : T ∈ interFiltration p z U (l + 1) := by
      refine mem_inf.2 ⟨sum_mem fun g hg => smul_mem _ _ ?_, hc⟩
      exact (mem_inf.1 (levelFamily_mem_interFiltration p z U hUF (l + 1) g ((mem_generatorsLevelLE p z U hUF).1 hg))).1
    have hCoeffSuccZero : ∀ k, c ⟨l + 1, k⟩ = 0 := by
      apply (levelGenerators_spec p z U hUF (l + 1)).2.1 (fun k => c ⟨l + 1, k⟩)
      have : ∑ k, c ⟨l + 1, k⟩ • levelGenerators p z U hUF (l + 1) k = T - O := by rw [hsplit]; abel
      rw [this]
      exact sub_mem (mem_sup_left hTMemFiltration) (mem_sup_right hOF)
    have hOL : O ∈ powSpanFiltration (E := E) p z (l + 1) := by
      have : O = T := by rw [hsplit]; simp [hCoeffSuccZero]
      rw [this]; exact hc
    have hold : LinearIndependentModOn (powSpanFiltration (E := E) p z (l + 1)) (generatorsLevelLE p z U hUF l)
        (fun g => levelFamily p z U hUF l g ^ p) := by
      by_cases hl : n ≤ l
      · rw [linearIndependentModOn_iff] at ih ⊢
        exact linearIndependentMod_pow_of_gradedFinrank_stable p z hn hl (fun g : generatorsLevelLE p z U hUF l => levelFamily p z U hUF l g)
          (fun g => (mem_inf.1 (levelFamily_mem_interFiltration p z U hUF l g ((mem_generatorsLevelLE p z U hUF).1 g.2))).2) ih
      · intro c' _ g hg
        have h0 := (mem_generatorsLevelLE p z U hUF).1 hg
        have := numLevelGenerators_eq_zero p z U hUF hU0 (e := g.1) (by omega)
        have := g.2.2
        omega
    have hOc : ∀ g ∈ generatorsLevelLE p z U hUF l, c g = 0 := by
      apply hold c
      have : ∑ g ∈ generatorsLevelLE p z U hUF l, c g • levelFamily p z U hUF l g ^ p = O :=
        Finset.sum_congr rfl fun g hg => by rw [levelFamily_succ p z U hUF l g ((mem_generatorsLevelLE p z U hUF).1 hg)]
      rw [this]; exact hOL
    intro g hg
    have hgl := (mem_generatorsLevelLE p z U hUF).1 hg
    by_cases h : g.1 ≤ l
    · exact hOc g ((mem_generatorsLevelLE p z U hUF).2 h)
    · obtain ⟨e, k⟩ := g
      have he : e = l + 1 := by simp only at hgl h; omega
      subst he
      exact hCoeffSuccZero k

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration
