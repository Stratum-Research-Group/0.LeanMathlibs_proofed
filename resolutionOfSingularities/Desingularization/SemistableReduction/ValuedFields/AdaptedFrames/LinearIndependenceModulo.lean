import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrobeniusSpan
open Module Submodule

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg]

def LinearIndependentModuloSubmodule {ι : Type*} (W : Submodule E Rg) (s : Finset ι) (x : ι → Rg) : Prop :=
  ∀ c : ι → E, ∑ i ∈ s, c i • x i ∈ W → ∀ i ∈ s, c i = 0

theorem linearIndependent_mod_iff {ι : Type*} [DecidableEq ι] (W : Submodule E Rg) (s : Finset ι) (x : ι → Rg) :
    LinearIndependentModuloSubmodule W s x ↔ LinearIndependentModulo W (fun i : s => x i) := by
  constructor
  · intro h c hc i
    have := h (fun j => if hj : j ∈ s then c ⟨j, hj⟩ else 0) ?_ i i.2
    · simpa using this
    · rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
      have e : ∑ j : s, (if hj : (j : ι) ∈ s then c ⟨j, hj⟩ else 0) • x j = ∑ j : s, c j • x j :=
        Finset.sum_congr rfl (fun j _ => by rw [dif_pos j.2])
      rw [e]; exact hc
  · intro h c hc i hi
    have := h (fun j => c j) (by rw [← Finset.sum_attach, ← Finset.univ_eq_attach] at hc; exact hc) ⟨i, hi⟩
    exact this

theorem card_le_of_linearIndependent_mod {ι : Type*} (W V : Submodule E Rg) [FiniteDimensional E V] (hWV : W ≤ V)
    (s : Finset ι) (x : ι → Rg) (hx : LinearIndependentModuloSubmodule W s x) (hxV : ∀ i ∈ s, x i ∈ V) :
    s.card + finrank E W ≤ finrank E V := by
  classical
  have : FiniteDimensional E W := Submodule.finiteDimensional_of_le hWV
  have h := finrank_sup_span_of_linearIndependent_mod W (fun i : s => x i) ((linearIndependent_mod_iff W s x).1 hx)
  have hle : W ⊔ span E (Set.range fun i : s => x i) ≤ V :=
    sup_le hWV (span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxV i i.2))
  have h2 := Submodule.finrank_mono hle
  rw [Fintype.card_coe] at h
  omega

theorem exists_complement_family (W V : Submodule E Rg) [FiniteDimensional E V] (hWV : W ≤ V) :
    ∃ (r : ℕ) (x : Fin r → Rg), (∀ k, x k ∈ V) ∧ LinearIndependentModulo W x ∧ V ≤ W ⊔ span E (Set.range x) := by
  have : FiniteDimensional E W := Submodule.finiteDimensional_of_le hWV
  suffices H : ∀ d, ∀ (r : ℕ) (x : Fin r → Rg), (∀ k, x k ∈ V) → LinearIndependentModulo W x →
      finrank E V - (finrank E W + r) = d →
      ∃ (r : ℕ) (x : Fin r → Rg), (∀ k, x k ∈ V) ∧ LinearIndependentModulo W x ∧ V ≤ W ⊔ span E (Set.range x) from
    H _ 0 Fin.elim0 (fun k => k.elim0) (fun c _ i => i.elim0) rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro r x hxV hx hd
  by_cases hV : V ≤ W ⊔ span E (Set.range x)
  · exact ⟨r, x, hxV, hx, hV⟩
  obtain ⟨v, hvV, hvn⟩ := Set.not_subset.1 hV
  have hx' : LinearIndependentModulo W (Fin.snoc x v : Fin (r + 1) → Rg) := by
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra hne
      apply hvn
      have h1 : v = (c (Fin.last r))⁻¹ • ((∑ i : Fin r, c i.castSucc • x i + c (Fin.last r) • v) -
          ∑ i : Fin r, c i.castSucc • x i) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h1]
      exact smul_mem _ _ (sub_mem (mem_sup_left hc)
        (mem_sup_right (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))))
    rw [hlast, zero_smul, add_zero] at hc
    have h2 := hx (fun i => c i.castSucc) hc
    intro i
    refine Fin.lastCases hlast (fun j => h2 j) i
  have hxV' : ∀ k, (Fin.snoc x v : Fin (r + 1) → Rg) k ∈ V := by
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.snoc_last]; exact hvV
    · simp only [Fin.snoc_castSucc]; exact hxV j
  have hfin := finrank_sup_span_of_linearIndependent_mod W _ hx'
  have hle : W ⊔ span E (Set.range (Fin.snoc x v : Fin (r + 1) → Rg)) ≤ V :=
    sup_le hWV (span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxV' i))
  have h2 := Submodule.finrank_mono hle
  rw [Fintype.card_fin] at hfin
  exact ih _ (by omega) _ _ hxV' hx' rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo
