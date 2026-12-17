import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

section
variable {Eb O' B T : Type*} [Field Eb] [CommRing O'] [CommRing B] [CommRing T] (j : O' →+* Eb) (κ : O' →+* B)

theorem sum_mul_eq_add_sum_succAbove (a : Eb →+* T) (m : B →+* T) (ham : ∀ y, m (κ y) = a (j y)) (n : ℕ) (c : Fin (n + 1) → Eb) (b : Fin (n + 1) → B)
    (y : Fin (n + 1) → O') (i₀ : Fin (n + 1)) (h1 : j (y i₀) = 1) :
    ∑ i, a (c i) * m (b i) = a (c i₀) * m (∑ i, κ (y i) * b i) +
      ∑ l, a (c (i₀.succAbove l) - c i₀ * j (y (i₀.succAbove l))) * m (b (i₀.succAbove l)) := by
  rw [map_sum, Finset.mul_sum, Fin.sum_univ_succAbove _ i₀,
    Fin.sum_univ_succAbove (fun i => a (c i₀) * m (κ (y i) * b i)) i₀,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · rw [map_mul, ham, h1, map_one, one_mul]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ham, map_sub, map_mul]
    ring

end

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem sum_mul_mem_map_ker_of_sum_eq_zero (L : FunctionFieldFormOverFracField g K) {O' B R : Type*} [CommRing O'] [CommRing B] [CommRing R] (j : O' →+* g.Eb)
    (hj : ∀ x ∈ L.E, g.vE x ≤ 1 → ∃ y, j y = x) (κ : O' →+* B) (φ : B →+* K)
    (hφκ : ∀ y, φ (κ y) = algebraMap g.Eb K (j y)) (hφ : ∀ b, ∃ z, L.incl z = φ b)
    (βs : B →+* R) (s : g.Eb →+* R) (hs : ∀ y, βs (κ y) = s (j y)) :
    ∀ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → B), ∑ i, algebraMap g.Eb K (c i) * φ (b i) = 0 →
      ∑ i, s (c i) * βs (b i) ∈ (RingHom.ker φ).map βs := by
  intro n
  induction n with
  | zero => intro c b _; simp
  | succ n ih =>
    intro c b h0
    by_cases hc : ∀ i, c i = 0
    · simp [hc]
    push Not at hc
    choose f hf using hφ
    obtain ⟨e, heE, ⟨i₁, hi₁⟩, hrel⟩ :=
      L.ld (n + 1) (fun i => f (b i)) c (by simpa only [hf] using h0) hc
    simp only [hf] at hrel
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun i => g.vE (e i)) ⟨0, Finset.mem_univ _⟩
    have hv0 : g.vE (e i₀) ≠ 0 := fun h => by
      have := hmax i₁ (Finset.mem_univ _)
      rw [h] at this
      exact hi₁ ((map_eq_zero g.vE).1 (le_antisymm this zero_le))
    have he0 : e i₀ ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    choose y hy using fun i => hj (e i / e i₀) (L.E.div_mem (heE i) (heE i₀)) (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) zero_le)
    have h1 : j (y i₀) = 1 := by rw [hy, div_self he0]
    have ht : (∑ i, κ (y i) * b i) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sum]
      have : ∑ i, φ (κ (y i) * b i) =
          (algebraMap g.Eb K (e i₀))⁻¹ * ∑ i, algebraMap g.Eb K (e i) * φ (b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hφκ, hy, map_div₀]
        ring
      rw [this, hrel, mul_zero]
    have e1 := sum_mul_eq_add_sum_succAbove j κ (algebraMap g.Eb K) φ hφκ n c b y i₀ h1
    rw [h0, (RingHom.mem_ker).1 ht, mul_zero, zero_add] at e1
    rw [sum_mul_eq_add_sum_succAbove j κ s βs hs n c b y i₀ h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ht)) (ih _ _ e1.symm)

theorem exists_eq_sum_mul_of_subring_closure_eq_top {Eb B R : Type*} [Field Eb] [CommRing B] [CommRing R] (βs : B →+* R) (s : Eb →+* R)
    (h : Subring.closure (Set.range βs ∪ Set.range s) = ⊤) (z : R) :
    ∃ (n : ℕ) (c : Fin n → Eb) (b : Fin n → B), z = ∑ i, s (c i) * βs (b i) := by
  let _ := s.toAlgebra
  have h1 : Algebra.adjoin Eb (Set.range βs) = ⊤ := by
    apply Subalgebra.toSubring_injective
    rw [Algebra.adjoin_eq_ring_closure, Set.union_comm]
    exact h
  have h2 : Submodule.span Eb (Set.range βs) = ⊤ := by
    have := Algebra.adjoin_eq_span Eb (Set.range βs)
    rw [h1, Algebra.top_toSubmodule] at this
    rw [this]
    congr 1
    exact congrArg (fun S : Submonoid R => (S : Set R))
      (Submonoid.closure_eq (MonoidHom.mrange (βs : B →* R))).symm
  have hz : z ∈ Submodule.span Eb (Set.range βs) := h2 ▸ Submodule.mem_top
  obtain ⟨n, c, w, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose b hb using fun i => (w i).2
  exact ⟨n, c, b, Finset.sum_congr rfl fun i _ => by rw [hb, Algebra.smul_def]; rfl⟩

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
