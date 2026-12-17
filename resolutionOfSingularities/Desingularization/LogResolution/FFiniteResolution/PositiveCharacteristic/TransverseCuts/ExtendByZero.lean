import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogCoordinatesOfResidueImage
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ξ : Subalgebra k K}

noncomputable def extendByZero (ρ : ξ →ₐ[k] K') (f : K) : K' := by
  classical exact if h : f ∈ ξ then ρ ⟨f, h⟩ else 0

variable {ρ : ξ →ₐ[k] K'}

theorem extendByZero_of_mem {f : K} (h : f ∈ ξ) : extendByZero ρ f = ρ ⟨f, h⟩ := by
  unfold extendByZero
  simp [h]

theorem extendByZero_add {f g : K} (hf : f ∈ ξ) (hg : g ∈ ξ) : extendByZero ρ (f + g) = extendByZero ρ f + extendByZero ρ g := by
  rw [extendByZero_of_mem hf, extendByZero_of_mem hg, extendByZero_of_mem (ξ.add_mem hf hg), ← map_add]
  rfl

theorem extendByZero_mul {f g : K} (hf : f ∈ ξ) (hg : g ∈ ξ) : extendByZero ρ (f * g) = extendByZero ρ f * extendByZero ρ g := by
  rw [extendByZero_of_mem hf, extendByZero_of_mem hg, extendByZero_of_mem (ξ.mul_mem hf hg), ← map_mul]
  rfl

theorem extendByZero_sum {n : ℕ} (f : Fin n → K) (hf : ∀ l, f l ∈ ξ) : extendByZero ρ (∑ l, f l) = ∑ l, extendByZero ρ (f l) := by
  have key : ∀ s : Finset (Fin n),
      extendByZero ρ (∑ l ∈ s, f l) = ∑ l ∈ s, extendByZero ρ (f l) ∧ (∑ l ∈ s, f l) ∈ ξ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨by rw [extendByZero_of_mem ξ.zero_mem]; exact map_zero ρ, ξ.zero_mem⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨by rw [extendByZero_add (hf a) ih.2, ih.1], ξ.add_mem (hf a) ih.2⟩
  exact (key Finset.univ).1

theorem extendByZero_eq_zero_of_mem_nonUnitsIn (hρ : IsResidueMap ξ ρ) {f : K} (hf : f ∈ nonUnitsIn ξ) : extendByZero ρ f = 0 := by
  rw [extendByZero_of_mem hf.1]
  exact (hρ.2 _).2 hf.2

theorem extendByZero_add_of_mem_nonUnitsIn (hξl : IsLocalSubalgebra ξ) (hρ : IsResidueMap ξ ρ) {f g : K} (hf : f ∈ ξ) (hg : g ∈ nonUnitsIn ξ) :
    extendByZero ρ (f + g) = extendByZero ρ f := by
  rw [extendByZero_add hf hg.1, extendByZero_eq_zero_of_mem_nonUnitsIn hρ hg, add_zero]

theorem extendByZero_one : extendByZero ρ (1 : K) = 1 := by
  rw [extendByZero_of_mem ξ.one_mem]
  exact map_one ρ

theorem extendByZero_eq_zero_iff (hρ : IsResidueMap ξ ρ) {f : K} (hf : f ∈ ξ) : extendByZero ρ f = 0 ↔ f ∈ nonUnitsIn ξ := by
  rw [extendByZero_of_mem hf, hρ.2]
  exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩

theorem derivation_mem_nonUnitsIn_of_mem_sq (hξl : IsLocalSubalgebra ξ) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (hD : ∀ g ∈ ξ, D g ∈ ξ) {f : K}
    (hf : f ∈ ((Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) : Submodule ξ K) : Set K)) :
    D f ∈ nonUnitsIn ξ := by
  have hsp : ∀ x, x ∈ Submodule.span ξ (nonUnitsIn ξ) → x ∈ nonUnitsIn ξ := fun x hx => by
    rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hξl]
    exact hx
  refine Submodule.mul_induction_on (C := fun f => D f ∈ nonUnitsIn ξ) hf ?_ ?_
  · intro m hm n hn
    have hm' := hsp m hm
    have hn' := hsp n hn
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem_nonUnitsIn hξl ?_ ?_
    · rw [mul_comm]
      exact mul_mem_nonUnitsIn hξl (hD n hn'.1) hm'
    · rw [mul_comm]
      exact mul_mem_nonUnitsIn hξl (hD m hm'.1) hn'
  · intro x y hx hy
    rw [map_add]
    exact add_mem_nonUnitsIn hξl hx hy

theorem extendByZero_derivation_sum (hξl : IsLocalSubalgebra ξ) (hρ : IsResidueMap ξ ρ) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K)
    (hD : ∀ g ∈ ξ, D g ∈ ξ) {n : ℕ}
    (a w : Fin n → K) (ha : ∀ l, a l ∈ ξ) (hw : ∀ l, w l ∈ nonUnitsIn ξ) :
    extendByZero ρ (D (∑ l, a l * w l)) = ∑ l, extendByZero ρ (a l) * extendByZero ρ (D (w l)) := by
  have e : D (∑ l, a l * w l) = ∑ l, a l * D (w l) + ∑ l, w l * D (a l) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : ∀ l, a l * D (w l) ∈ ξ := fun l => ξ.mul_mem (ha l) (hD _ (hw l).1)
  have h2 : ∑ l, w l * D (a l) ∈ nonUnitsIn ξ := by
    have : ∀ s : Finset (Fin n), ∑ l ∈ s, w l * D (a l) ∈ nonUnitsIn ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩
      | insert b s hb ih =>
        rw [Finset.sum_insert hb]
        refine add_mem_nonUnitsIn hξl ?_ ih
        rw [mul_comm]
        exact mul_mem_nonUnitsIn hξl (hD _ (ha b)) (hw b)
    exact this _
  have hs1 : (∑ l, a l * D (w l)) ∈ ξ := ξ.sum_mem fun l _ => h1 l
  rw [e, extendByZero_add_of_mem_nonUnitsIn hξl hρ hs1 h2, extendByZero_sum _ h1]
  apply Finset.sum_congr rfl
  intro l _
  rw [extendByZero_mul (ha l) (hD _ (hw l).1)]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
