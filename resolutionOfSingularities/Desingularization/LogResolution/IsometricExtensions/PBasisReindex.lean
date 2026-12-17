import Desingularization.LogResolution.IsometricExtensions.FiberSystem
universe u
namespace Desingularization.LogResolution.FiberSystems.PBasisReindex
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem isPBasis_reindex {R : Type u} [Field R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : IsPBasis t) : IsPBasis (fun i => t (σ i)) := by
  set q := ringExpChar R
  let φ : (ι → Fin q) ≃ (ι' → Fin q) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin q, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin q) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ q) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ q := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ q)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ q
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ q := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

theorem isPBasis_sum_elim_empty {R : Type u} [Field R] {e : ℕ} {t : Fin e → R} (h : IsPBasis t) :
    IsPBasis (Sum.elim (Fin.elim0 : Fin 0 → R) t) := by
  have h2 := isPBasis_reindex (Equiv.emptySum (Fin 0) (Fin e)) h
  convert h2 using 1
  funext i
  rcases i with i | i
  · exact i.elim0
  · rfl

theorem isRelativePBasis_bot_of_isPBasis {k L : Type u} [Field k] [Field L] [Algebra k L] {n : ℕ} (y : Fin n → L)
    (h : IsPBasis y) : Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k L) y := by
  refine ⟨0, Fin.elim0, ?_, isPBasis_sum_elim_empty h⟩
  rw [Set.range_eq_empty, IntermediateField.adjoin_empty]

end Desingularization.LogResolution.FiberSystems.PBasisReindex
