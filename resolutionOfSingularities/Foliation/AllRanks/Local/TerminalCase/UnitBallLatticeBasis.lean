import Foliation.AllRanks.Local.Statement.ConnectionMatrices
import Foliation.AllRanks.Local.TerminalCase.AlmostFlatConnectionStableLattice

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Matrix Local.Statement

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

variable (Ω) in

def normLeOneSubring : Subring Ω where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg b) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by intro a ha; simpa using ha

theorem mem_normLeOneSubring {a : Ω} : a ∈ normLeOneSubring Ω ↔ ‖a‖ ≤ 1 := Iff.rfl

theorem span_erase_eq_of_mem_span_erase {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq M]
    (G : Finset M) {v0 : M} (hv0 : v0 ∈ G) (h : v0 ∈ Submodule.span R ((G.erase v0 : Finset M) : Set M)) :
    Submodule.span R ((G.erase v0 : Finset M) : Set M) = Submodule.span R (G : Set M) := by
  conv_rhs => rw [← Finset.insert_erase hv0]
  rw [Finset.coe_insert, Submodule.span_insert_eq_span h]

theorem exists_isUnit_det_rows_span_normLeOneSubring {q : ℕ} (G : Finset (Fin q → Ω)) (hG : Submodule.span Ω (G : Set (Fin q → Ω)) = ⊤) :
    ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧
      Submodule.span (normLeOneSubring Ω) (Set.range P) = Submodule.span (normLeOneSubring Ω) (G : Set (Fin q → Ω)) := by
  classical
  induction G using Finset.strongInduction with
  | H G IH =>
  by_cases hli : LinearIndependent Ω (Subtype.val : ↥(G : Set (Fin q → Ω)) → (Fin q → Ω))
  · have hcard : Fintype.card ↥(G : Set (Fin q → Ω)) = q := by
      have h1 := (linearIndependent_iff_card_eq_finrank_span.mp hli)
      rw [Set.finrank, Subtype.range_coe, hG, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    let e : Fin q ≃ ↥(G : Set (Fin q → Ω)) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨Matrix.of fun i => (e i).1, ?_, ?_⟩
    · exact (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective))
    · congr 1
      ext v
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hv; exact ⟨e.symm ⟨v, hv⟩, by show ((e (e.symm ⟨v, hv⟩)) : Fin q → Ω) = v; simp⟩
  · obtain ⟨g, hsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hli
    obtain ⟨m0, -, hm0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖g i‖) ⟨i0, Finset.mem_univ _⟩
    have hgm0 : g m0 ≠ 0 := by
      intro h0; apply hi0; have := hm0 i0 (Finset.mem_univ _); rw [h0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    have hmem : (m0 : Fin q → Ω) ∈ Submodule.span (normLeOneSubring Ω) ((G.erase m0.1 : Finset _) : Set (Fin q → Ω)) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • (i : Fin q → Ω)) (Finset.mem_univ m0)
      rw [hsum] at hsplit
      have hx : (m0 : Fin q → Ω) = ∑ i ∈ Finset.univ.erase m0, (-(g i / g m0)) • (i : Fin q → Ω) := by
        have : g m0 • (m0 : Fin q → Ω) = -∑ i ∈ Finset.univ.erase m0, g i • (i : Fin q → Ω) :=
          eq_neg_of_add_eq_zero_left hsplit
        calc (m0 : Fin q → Ω) = (g m0)⁻¹ • (g m0 • (m0 : Fin q → Ω)) := by
              rw [smul_smul, inv_mul_cancel₀ hgm0, one_smul]
          _ = _ := by
              rw [this, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, neg_smul, div_eq_inv_mul]
      suffices hs : ∑ i ∈ Finset.univ.erase m0, (-(g i / g m0)) • (i : Fin q → Ω) ∈
          Submodule.span (normLeOneSubring Ω) ((G.erase m0.1 : Finset _) : Set (Fin q → Ω)) by rwa [← hx] at hs
      refine Submodule.sum_mem _ fun i hi => ?_
      have hc : -(g i / g m0) ∈ normLeOneSubring Ω := by
        rw [mem_normLeOneSubring, norm_neg, norm_div]
        exact div_le_one_of_le₀ (hm0 i (Finset.mem_univ _)) (norm_nonneg _)
      have : (-(g i / g m0)) • (i : Fin q → Ω) = (⟨_, hc⟩ : normLeOneSubring Ω) • (i : Fin q → Ω) := rfl
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨i.2, fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)⟩
    have hmemΩ : (m0 : Fin q → Ω) ∈ Submodule.span Ω ((G.erase m0.1 : Finset _) : Set (Fin q → Ω)) := by
      have := Submodule.span_le_restrictScalars (normLeOneSubring Ω) Ω ((G.erase m0.1 : Finset _) : Set (Fin q → Ω))
      exact this hmem
    obtain ⟨P, hP, hspan⟩ := IH (G.erase m0.1) (Finset.erase_ssubset m0.2)
      (by rw [span_erase_eq_of_mem_span_erase _ m0.2 hmemΩ, hG])
    exact ⟨P, hP, by rw [hspan, span_erase_eq_of_mem_span_erase _ m0.2 hmem]⟩

theorem isIntegralMatrix_mul_inv_of_rows_mem_span {q : ℕ} (P P' : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det)
    (h : ∀ i, P' i ∈ Submodule.span (normLeOneSubring Ω) (Set.range P)) : IsIntegralMatrix (P' * P⁻¹) := by
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun (normLeOneSubring Ω)).mp (h i)
  let A' : Matrix (Fin q) (Fin q) Ω := fun i s => (A i s : Ω)
  have hP' : P' = A' * P := by
    funext i t
    rw [← hA i]
    simp only [Finset.sum_apply, A']
    rfl
  have : P' * P⁻¹ = A' := by rw [hP', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
  rw [this]
  intro i s; exact (A i s).2

end Foliation.AllRanks.Local.TerminalCase
