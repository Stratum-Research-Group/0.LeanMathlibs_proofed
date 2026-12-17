import Desingularization.WeakFactorization.StarExchange.Stars
import Desingularization.WeakFactorization.Fans.StarSubdivisionProjective
import Desingularization.WeakFactorization.Fans.IsIsolatedWall.Setting
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarExchange
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem mem_cones_iff_of_single {A B : RegularFan m} {n : Fin m → ℤ} {P : Finset (Fin m → ℤ)}
    (hoff : ∀ σ, (σ ∈ A.cones ∧ ¬ {n} ⊆ σ) ↔ (σ ∈ B.cones ∧ ¬ P ⊆ σ))
    (hlink : ∀ ρ, (ρ ∈ A.cones ∧ ¬ {n} ⊆ ρ ∧ ρ ∪ {n} ∈ A.cones) ↔ (ρ ∈ B.cones ∧ ¬ P ⊆ ρ ∧ ρ ∪ P ∈ B.cones))
    (σ : Finset (Fin m → ℤ)) :
    σ ∈ A.cones ↔ (σ ∈ B.cones ∧ ¬ P ⊆ σ) ∨ ∃ ρ ∈ B.cones, ¬ P ⊆ ρ ∧ ρ ∪ P ∈ B.cones ∧ σ = insert n ρ := by
  constructor
  · intro hσ
    by_cases hn : n ∈ σ
    · right
      have hρA : σ.erase n ∈ A.cones := A.face_mem σ hσ _ (Finset.erase_subset n σ)
      have hnρ : ¬ {n} ⊆ σ.erase n := by simp
      have hun : σ.erase n ∪ {n} = σ := by
        rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hn]
      obtain ⟨h1, h2, h3⟩ := (hlink (σ.erase n)).1 ⟨hρA, hnρ, by rw [hun]; exact hσ⟩
      exact ⟨σ.erase n, h1, h2, h3, (Finset.insert_erase hn).symm⟩
    · left
      exact (hoff σ).1 ⟨hσ, by simpa using hn⟩
  · rintro (h | ⟨ρ, hρ, hP, hρP, rfl⟩)
    · exact ((hoff σ).2 h).1
    · obtain ⟨-, -, h3⟩ := (hlink ρ).2 ⟨hρ, hP, hρP⟩
      rwa [Finset.union_comm, ← Finset.insert_eq] at h3

theorem exchange_move : ExchangeMove := by
  unfold ExchangeMove
  intro m Δ₀ A B N P hAref hAproj hN hP hNne hPne hsum hoff hlink
  unfold ElementaryMove
  rcases Nat.lt_or_ge N.card 2 with hNc | hNc
  · obtain ⟨n, rfl⟩ : ∃ n, N = {n} := Finset.card_eq_one.1 (by have := hNne.card_pos; omega)
    have key := mem_cones_iff_of_single hoff hlink
    rcases Nat.lt_or_ge P.card 2 with hPc | hPc
    · obtain ⟨p, rfl⟩ : ∃ p, P = {p} := Finset.card_eq_one.1 (by have := hPne.card_pos; omega)
      have hpn : n = p := by simpa using hsum
      subst hpn
      left
      ext σ
      rw [key σ]
      constructor
      · rintro (⟨h, -⟩ | ⟨ρ, -, -, h, rfl⟩)
        · exact h
        · rwa [Finset.union_comm, ← Finset.insert_eq] at h
      · intro hσ
        by_cases hp : n ∈ σ
        · right
          refine ⟨σ.erase n, B.face_mem σ hσ _ (Finset.erase_subset n σ), by simp, ?_,
            (Finset.insert_erase hp).symm⟩
          rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hp]
          exact hσ
        · left
          exact ⟨hσ, by simpa using hp⟩
    · right; left
      refine ⟨P, Or.inr ⟨hP, hPc, fun σ => ?_⟩⟩
      rw [key σ, ← hsum, Finset.sum_singleton]
  · rcases Nat.lt_or_ge P.card 2 with hPc | hPc
    · obtain ⟨p, rfl⟩ : ∃ p, P = {p} := Finset.card_eq_one.1 (by have := hPne.card_pos; omega)
      have key := mem_cones_iff_of_single (A := B) (B := A) (n := p) (P := N)
        (fun σ => (hoff σ).symm) (fun ρ => (hlink ρ).symm)
      right; left
      refine ⟨N, Or.inl ⟨hN, hNc, fun σ => ?_⟩⟩
      rw [key σ, hsum, Finset.sum_singleton]
    · right; right
      obtain ⟨C, hC⟩ := exists_isStar A hN hNc
      obtain ⟨hCref, hCproj⟩ := starSubdivision_projective m Δ₀ A C N hAref hAproj hC
      have hC' := hC
      obtain ⟨-, -, hCiff⟩ := hC'
      refine ⟨C, hCref, hCproj, ⟨N, hC⟩, P, hP, hPc, fun σ => ?_⟩
      rw [hCiff σ, hoff σ, hsum]
      apply or_congr_right
      constructor
      · rintro ⟨ρ, hρ, h1, h2, rfl⟩
        obtain ⟨g1, g2, g3⟩ := (hlink ρ).1 ⟨hρ, h1, h2⟩
        exact ⟨ρ, g1, g2, g3, rfl⟩
      · rintro ⟨ρ, hρ, h1, h2, rfl⟩
        obtain ⟨g1, g2, g3⟩ := (hlink ρ).2 ⟨hρ, h1, h2⟩
        exact ⟨ρ, g1, g2, g3, rfl⟩

end Desingularization.WeakFactorization.StarExchange
