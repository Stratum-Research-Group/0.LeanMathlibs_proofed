import Desingularization.WeakFactorization.Fans.Cobordism.LocalCones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem le_sum_sum_sum_sum {α β γ δ : Type*} (s : Finset α) (t : α → Finset β) (u : α → β → Finset γ)
    (w : α → β → γ → Finset δ) (f : α → β → γ → δ → ℚ) (hf : ∀ a b c d, 0 ≤ f a b c d)
    {a : α} {b : β} {c : γ} {d : δ} (ha : a ∈ s) (hb : b ∈ t a) (hc : c ∈ u a b) (hd : d ∈ w a b c) :
    f a b c d ≤ ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d := by
  have h4 : f a b c d ≤ ∑ d ∈ w a b c, f a b c d :=
    Finset.single_le_sum (fun d _ => hf a b c d) hd
  have h3 : ∑ d ∈ w a b c, f a b c d ≤ ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d :=
    Finset.single_le_sum (f := fun c => ∑ d ∈ w a b c, f a b c d)
      (fun c _ => Finset.sum_nonneg fun d _ => hf a b c d) hc
  have h2 : ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d ≤
      ∑ b ∈ t a, ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d :=
    Finset.single_le_sum (f := fun b => ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d)
      (fun b _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => hf a b c d) hb
  have h1 : ∑ b ∈ t a, ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d ≤
      ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d :=
    Finset.single_le_sum (f := fun a => ∑ b ∈ t a, ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d)
      (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        Finset.sum_nonneg fun d _ => hf a b c d) ha
  exact h4.trans (h3.trans (h2.trans h1))

theorem sum_sum_sum_sum_nonneg {α β γ δ : Type*} (s : Finset α) (t : α → Finset β) (u : α → β → Finset γ)
    (w : α → β → γ → Finset δ) (f : α → β → γ → δ → ℚ) (hf : ∀ a b c d, 0 ≤ f a b c d) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u a b, ∑ d ∈ w a b c, f a b c d := by
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun d _ => hf a b c d

private theorem exists_local_bound_of_maximalConesOver {m : ℕ} {Δ₀ Δ' : RegularFan m}
    {ψ : (Fin m → ℚ) → ℚ} (hyp : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ : Finset (Fin m → ℤ)}
    (hσ₀ : σ₀ ∈ Δ₀.cones) {C : Finset (Fin (m + 1) → ℤ)}
    (hC : C ∈ maximalConesOver Δ₀ Δ' ψ σ₀) :
    ∃ K : ℚ, ∀ D : ℚ, 1 ≤ D → K ≤ D → ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ,
      ∀ q ∈ verticesOver Δ₀ Δ' ψ σ₀, lexHeight Δ₀ D q ≤ ℓ (toRatVec q) ∧
        (lexHeight Δ₀ D q = ℓ (toRatVec q) ↔ q ∈ C) := by
  obtain ⟨p, hp, Q, hQ, hsub, hcard, rfl⟩ := maximalConesOver_eq hyp hσ₀ hC
  obtain ⟨G, hG⟩ := upperHeightConcave Δ₀ Δ' ψ hyp (lexAbove σ₀ p) (lexAbove_mem_cones hσ₀ p)
    Q hQ hsub hcard
  obtain ⟨b, hb⟩ := Δ₀.unimodular σ₀ hσ₀
  obtain ⟨B, hB₁, hB₂⟩ := exists_rat_basis_of_int_basis b
  set S₁ : ℚ := ∑ v ∈ σ₀, |G (toRatVec p) / G (toRatVec v)| with hS₁
  set S₂ : ℚ := ∑ w ∈ rays Δ',
    |(upperHeight Δ₀ Δ' ψ (toRatVec w) - G (projectionAbove b B σ₀ p (toRatVec w))) /
      G (toRatVec p)| with hS₂
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + (S₁ + S₂), fun D hD hKD => ⟨localHeightFunctional Δ₀ D b B σ₀ p G, ?_⟩⟩
  refine lexHeight_le_localHeightFunctional hyp hσ₀ b B hb hB₁ hB₂ hp hQ hsub G hG hD ?_ ?_
  · intro v hv _
    have h₁ : |G (toRatVec p) / G (toRatVec v)| ≤ S₁ :=
      Finset.single_le_sum (f := fun v => |G (toRatVec p) / G (toRatVec v)|)
        (fun _ _ => abs_nonneg _) hv
    have h₂ := le_abs_self (G (toRatVec p) / G (toRatVec v))
    linarith
  · intro w hw _
    have h₁ : |(upperHeight Δ₀ Δ' ψ (toRatVec w) - G (projectionAbove b B σ₀ p (toRatVec w))) /
        G (toRatVec p)| ≤ S₂ :=
      Finset.single_le_sum (f := fun w =>
        |(upperHeight Δ₀ Δ' ψ (toRatVec w) - G (projectionAbove b B σ₀ p (toRatVec w))) /
          G (toRatVec p)|) (fun _ _ => abs_nonneg _) hw
    have h₂ := le_abs_self ((upperHeight Δ₀ Δ' ψ (toRatVec w) -
      G (projectionAbove b B σ₀ p (toRatVec w))) / G (toRatVec p))
    linarith

theorem existsConvexHeightBase : ExistsConvexHeightBase := by
  intro m Δ₀ Δ' ψ hyp
  classical
  have hK : ∀ (σ₀ : Finset (Fin m → ℤ)) (C : Finset (Fin (m + 1) → ℤ)), ∃ K : ℚ,
      σ₀ ∈ Δ₀.cones → C ∈ maximalConesOver Δ₀ Δ' ψ σ₀ → ∀ D : ℚ, 1 ≤ D → K ≤ D →
        ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ q ∈ verticesOver Δ₀ Δ' ψ σ₀,
          lexHeight Δ₀ D q ≤ ℓ (toRatVec q) ∧ (lexHeight Δ₀ D q = ℓ (toRatVec q) ↔ q ∈ C) := by
    intro σ₀ C
    by_cases h : σ₀ ∈ Δ₀.cones ∧ C ∈ maximalConesOver Δ₀ Δ' ψ σ₀
    · obtain ⟨K, hK⟩ := exists_local_bound_of_maximalConesOver hyp h.1 h.2
      exact ⟨K, fun _ _ => hK⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose K hK using hK
  have hT : 0 ≤ ∑ σ ∈ Δ₀.cones, ∑ C ∈ maximalConesOver Δ₀ Δ' ψ σ, |K σ C| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ σ ∈ Δ₀.cones, ∑ C ∈ maximalConesOver Δ₀ Δ' ψ σ, |K σ C|, ?_⟩
  intro σ₀ hσ₀ C hC
  have hle : |K σ₀ C| ≤ ∑ σ ∈ Δ₀.cones, ∑ C ∈ maximalConesOver Δ₀ Δ' ψ σ, |K σ C| := by
    have h := le_sum_sum_sum_sum Δ₀.cones (fun σ => maximalConesOver Δ₀ Δ' ψ σ)
      (fun _ _ => ({()} : Finset Unit)) (fun _ _ _ => ({()} : Finset Unit))
      (fun σ C _ _ => |K σ C|) (fun _ _ _ _ => abs_nonneg _) hσ₀ hC
      (Finset.mem_singleton_self ()) (Finset.mem_singleton_self ())
    simpa only [Finset.sum_singleton] using h
  have hKle := le_abs_self (K σ₀ C)
  obtain ⟨ℓ, hℓ⟩ := hK σ₀ C hσ₀ hC (1 + ∑ σ ∈ Δ₀.cones, ∑ C ∈ maximalConesOver Δ₀ Δ' ψ σ, |K σ C|)
    (by linarith) (by linarith)
  exact ⟨ℓ, hℓ⟩

end Desingularization.WeakFactorization.Fans.Cobordism
