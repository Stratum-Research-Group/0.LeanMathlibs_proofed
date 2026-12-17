import Foliation.AllRanks.Resolution.ScaledFieldDegreeStep

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution TransformNear

namespace InvariantDrop

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank}
variable {q1 : Ideal ci.chartRing}

lemma memNear_chartTransform_words (G : Set (Fin Δ.rank → M)) (S' : Set (ci.chartRing × ℚ)) (ι' : ℚ) (k : ℕ)
    (hstep : ∀ θ ∈ G, ∀ (y : M) (e : ℚ) (n : ℤ), TransformNear.MemNear ci q1 (reesOfGens S' e) (chartTransform ci y n) →
      TransformNear.MemNear ci q1 (reesOfGens S' (e - ι')) (chartTransform ci (Δ.action θ y) (n - k)))
    (g : M) (e : ℚ) (n : ℤ) (hg : TransformNear.MemNear ci q1 (reesOfGens S' e) (chartTransform ci g n)) :
    ∀ m : ℕ, ∀ y ∈ Δ.iteratedActions G g m, TransformNear.MemNear ci q1 (reesOfGens S' (e - m * ι')) (chartTransform ci y (n - m * k))
  | 0, y, hy => by
    simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy
    subst hy; simpa using hg
  | m + 1, y, hy => by
    obtain ⟨θ, hθ, z, hz, rfl⟩ := hy
    have := hstep θ hθ z _ _ (memNear_chartTransform_words G S' ι' k hstep g e n hg m z hz)
    have e1 : e - (m : ℚ) * ι' - ι' = e - ((m + 1 : ℕ) : ℚ) * ι' := by push_cast; ring
    have e2 : n - (m : ℤ) * k - k = n - ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rw [e1, e2] at this
    exact this

theorem memNear_chartTransform_rees_coeffGens (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (S' : Set (ci.chartRing × ℚ)) (ι' : ℚ) (k : ℕ)
    (hk : (k : ℚ) = ci.denominator * ι')
    (hstep : ∀ θ ∈ G, ∀ (y : M) (e : ℚ) (n : ℤ), TransformNear.MemNear ci q1 (reesOfGens S' e) (chartTransform ci y n) →
      TransformNear.MemNear ci q1 (reesOfGens S' (e - ι')) (chartTransform ci (Δ.action θ y) (n - k)))
    (hS : ∀ p ∈ S, ∃ n : ℤ, (n : ℚ) = ci.denominator * p.2 ∧ TransformNear.MemNear ci q1 (reesOfGens S' p.2) (chartTransform ci p.1 n)) :
    ∀ p ∈ Δ.coeffGens G S ι', ∃ n : ℤ, (n : ℚ) = ci.denominator * p.2 ∧ TransformNear.MemNear ci q1 (reesOfGens S' p.2) (chartTransform ci p.1 n) := by
  rintro ⟨y, b'⟩ ⟨g, b, m, hgb, hy, hb', -⟩
  obtain ⟨n, hn, hNL⟩ := hS (g, b) hgb
  refine ⟨n - m * k, ?_, ?_⟩
  · simp only at hb' ⊢
    rw [hb']; push_cast; rw [hn, hk]; ring
  · simp only at hb' ⊢
    rw [hb']
    exact memNear_chartTransform_words G S' ι' k hstep g b n hNL m y hy

end InvariantDrop

end Foliation.AllRanks.Resolution

end
