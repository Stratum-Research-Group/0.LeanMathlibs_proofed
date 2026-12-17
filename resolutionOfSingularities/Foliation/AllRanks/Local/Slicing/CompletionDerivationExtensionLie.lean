import Foliation.AllRanks.Local.Slicing.CompletionDerivationExtension

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section Lie

variable {P : SliceChoices D} {cmp : P.chart.R →+* ChartCompletion P.chart} {epsh : ChartCompletion P.chart →+* Ω}

theorem isCompletionExtension_lie {θ₁ θ₂ : Derivation k E E} {D₁ D₂ : Derivation k (localizedCompletion P.chart epsh) (localizedCompletion P.chart epsh)}
    (h₁ : IsCompletionExtension P cmp epsh θ₁ D₁) (h₂ : IsCompletionExtension P cmp epsh θ₂ D₂) : IsCompletionExtension P cmp epsh ⁅θ₁, θ₂⁆ ⁅D₁, D₂⁆ := by
  obtain ⟨s₁, hs₁, hR₁, W₁, hW₁, he₁⟩ := h₁
  obtain ⟨s₂, hs₂, hR₂, W₂, hW₂, he₂⟩ := h₂
  set A₁ : Derivation k E E := (s₁ : E) • θ₁
  set A₂ : Derivation k E E := (s₂ : E) • θ₂
  have hA₁ : ∀ z ∈ P.chart.R, A₁ z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR₁ z hz
  have hA₂ : ∀ z ∈ P.chart.R, A₂ z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact hR₂ z hz
  let a₁₂ : P.chart.R := ⟨A₁ s₂, hA₁ _ s₂.2⟩
  let a₂₁ : P.chart.R := ⟨A₂ s₁, hA₂ _ s₁.2⟩

  have hid : ∀ z : E, ((s₁ * s₂ * (s₁ * s₂) : P.chart.R) : E) * ⁅θ₁, θ₂⁆ z =
      ((s₁ * s₂ : P.chart.R) : E) * ⁅A₁, A₂⁆ z + ((-(s₁ * a₁₂) : P.chart.R) : E) * A₂ z + ((s₂ * a₂₁ : P.chart.R) : E) * A₁ z := by
    intro z
    simp only [a₁₂, a₂₁, A₁, A₂, Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul,
      Derivation.leibniz, Subalgebra.coe_mul, Subalgebra.coe_neg]
    ring
  have hlie := isCompletionDerivationExtension_lie P hA₁ hA₂ hW₁ hW₂
  have hlR : ∀ z ∈ P.chart.R, ⁅A₁, A₂⁆ z ∈ P.chart.R := fun z hz => by
    rw [Derivation.commutator_apply]; exact P.chart.R.sub_mem (hA₁ _ (hA₂ z hz)) (hA₂ _ (hA₁ z hz))
  have t1 := isCompletionDerivationExtension_smul P (s₁ * s₂) hlR hlie
  have t2 := isCompletionDerivationExtension_smul P (-(s₁ * a₁₂)) hA₂ hW₂
  have t3 := isCompletionDerivationExtension_smul P (s₂ * a₂₁) hA₁ hW₁
  have m1 : ∀ z ∈ P.chart.R, (((s₁ * s₂ : P.chart.R) : E) • ⁅A₁, A₂⁆) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem (s₁ * s₂).2 (hlR z hz)
  have m2 : ∀ z ∈ P.chart.R, (((-(s₁ * a₁₂) : P.chart.R) : E) • A₂) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem (-(s₁ * a₁₂)).2 (hA₂ z hz)
  have m3 : ∀ z ∈ P.chart.R, (((s₂ * a₂₁ : P.chart.R) : E) • A₁) z ∈ P.chart.R := fun z hz => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact P.chart.R.mul_mem (s₂ * a₂₁).2 (hA₁ z hz)
  have t12 := isCompletionDerivationExtension_add P m1 m2 t1 t2
  have m12 : ∀ z ∈ P.chart.R, ((((s₁ * s₂ : P.chart.R) : E) • ⁅A₁, A₂⁆) + (((-(s₁ * a₁₂) : P.chart.R) : E) • A₂)) z ∈ P.chart.R :=
    fun z hz => by rw [Derivation.add_apply]; exact P.chart.R.add_mem (m1 z hz) (m2 z hz)
  have t123 := isCompletionDerivationExtension_add P m12 m3 t12 t3
  refine ⟨s₁ * s₂ * (s₁ * s₂), fun h => ?_, fun z hz => ?_, _, isCompletionDerivationExtension_congr (fun z _ => ?_) t123, fun f => ?_⟩
  · rcases (isPrime_ttI P.chart).mem_or_mem h with h | h <;> exact ((isPrime_ttI P.chart).mem_or_mem h).elim hs₁ hs₂
  · rw [hid z]
    exact P.chart.R.add_mem (P.chart.R.add_mem (P.chart.R.mul_mem (s₁ * s₂).2 (hlR z hz))
      (P.chart.R.mul_mem (-(s₁ * a₁₂)).2 (hA₂ z hz))) (P.chart.R.mul_mem (s₂ * a₂₁).2 (hA₁ z hz))
  · simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hid z]
  ·
    set u₁ := toLocalizedCompletion P epsh (cmp s₁)
    set u₂ := toLocalizedCompletion P epsh (cmp s₂)
    set x := toLocalizedCompletion P epsh f
    have k3 := he₂ f
    have k3' := he₁ f
    have L1 : u₂ * D₁ (D₂ x) + D₂ x * D₁ u₂ = D₁ (toLocalizedCompletion P epsh (W₂ f)) := by
      rw [← k3, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have L2 : u₁ * D₂ (D₁ x) + D₁ x * D₂ u₁ = D₂ (toLocalizedCompletion P epsh (W₁ f)) := by
      rw [← k3', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have k1 := he₁ (W₂ f)
    have k1' := he₂ (W₁ f)
    have k2 : u₁ * D₁ u₂ = toLocalizedCompletion P epsh (cmp a₁₂) := by
      rw [he₁ (cmp s₂), hW₁ s₂ (hA₁ _ s₂.2)]
    have k2' : u₂ * D₂ u₁ = toLocalizedCompletion P epsh (cmp a₂₁) := by
      rw [he₂ (cmp s₁), hW₂ s₁ (hA₂ _ s₁.2)]
    rw [Derivation.commutator_apply]
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Derivation.commutator_apply, map_add,
      map_mul, map_sub, map_neg]
    linear_combination (u₁ ^ 2 * u₂) * L1 + (u₁ * u₂) * k1 - (u₁ * u₂ * D₂ x) * k2 - (u₁ * toLocalizedCompletion P epsh (cmp a₁₂)) * k3
      - (u₂ ^ 2 * u₁) * L2 - (u₁ * u₂) * k1' + (u₁ * u₂ * D₁ x) * k2' + (u₂ * toLocalizedCompletion P epsh (cmp a₂₁)) * k3'

end Lie

end Foliation.AllRanks.Local.Slicing
