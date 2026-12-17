import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.AlgebraParametrization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.DivisibilityOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PointIdealPrimality

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S →+* WittVector p O) : Ideal S where
  carrier := {s | Vp.v (WittVector.constantCoeff (j s)) < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    calc Vp.v (WittVector.constantCoeff (j c)) * Vp.v (WittVector.constantCoeff (j a))
        ≤ 1 * Vp.v (WittVector.constantCoeff (j a)) := mul_le_mul_left (Vp.le_one _) _
      _ < 1 := by simpa using ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.mem_pointIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S →+* WittVector p O) (s : S) :
    s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal Vp j ↔ Vp.v ((j s).coeff 0) < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.not_mem_pointIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S →+* WittVector p O) (s : S) :
    s ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal Vp j ↔ Vp.v ((j s).coeff 0) = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.mem_pointIdeal]
  constructor
  · intro h; exact le_antisymm (Vp.le_one _) (not_lt.1 h)
  · intro h; rw [h]; exact lt_irrefl _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal_isPrime (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S →+* WittVector p O) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal Vp j).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : S) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal Vp j := h ▸ Submodule.mem_top
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.mem_pointIdeal] at h1
    simp at h1
  mem_or_mem' := by
    intro a b hab
    by_contra hc
    push Not at hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.not_mem_pointIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.not_mem_pointIdeal] at hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.mem_pointIdeal, map_mul, WittVector.mul_coeff_zero, map_mul, hc.1, hc.2] at hab
    simp at hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.specialFiberEquation_mem_pointIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S →+* WittVector p O) (x : S) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j x)) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.pointIdeal Vp j := by
  obtain ⟨a, w, ha, -, he⟩ := hx
  show Vp.v (WittVector.constantCoeff (j x)) < 1
  rw [he, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
  simpa using ha

end

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.localizationSubalgebra (I : Ideal S) (K : Type u) [Field K] [Algebra (S ⧸ I) K] (Q : Ideal S) [Q.IsPrime] (hIQ : I ≤ Q)
    (hinj : Function.Injective (algebraMap (S ⧸ I) K)) : Subalgebra (S ⧸ I) K where
  carrier := {r | ∃ s μ, μ ∉ Q ∧ r * algebraMap (S ⧸ I) K (Ideal.Quotient.mk I μ) =
    algebraMap (S ⧸ I) K (Ideal.Quotient.mk I s)}
  mul_mem' := by
    rintro a b ⟨s₁, μ₁, h₁, e₁⟩ ⟨s₂, μ₂, h₂, e₂⟩
    refine ⟨s₁ * s₂, μ₁ * μ₂, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim h₁ h₂, ?_⟩
    simp only [map_mul]
    rw [← e₁, ← e₂]; ring
  add_mem' := by
    rintro a b ⟨s₁, μ₁, h₁, e₁⟩ ⟨s₂, μ₂, h₂, e₂⟩
    refine ⟨s₁ * μ₂ + s₂ * μ₁, μ₁ * μ₂, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim h₁ h₂, ?_⟩
    simp only [map_mul, map_add]
    rw [← e₁, ← e₂]; ring
  algebraMap_mem' := by
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨s, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_monomial_of_mem_prime (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) [IsDomain (S ⧸ Ideal.span {C.equation p})] (Q : Ideal S) [Q.IsPrime] (hFQ : C.equation p ∈ Q)
    (c d' y : S) (k : ℕ) (hd' : d' ∉ Q)
    (h : d' * (∏ i, C.coord i ^ C.α i) ^ k - c * y ∈ Ideal.span {C.equation p}) :
    ∃ (β : Fin n → ℕ) (w d : S), w ∉ Q ∧ d ∉ Q ∧ (∀ l ∉ C.xs, β l = 0) ∧
      d * c - (∏ l, C.coord l ^ β l) * w ∈ Ideal.span {C.equation p} := by
  classical
  set I := Ideal.span {C.equation p} with hI
  set K := FractionRing (S ⧸ I)
  have hinj : Function.Injective (algebraMap (S ⧸ I) K) := IsFractionRing.injective _ _
  have hIQ : I ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hFQ
  set g : S →+* K := (algebraMap (S ⧸ I) K).comp (Ideal.Quotient.mk I) with hg
  have hg0 : ∀ s, g s = 0 ↔ s ∈ I := by
    intro s
    rw [hg, RingHom.comp_apply, ← map_zero (algebraMap (S ⧸ I) K), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hne : ∀ μ, μ ∉ Q → g μ ≠ 0 := fun μ hμ h0 => hμ (hIQ ((hg0 μ).1 h0))
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.localizationSubalgebra I K Q hIQ hinj
  have hR1 : ∀ s, g s ∈ R := fun s => ⟨s, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h),
    by simp [hg]⟩
  have hR2 : ∀ μ, μ ∉ Q → (g μ)⁻¹ ∈ R := fun μ hμ => ⟨1, μ, hμ, by
    show (g μ)⁻¹ * g μ = g 1
    rw [inv_mul_cancel₀ (hne μ hμ), map_one]⟩
  have hR3 : ∀ r ∈ R, ∃ s μ, μ ∉ Q ∧ r * g μ = g s := fun r hr => hr
  have hker : ∀ s, g s = 0 → s ∈ Ideal.span {C.equation p} := fun s h => (hg0 s).1 h
  have hF0 : g (C.equation p) = 0 := (hg0 _).2 (Ideal.subset_span rfl)
  have hx : ∀ l, k * C.α l ≠ 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (g (C.coord l)) ∨ Prime (⟨g (C.coord l), hR1 (C.coord l)⟩ : R) := by
    intro l hl
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartParametrization.chart_parametrizes_algebra p C g hker hF0 Q hFQ R hR1 hR2 hR3 l (by
      intro h0; exact hl (by rw [h0, mul_zero]))
  have hgh : g d' * (∏ i, g (C.coord i) ^ C.α i) ^ k = g c * g y := by
    have := (hg0 _).2 h
    simp only [map_sub, map_mul, map_pow, map_prod, sub_eq_zero] at this
    exact this
  have hprod : ∏ l, g (C.coord l) ^ (k * C.α l) = (g y * (g d')⁻¹) * g c := by
    have e1 : ∏ l, g (C.coord l) ^ (k * C.α l) = (∏ i, g (C.coord i) ^ C.α i) ^ k := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ => by rw [← pow_mul, mul_comm]
    have hd0 := hne d' hd'
    rw [e1, show g y * (g d')⁻¹ * g c = (g c * g y) * (g d')⁻¹ by ring, ← hgh, mul_comm (g d'), mul_assoc,
      mul_inv_cancel₀ hd0, mul_one]
  obtain ⟨w0, a, hw0, ha, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialFactorization.exists_monomial_of_mul_eq_monomial R (fun l => g (C.coord l)) (fun l => hR1 (C.coord l))
    (fun l => k * C.α l) hx (g c) (g y * (g d')⁻¹) (hR1 c) (R.mul_mem (hR1 y) (hR2 d' hd')) hprod
  obtain ⟨⟨s, μ, hμ, hs⟩, hw00, ⟨s', μ', hμ', hs'⟩⟩ := hw0
  replace hs : w0 * g μ = g s := hs
  replace hs' : w0⁻¹ * g μ' = g s' := hs'
  have hsQ : s ∉ Q := by
    intro hsQ
    have e2 : g (s * s' - μ * μ') = 0 := by
      rw [map_sub, map_mul, map_mul, ← hs, ← hs']
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hw00, one_mul, sub_self]
    have h3 : s * s' - μ * μ' ∈ Q := hIQ ((hg0 _).1 e2)
    have h4 : μ * μ' ∈ Q := by
      have := Q.sub_mem (Q.mul_mem_right s' hsQ) h3
      simpa using this
    exact (Ideal.IsPrime.mem_or_mem ‹_› h4).elim hμ hμ'
  refine ⟨a, s, μ, hsQ, hμ, fun l hl => ?_, ?_⟩
  · have := ha l
    rw [C.α_zero l hl, mul_zero] at this
    omega
  · apply (hg0 _).1
    simp only [map_sub, map_mul, map_prod, map_pow]
    rw [hc, ← hs]
    ring

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PointIdealPrimality
