import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAttained
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}

lemma coeff_mul_mem_and_le_gaussNorm_mul {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) (d : σ →₀ ℕ) :
    coeff d (F * G) ∈ R ∧ ν (coeff d (F * G)) ≤ gaussNorm ν F * gaussNorm ν G := by
  classical
  rw [coeff_mul]
  have hF' := coeff_le_gaussNorm_and_le_one h hF
  have hG' := coeff_le_gaussNorm_and_le_one h hG
  refine sum_mem_and_apply_sum_le h _ _ (mul_nonneg hF'.2.2 hG'.2.2) (fun p _ => R.mul_mem (hF p.1) (hG p.2)) ?_
  intro p _
  rw [h.mul _ (hF p.1) _ (hG p.2)]
  exact mul_le_mul (hF'.1 _) (hG'.1 _) (h.nonneg _) hF'.2.2

lemma hasCoeffsIn_mul {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    HasCoeffsIn R (F * G) := fun d => (coeff_mul_mem_and_le_gaussNorm_mul h hF hG d).1

lemma gaussNorm_mul (m : MonomialOrder σ) {F G : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) : gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G := by
  classical
  have hF' := coeff_le_gaussNorm_and_le_one h hF
  have hG' := coeff_le_gaussNorm_and_le_one h hG
  have hup := coeff_mul_mem_and_le_gaussNorm_mul h hF hG
  apply le_antisymm (gaussNorm_le_of_forall_coeff_le fun d => (hup d).2)
  rcases hF'.2.2.eq_or_lt with h0 | hFpos
  · rw [← h0, zero_mul]
    exact (coeff_le_gaussNorm_and_le_one h (hasCoeffsIn_mul h hF hG)).2.2
  rcases hG'.2.2.eq_or_lt with h0 | hGpos
  · rw [← h0, mul_zero]
    exact (coeff_le_gaussNorm_and_le_one h (hasCoeffsIn_mul h hF hG)).2.2
  obtain ⟨d₀, hd₀, hd₀min⟩ := exists_minimal_coeff_eq_gaussNorm m hN h hF
  obtain ⟨e₀, he₀, he₀min⟩ := exists_minimal_coeff_eq_gaussNorm m hN h hG
  have hpos : 0 < gaussNorm ν F * gaussNorm ν G := mul_pos hFpos hGpos
  let f : (σ →₀ ℕ) × (σ →₀ ℕ) → K := fun p => coeff p.1 F * coeff p.2 G
  have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hrest : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀),
      f p ∈ R ∧ ν (f p) < gaussNorm ν F * gaussNorm ν G := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine ⟨R.mul_mem (hF p.1) (hG p.2), ?_⟩
    simp only [f]
    rw [h.mul _ (hF p.1) _ (hG p.2)]
    have hsyn : m.toSyn p.1 + m.toSyn p.2 = m.toSyn d₀ + m.toSyn e₀ := by
      rw [← map_add, ← map_add, hsum]
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn d₀) with hlt | heq | hgt
    · have h1 := hd₀min _ hlt
      calc ν (coeff p.1 F) * ν (coeff p.2 G) ≤ ν (coeff p.1 F) * gaussNorm ν G :=
            mul_le_mul_of_nonneg_left (hG'.1 _) (h.nonneg _)
        _ < gaussNorm ν F * gaussNorm ν G := mul_lt_mul_of_pos_right h1 hGpos
    · exfalso
      have h1 : p.1 = d₀ := m.toSyn.injective heq
      have h2 : m.toSyn p.2 = m.toSyn e₀ := by
        rw [heq] at hsyn
        exact add_left_cancel hsyn
      exact hne (Prod.ext h1 (m.toSyn.injective h2))
    · have hlt2 : m.toSyn p.2 < m.toSyn e₀ := by
        by_contra hc
        rw [not_lt] at hc
        have := add_lt_add_of_lt_of_le hgt hc
        rw [hsyn] at this
        exact lt_irrefl _ this
      have h1 := he₀min _ hlt2
      calc ν (coeff p.1 F) * ν (coeff p.2 G) ≤ gaussNorm ν F * ν (coeff p.2 G) :=
            mul_le_mul_of_nonneg_right (hF'.1 _) (h.nonneg _)
        _ < gaussNorm ν F * gaussNorm ν G := mul_lt_mul_of_pos_left h1 hFpos
  have hCoeffNormEqProd : ν (f (d₀, e₀)) = gaussNorm ν F * gaussNorm ν G := by
    simp only [f]
    rw [h.mul _ (hF d₀) _ (hG e₀), hd₀, he₀]
  have hsR := (sum_mem_and_apply_sum_le h _ f hpos.le (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2.le)).1
  have hslt := apply_sum_lt h _ f hpos (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2)
  have hc : coeff (d₀ + e₀) (F * G) = f (d₀, e₀) +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), f p := by
    rw [coeff_mul, Finset.add_sum_erase _ _ hmem]
  have := coeff_le_gaussNorm_of_forall_coeff_le (fun d => (hup d).2) (d₀ + e₀)
  rw [hc, apply_add_eq_of_lt h (R.mul_mem (hF d₀) (hG e₀)) hsR (hCoeffNormEqProd ▸ hslt), hCoeffNormEqProd] at this
  exact this

theorem gaussNorm_mul_and_gaussNorm_add_le [Finite σ] {F G : MvPowerSeries σ K} (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) :
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G) := by
  refine ⟨?_, ?_⟩
  · let _ : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
    have : WellFoundedGT σ := Finite.to_wellFoundedGT
    exact gaussNorm_mul MonomialOrder.lex hN h hF hG
  · apply gaussNorm_le_of_forall_coeff_le
    intro d
    rw [map_add]
    exact (h.add _ (hF d) _ (hG d)).trans (max_le_max ((coeff_le_gaussNorm_and_le_one h hF).1 d) ((coeff_le_gaussNorm_and_le_one h hG).1 d))

theorem isNonarchimedeanMulSeminorm_gaussNorm_comp_of_preserves [Finite σ] (τ : PowerSeriesHom k K σ) (hN : IsNoetherianRing R) (h : IsNonarchimedeanMulSeminorm R ν) (hk : Preserves τ R) :
    IsNonarchimedeanMulSeminorm R fun f => gaussNorm ν (τ f) where
  nonneg := fun x => Real.iSup_nonneg fun d => h.nonneg _
  zero := by
    simp only [map_zero]
    exact le_antisymm (gaussNorm_le_of_forall_coeff_le fun d => by simp [h.zero]) (by
      have := coeff_le_gaussNorm_of_forall_coeff_le (ν := ν) (F := (0 : MvPowerSeries σ K)) (t := 0) (fun d => by simp [h.zero]) 0
      simpa [h.zero] using this)
  one := by
    classical
    simp only [map_one]
    have hb : ∀ d, ν (coeff d (1 : MvPowerSeries σ K)) ≤ 1 := by
      intro d
      rw [coeff_one]
      split_ifs <;> simp [h.one, h.zero]
    refine le_antisymm (gaussNorm_le_of_forall_coeff_le hb) ?_
    have := coeff_le_gaussNorm_of_forall_coeff_le hb 0
    rwa [coeff_one, if_pos rfl, h.one] at this
  mul := fun x hx y hy => by
    simp only [map_mul]
    exact (gaussNorm_mul_and_gaussNorm_add_le hN h (hk x hx) (hk y hy)).1
  add := fun x hx y hy => by
    simp only [map_add]
    exact (gaussNorm_mul_and_gaussNorm_add_le hN h (hk x hx) (hk y hy)).2
  le_one := fun x hx => (coeff_le_gaussNorm_and_le_one h (hk x hx)).2.1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
