import LargeCharacteristic.Invariant.Attainment
import LargeCharacteristic.Invariant.Scaling
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {p : ℕ}

theorem genericity_ne_zero_of_isPIndependent [Fact p.Prime] {K ι : Type*} [CommRing K]
    [Nontrivial K] {b : ι → K} (hb : IsPIndependent p b) (i : ι) : b i ≠ 0 := by
  classical
  intro h0
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have ha := hb (Finsupp.single (Finsupp.single i 1) 1) (fun μ hμ j => by
      have hμ' := Finset.mem_singleton.mp (Finsupp.support_single_subset hμ)
      subst hμ'
      rw [Finsupp.single_apply]
      split_ifs <;> omega) (by
      rw [PBasis.combination_single hp.ne_zero, PBasis.monomial, Finsupp.prod_single_index (by simp),
        pow_one, h0, mul_zero])
  exact one_ne_zero (Finsupp.single_eq_zero.mp ha)

theorem genericity_eventually_eq_of_finite {I α : Type*} (U : Ultrafilter I) {f : I → α} {S : Set α}
    (hS : S.Finite) (hf : ∀ᶠ x in (U : Filter I), f x ∈ S) :
    ∃ a ∈ S, ∀ᶠ x in (U : Filter I), f x = a := by
  by_contra hcon
  have h1 : ∀ a ∈ S, ∀ᶠ x in (U : Filter I), f x ≠ a := fun a ha =>
    Ultrafilter.eventually_not.mpr fun h' => hcon ⟨a, ha, h'⟩
  have h2 : ∀ᶠ x in (U : Filter I), ∀ a ∈ S, f x ≠ a := (Filter.eventually_all_finite hS).mpr h1
  obtain ⟨x, hx1, hx2⟩ := (hf.and h2).exists
  exact hx2 _ hx1 rfl

namespace MonicSystem

variable {N : ℕ} {σ k ι : Type*} [Fintype σ] [Field k]

theorem genericity_psi_mem_costSet (F : MonicSystem (MvPowerSeries σ k) ι) (g : Gauge N)
    (hσ : Fintype.card σ ≤ N) {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.IsOptimal g c v) : g.psi v.w ∈ g.costSet F.deg := by
  classical
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters v.isParameters
  let EE : Set ((σ →₀ ℕ) × ℕ) := {x | 1 ≤ x.2 ∧ x.2 ≤ F.deg ∧ ∃ i,
    MvPowerSeries.coeff x.1 (φ ((Polynomial.taylor (c i) (F.f i)).coeff (F.deg - x.2))) ≠ 0}
  have hw : v.w ∈ gaugePolytope EE := by
    refine ⟨fun s => ⟨v.nonneg s, h.1.1 s⟩, ?_⟩
    rintro ⟨b, l⟩ ⟨hl, hlμ, i, hb⟩
    exact (v.mem_ideal_iff hφ l _).1 (h.1.2 i l hl hlμ) b hb
  have hmin : ∀ w' ∈ gaugePolytope EE, g.psi v.w ≤ g.psi w' := by
    intro w' hw'
    let C' : Centre σ k := ⟨v.Y, w', v.isParameters, fun s => (hw'.1 s).1⟩
    have hC' : F.Admissible c C' := by
      refine ⟨fun s => (hw'.1 s).2, fun i l hl hlμ => ?_⟩
      exact (C'.mem_ideal_iff hφ l _).2 fun b hb => hw'.2 (b, l) ⟨hl, hlμ, i, hb⟩
    have h1 := F.inv_le g hC'
    rw [← h.2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg fun s => (hw'.1 s).1)).1 h1
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let EE' : Set ((Fin (Fintype.card σ) →₀ ℕ) × ℕ) :=
    (fun x => (Finsupp.equivMapDomain e x.1, x.2)) '' EE
  have hback : ∀ b : σ →₀ ℕ, Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e b) = b := by
    intro b
    ext s
    simp
  have hmem : ∀ w : σ → ℝ, w ∈ gaugePolytope EE ↔ w ∘ e.symm ∈ gaugePolytope EE' := by
    intro w
    constructor
    · rintro ⟨h01, hEE⟩
      refine ⟨fun s => h01 _, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have := hEE x hx
      simp only
      rw [← scaling_exponentWeight_equivMapDomain e w, hback]
      exact this
    · rintro ⟨h01, hEE⟩
      refine ⟨fun s => by simpa using h01 (e s), fun x hx => ?_⟩
      have := hEE _ ⟨x, hx, rfl⟩
      simp only at this
      rw [← scaling_exponentWeight_equivMapDomain e w, hback] at this
      exact this
  refine ⟨Fintype.card σ, hσ, EE', ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2.1⟩
  · exact ⟨v.w ∘ e.symm, (hmem v.w).1 hw, g.psi_comp_equiv e.symm v.w⟩
  · rintro _ ⟨w', hw', rfl⟩
    have h2 : w' ∘ e ∘ e.symm = w' := by
      funext t
      simp
    have h3 : w' ∘ e ∈ gaugePolytope EE := (hmem (w' ∘ e)).2 (by
      rw [Function.comp_assoc, show e ∘ e.symm = id from funext e.apply_symm_apply,
        Function.comp_id]
      exact hw')
    calc g.psi v.w ≤ g.psi (w' ∘ e) := hmin _ h3
      _ = g.psi w' := g.psi_comp_equiv e w'

end MonicSystem

end LargeCharacteristic

end
