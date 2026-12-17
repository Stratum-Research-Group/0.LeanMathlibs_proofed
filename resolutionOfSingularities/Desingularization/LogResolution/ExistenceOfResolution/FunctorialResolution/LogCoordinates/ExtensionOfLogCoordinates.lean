import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.CompletedJacobian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.DualDerivations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ReductionAtCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.UnitFactors
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ExtensionOfLogCoordinates
open KaehlerDifferential MvPolynomial

universe u

section

variable {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_log_coordinates_extension (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (hφb : φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ) (hsm : φb.FormallySmooth)
    {K : Type u} [Field K] (r : S' →+* K) (hr : r (p : S') = 0)
    {T : Type u} [CommRing T] (j' : S' →+* T) (hunit : ∀ s, r s ≠ 0 → IsUnit (j' s)) :
    ∃ (S'' : CommRingCat.{u}) (m : ℕ) (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart m S'') (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C'') (e : Fin n → Fin m),
      Function.Injective e ∧ (∀ i, C''.coord (e i) = Ψ.Φ (Φ.Φ (C.coord i))) ∧ (∀ i, e i ∈ C''.xs ↔ i ∈ C.xs) ∧
      (∀ k ∈ C''.xs, ∃ i, e i = k) ∧ (∀ i, C''.α (e i) = C.α i) ∧ C''.g = Ψ.Φ (Φ.Φ C.g) ∧
      ∃ je : S'' →+* T, je.comp Ψ.Φ = j' := by
  classical
  obtain ⟨e, he, hdet⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_embedding_det_ne_zero C C' Φ.Φ r hr φb hφb hsm
  obtain ⟨s0, hs0⟩ : ∃ s0 : S', s0 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ.Φ e).det * ∏ l, (if r (C'.coord l) = 0 then 1 else C'.coord l) :=
    ⟨_, rfl⟩
  have hrs0 : r s0 ≠ 0 := by
    rw [hs0, map_mul, map_prod]
    refine mul_ne_zero hdet (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
    split_ifs with h <;> simp [h]
  let L' := Localization.Away s0
  have hs0u : IsUnit (algebraMap S' L' s0) := IsLocalization.Away.algebraMap_isUnit s0
  have hdu : IsUnit (algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ.Φ e).det) := by
    have h2 : algebraMap S' L' s0 = algebraMap S' L' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedJacobian C C' Φ.Φ e).det *
        algebraMap S' L' (∏ l, (if r (C'.coord l) = 0 then 1 else C'.coord l)) := by rw [← map_mul, ← hs0]
    rw [h2] at hs0u; exact isUnit_of_mul_isUnit_left hs0u
  have htu : ∀ k, r (C'.coord k) ≠ 0 → IsUnit (algebraMap S' L' (C'.coord k)) := by
    intro k hk
    refine isUnit_of_dvd_unit (map_dvd _ ?_) hs0u
    rw [hs0]
    refine dvd_mul_of_dvd_right ?_ _
    have := Finset.dvd_prod_of_mem (fun l => if r (C'.coord l) = 0 then (1 : S') else C'.coord l) (Finset.mem_univ k)
    simpa [hk] using this
  have hfe := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.formallyEtale_completedCoordinates C C' Φ.Φ e L' hdu
  set C'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart C C' Φ.Φ he L' hfe with hC''
  have hq : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
  have hA : ∀ l, l ∈ C'.xs → r (C'.coord l) = 0 → ∃ i ∈ C.xs, Φ.a i l ≠ 0 := fun l hl hlr =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_exponent_ne_zero_of_mem_prime p C C' Φ (RingHom.ker r) (by rw [RingHom.mem_ker]; exact hr) l hl (by rwa [RingHom.mem_ker])
  choose il hilx hila using hA
  have hB : ∀ l (h1 : l ∈ C'.xs) (h2 : r (C'.coord l) = 0), Φ.a (il l h1 h2) l = 1 ∧
      ∀ l', l' ≠ l → r (C'.coord l') = 0 → Φ.a (il l h1 h2) l' = 0 := by
    intro l h1 h2
    obtain ⟨E, -, hmul, hval⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_dual_derivation (p := p) C Φ.Φ r hr φb hφb hsm (il l h1 h2)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exponent_eq_one_of_derivation p C C' Φ r E hmul _ (hilx l h1 h2) (by rw [hval]; simp) l h2 (hila l h1 h2)
  have hF : ∀ l (h1 : l ∈ C'.xs) (h2 : r (C'.coord l) = 0),
      Φ.Φ (C.coord (il l h1 h2)) = C'.coord l * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.unitFactor Φ r (il l h1 h2) * Φ.u (il l h1 h2)) := fun l h1 h2 =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.coordinate_image_eq_mul_unit Φ r _ (hilx l h1 h2) l h2 (hB l h1 h2).1 (hB l h1 h2).2
  have hNu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.isUnit_unitFactor_mul Φ r htu
  have hvu : IsUnit (algebraMap S' L' Φ.v) := Φ.v_unit.map _
  have hwu : IsUnit (algebraMap S' L' Φ.wπ) := Φ.wπ_unit.map _
  let Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C'' :=
    { Φ := algebraMap S' L'
      a := fun l k => if h : l ∈ C'.xs ∧ r (C'.coord l) = 0 then (if k = e (il l h.1 h.2) then 1 else 0) else 0
      a_zero := by
        intro l k hk
        split_ifs with h h'
        · rw [h'] at hk
          exact absurd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_mem_logCoordinates_iff C C' Φ.Φ he L' hfe _).2 (hilx l h.1 h.2)) hk
        · rfl
        · rfl
      u := fun l => if h : l ∈ C'.xs ∧ r (C'.coord l) = 0 then ↑(hNu (il l h.1 h.2)).unit⁻¹
        else if r (C'.coord l) = 0 then 1 else algebraMap S' L' (C'.coord l)
      u_unit := by
        intro l
        split_ifs with h h'
        · exact Units.isUnit _
        · exact isUnit_one
        · exact htu l h'
      hx := by
        intro l hl
        by_cases h : l ∈ C'.xs ∧ r (C'.coord l) = 0
        · simp only [dif_pos h]
          rw [Finset.prod_congr rfl fun k _ => show C''.coord k ^ (if k = e (il l h.1 h.2) then 1 else 0) =
            (if k = e (il l h.1 h.2) then C''.coord k else 1) by split_ifs <;> simp, Finset.prod_ite_eq']
          simp only [Finset.mem_univ, if_true]
          rw [hC'', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_coordinate_embedding, hF l h.1 h.2, map_mul, mul_assoc, IsUnit.mul_val_inv, mul_one]
        · simp only [dif_neg h, pow_zero, Finset.prod_const_one, one_mul]
          have : r (C'.coord l) ≠ 0 := fun h' => h ⟨hl, h'⟩
          rw [if_neg this]
      v := ↑hvu.unit⁻¹
      v_unit := Units.isUnit _
      map_relation := by
        rw [hC'', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_specialFiberEquation, Φ.map_relation, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      wπ := ↑hwu.unit⁻¹
      wπ_unit := Units.isUnit _
      hπ := by
        rw [hC'', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_monomial, Φ.hπ, map_mul, mul_assoc, IsUnit.mul_val_inv, mul_one] }
  exact ⟨CommRingCat.of L', n', C'', Ψ, e, he, fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_coordinate_embedding C C' Φ.Φ he L' hfe i,
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_mem_logCoordinates_iff C C' Φ.Φ he L' hfe i, fun k hk => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_mem_logCoordinates_range C C' Φ.Φ he L' hfe k hk,
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_exponent C C' Φ.Φ he L' hfe i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.completedChart_unit C C' Φ.Φ he L' hfe,
    IsLocalization.Away.lift s0 (hunit s0 hrs0), IsLocalization.Away.lift_comp _ _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.ExtensionOfLogCoordinates
