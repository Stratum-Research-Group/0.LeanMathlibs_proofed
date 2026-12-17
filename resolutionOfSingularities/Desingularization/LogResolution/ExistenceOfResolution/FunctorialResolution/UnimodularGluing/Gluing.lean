import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Expansions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.LatticeCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Pieces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.RayFamilies
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.UnimodularCones
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Gluing
universe u

section

open Algebra

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.mem_span_iff_pairing_nonneg {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {R : Finset (ℕ → ℚ)}
    (hU : (B.cone s).IsUnimodularBasis R) (ρ : Fin R.card → (M →* Multiplicative ℕ))
    (hρ : ∀ i m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (ρ i) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i))
    (hint : ∀ u, ∃ a : Fin R.card → ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u = ∑ i, (a i : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i)
    {e : Fin R.card → GrothendieckGroup M} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e ρ) (u : M →* Multiplicative ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (e i) := by
  classical
  have hliF : LinearIndependent ℚ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R) := hU.2.2.1.comp _ R.equivFin.symm.injective
  obtain ⟨a, ha⟩ := hint u
  have hpe : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (e i) = a i := by
    intro i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_expansion hs (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R) ρ hρ ha, Finset.sum_eq_single i]
    · rw [hE.2 i i, if_pos rfl, mul_one]
    · intro j _ hji
      rw [hE.2 i j, if_neg (Ne.symm hji), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  constructor
  · rintro ⟨b, hb, hcb⟩ i
    rw [hpe]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.sum_finset_eq_sum_fin R, ha] at hcb
    have h1 := congrFun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.coeffs_eq_of_linearIndependent hliF (a := fun i => (a i : ℚ)) (b := fun i => b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i)) hcb) i
    have h2 : (0 : ℚ) ≤ a i := by
      rw [h1]
      exact hb _ (R.equivFin.symm i).2
    exact_mod_cast h2
  · intro h
    refine ⟨fun r => if hr : r ∈ R then (a (R.equivFin ⟨r, hr⟩) : ℚ) else 0, fun r hr => ?_, ?_⟩
    · simp only [dif_pos hr]
      have := h (R.equivFin ⟨r, hr⟩)
      rw [hpe] at this
      exact_mod_cast this
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.sum_finset_eq_sum_fin R, ha]
      apply Finset.sum_congr rfl
      intro i _
      simp only [dif_pos (R.equivFin.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.exists_unimodular_piece (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ}
    {F : Finset (Submonoid M) → Finset (ℕ → ℚ)} {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R) {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {l : ℕ → ℚ} (hl : l ∈ F s) :
    ∃ p : (Fin (Module.finrank ℤ (Additive (GrothendieckGroup M))) → GrothendieckGroup M) ×
        (Fin (Module.finrank ℤ (Additive (GrothendieckGroup M))) → (M →* Multiplicative ℕ)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2 ∧ ∀ u, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i)) := by
  classical
  have hU := ((hD s hs.1).2.2.2 l hl).1
  have hliF : LinearIndependent ℚ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily (R s l)) := hU.2.2.1.comp _ (R s l).equivFin.symm.injective
  have hmemR : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily (R s l) i ∈ (B.cone s).dualLattice ∩ (B.cone s).positiveOrthant :=
    fun i => hU.2.1 ((R s l).equivFin.symm i).2
  have hpt : ∀ i : Fin (R s l).card, ∃ w : M →* Multiplicative ℕ,
      ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily (R s l) i) :=
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_lattice_point_valuation hB hs.1 (hmemR i).1 (hmemR i).2
  choose ρ hρ using hpt
  have hint := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.integral_coordinates hB hs hU ρ hρ
  have hexp : ∀ u : M →* Multiplicative ℕ, ∃ a : Fin (R s l).card → ℤ,
      ∀ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g = ∑ j, a j * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) g :=
    fun u => by
      obtain ⟨a, ha⟩ := hint u
      exact ⟨a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_expansion hs _ ρ hρ ha⟩
  obtain ⟨e, hE, hrank⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.exists_unimodular_cone hM ρ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.independent_pairings hB.1 hs.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily (R s l)) hliF (fun i => (hmemR i).2.1) ρ hρ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.span_of_expansion hM ρ hexp)
  have hdom := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.mem_span_iff_pairing_nonneg hs hU ρ hρ hint hE
  rw [hrank]
  exact ⟨(e, ρ), hE, hdom⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.unimodular_gluing : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularMinimumProperty.{u} := by
  intro M _ B ψ hH
  obtain ⟨hM, hB, hProj, hψ⟩ := hH
  obtain ⟨F, R, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_isPiecewiseLinearData hψ
  obtain ⟨N₀, d, E, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.unimodular_gluing_of_pieces hB hProj hψ hD (n := Module.finrank ℤ (Additive (GrothendieckGroup M)))
    (fun s hs l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.exists_unimodular_piece hM hB hD hs hl)
  exact ⟨N₀, d, _, E, h⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Gluing
