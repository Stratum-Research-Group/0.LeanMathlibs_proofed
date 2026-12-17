import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Expansions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.LatticeCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.RayFamilies
universe u

section

open Algebra

variable {M : Type u} [CommMonoid M]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily (R : Finset (ℕ → ℚ)) : Fin R.card → ℕ → ℚ := fun i => ((R.equivFin.symm i : R) : ℕ → ℚ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_of_cast (w : M →* Multiplicative ℕ) (m : M) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing w (GrothendieckGroup.of m) : ℤ) : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.integral_coordinates {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {R : Finset (ℕ → ℚ)}
    (hU : (B.cone s).IsUnimodularBasis R) (ρ : Fin R.card → (M →* Multiplicative ℕ))
    (hρ : ∀ i m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (ρ i) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i)) (u : M →* Multiplicative ℕ) :
    ∃ a : Fin R.card → ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u = ∑ i, (a i : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i := by
  classical
  have hliF : LinearIndependent ℚ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R) := hU.2.2.1.comp _ R.equivFin.symm.injective
  have hmemR : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i ∈ (B.cone s).dualLattice ∩ (B.cone s).positiveOrthant := fun i => hU.2.1 (R.equivFin.symm i).2
  have hsuppR : ∀ i, ∀ j ∉ (B.cone s).support, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i j = 0 := fun i => (hmemR i).2.1
  obtain ⟨hx0, hxu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs u
  obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.exists_coeffs_of_support (B.cone s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R) hliF hsuppR hU.1 _ hx0
  set K : ℕ := ⌈∑ i, |a i|⌉₊ with hKdef
  have hK : ∀ i, 0 ≤ a i + K := by
    intro i
    have h1 : |a i| ≤ ∑ i, |a i| :=
      Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |a i| ≤ (K : ℚ) := Nat.le_ceil _
    have h3 := neg_abs_le (a i)
    linarith
  set y : ℕ → ℚ := ∑ i, (a i + K) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i with hydef
  have hyc : y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u + (K : ℚ) • ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i := by
    simp only [hydef, add_smul, Finset.sum_add_distrib, Finset.smul_sum]; rw [← ha]
  have hy : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (u * (∏ i, ρ i) ^ K) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) y := by
    intro m
    have e : ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i = ∑ i, (1 : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i := by simp
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat_prod, hyc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_smul, ← hxu m, e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum]
    simp only [one_mul]
    rw [Finset.sum_congr rfl (fun i _ => hρ i m)]
  have hy0 : ∀ j ∉ (B.cone s).support, y j = 0 := by
    intro j hj; simp [hydef, Finset.sum_apply, hsuppR _ j hj]
  have hyL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.mem_lattice_of_val_eq hB.1 hs.1 hy0 hy
  have hyS : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R := by
    refine ⟨fun r => if h : r ∈ R then a (R.equivFin ⟨r, h⟩) + K else 0, fun r hr => ?_, ?_⟩
    · simp only [dif_pos hr]; exact hK _
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.sum_finset_eq_sum_fin R, hydef]
      apply Finset.sum_congr rfl; intro i _
      simp only [dif_pos (R.equivFin.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily]
  obtain ⟨n, hn⟩ := hU.2.2.2 y hyL hyS
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.sum_finset_eq_sum_fin R] at hn
  have hn' : ∑ i, (a i + K) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i = ∑ i, (n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i) : ℚ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i := hn
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.coeffs_eq_of_linearIndependent hliF hn'
  refine ⟨fun i => (n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.rayFamily R i) : ℤ) - K, ?_⟩
  rw [ha]; apply Finset.sum_congr rfl; intro i _
  have := congrFun hc i
  congr 1; push_cast; linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_expansion {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {k : ℕ} (rr : Fin k → ℕ → ℚ)
    (ρ : Fin k → (M →* Multiplicative ℕ)) (hρ : ∀ i m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (ρ i) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (rr i))
    {u : M →* Multiplicative ℕ} {a : Fin k → ℤ} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u = ∑ i, (a i : ℚ) • rr i) (g : GrothendieckGroup M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g = ∑ i, a i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ i) g := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.hom_ext_of_additive (f₁ := fun g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u g) (f₂ := fun g => ∑ i, a i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ i) g)
  · intro g h; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul u g h
  · intro g h; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, mul_add, Finset.sum_add_distrib]
  · intro m
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m) = ∑ i, a i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ i) (GrothendieckGroup.of m)
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_of_cast, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs u).2 m, ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum]
    apply Finset.sum_congr rfl; intro i _; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_of_cast, hρ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.independent_pairings {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : s ∈ B.charts) {k : ℕ} (rr : Fin k → ℕ → ℚ)
    (hli : LinearIndependent ℚ rr) (hsupp : ∀ i, ∀ j ∉ (B.cone s).support, rr i j = 0) (ρ : Fin k → (M →* Multiplicative ℕ))
    (hρ : ∀ i m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (ρ i) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) (rr i)) (c : Fin k → ℤ)
    (hc : ∀ g, ∑ j, c j * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (ρ j) g = 0) : c = 0 := by
  have h0 : ∑ i, (c i : ℚ) • rr i = 0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_unique hB hs
    · intro j hj; simp [Finset.sum_apply, hsupp _ j hj]
    · intro j _; rfl
    · intro m
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum]
      have h1 := congrArg (fun z : ℤ => (z : ℚ)) (hc (GrothendieckGroup.of m))
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_of_cast] at h1
      rw [Finset.sum_congr rfl (fun i _ => by rw [← hρ i m])]
      rw [h1]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.coeffs_eq_of_linearIndependent hli (a := fun i => (c i : ℚ)) (b := fun _ => 0) (by rw [h0]; simp)
  funext i
  have := congrFun h2 i
  exact_mod_cast this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.RayFamilies
