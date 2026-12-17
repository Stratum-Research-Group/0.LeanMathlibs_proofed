import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.PartialDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.LinearTerms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.derivation_eq_zero_of_coordinates {n : ℕ} {S R : Type u} [CommRing S] [CommRing R] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ρ : S →+* R) (D : S → R)
    (hadd : ∀ x y, D (x + y) = D x + D y) (hmul : ∀ x y, D (x * y) = ρ x * D y + ρ y * D x)
    (ht : ∀ k, D (C.coord k) = 0) (s : S) : D s = 0 := by
  let : Module S R := Module.compHom R ρ
  let d : Derivation ℤ S R :=
    Derivation.mk' (AddMonoidHom.mk' D hadd).toIntLinearMap (fun a b => by
      change D (a * b) = ρ a * D b + ρ b * D a
      exact hmul a b)
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogJacobianDeterminant.derivation_eq_zero_of_coords C d ht
  exact congrArg (fun f : Derivation ℤ S R => f s) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.derivation_ext_of_coordinates {n : ℕ} {S R : Type u} [CommRing S] [CommRing R] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ρ : S →+* R) (D₁ D₂ : S → R)
    (hadd₁ : ∀ x y, D₁ (x + y) = D₁ x + D₁ y) (hmul₁ : ∀ x y, D₁ (x * y) = ρ x * D₁ y + ρ y * D₁ x)
    (hadd₂ : ∀ x y, D₂ (x + y) = D₂ x + D₂ y) (hmul₂ : ∀ x y, D₂ (x * y) = ρ x * D₂ y + ρ y * D₂ x)
    (ht : ∀ k, D₁ (C.coord k) = D₂ (C.coord k)) (s : S) : D₁ s = D₂ s := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.derivation_eq_zero_of_coordinates C ρ (fun x => D₁ x - D₂ x) (fun x y => by rw [hadd₁, hadd₂]; ring)
    (fun x y => by rw [hmul₁, hmul₂]; ring) (fun k => by rw [ht k, sub_self]) s
  exact sub_eq_zero.mp this

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_coordinate {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (k i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.coord k) i = if k = i then j (C.logCoordOrOne k) else 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [hJ.2 k]
  simp only [map_add, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  have h0 : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [if_neg h0, zero_add]
  by_cases hk : k = i
  · subst hk; simp
  · rw [if_neg hk, if_neg, mul_zero]
    intro h
    exact hk ((Finsupp.single_left_inj one_ne_zero).mp h.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_one {n : ℕ} {S : Type u} [CommRing S] (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J 1 i = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [map_one, MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_pow {n : ℕ} {S : Type u} [CommRing S] {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hc : ∀ s, MvPowerSeries.constantCoeff (J s) = j s) (x : S) (i : Fin n)
    (c : WittVector p O) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J x i = j x * c) (m : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (x ^ m) i = j (x ^ m) * ((m : WittVector p O) * c) := by
  induction m with
  | zero => rw [pow_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_one]; simp
  | succ m ih =>
    rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hc, ih, hx, map_mul, map_pow]
    push_cast; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_prod {n : ℕ} {S : Type u} [CommRing S] {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hc : ∀ s, MvPowerSeries.constantCoeff (J s) = j s) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → S) (c : ι → WittVector p O) (i : Fin n)
    (hf : ∀ m ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (f m) i = j (f m) * c m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (∏ m ∈ s, f m) i = j (∏ m ∈ s, f m) * ∑ m ∈ s, c m := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_one]; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hc, ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)),
      hf a (Finset.mem_insert_self a s), Finset.sum_insert ha, map_mul]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_monomial {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (a : Fin n → ℕ)
    (ha : ∀ m, m ∉ C.xs → a m = 0)
    (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (∏ m, C.coord m ^ a m) i = j (∏ m, C.coord m ^ a m) * (a i : WittVector p O) := by
  classical
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_prod hJ.1 Finset.univ (fun m => C.coord m ^ a m)
    (fun m => (a m : WittVector p O) * if m = i then 1 else 0) i]
  · congr 1
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, mul_zero]) (by simp)]
    simp
  · intro m _
    by_cases hm : m ∈ C.xs
    · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_pow hJ.1
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_coordinate hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hm]
      by_cases hmi : m = i
      · rw [if_pos hmi, if_pos hmi, mul_one]
      · rw [if_neg hmi, if_neg hmi, mul_zero]
    · rw [ha m hm, pow_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_one, map_one, Nat.cast_zero, zero_mul, mul_zero]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_globalIdeal_comap_comp {Y : Scheme.{u}} {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T)
    (c : Spec (CommRingCat.of R) ⟶ Y) (I : Y.IdealSheafData) :
    ∃ J : Ideal R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap c) = (J : Set R) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap (Spec.map (CommRingCat.ofHom φ) ≫ c)) = ((J.map φ : Ideal T) : Set T) := by
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (I.comap c)
  refine ⟨J, ?_, ?_⟩
  · rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]
  · rw [Scheme.IdealSheafData.comap_comp, hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.LinearTerms
