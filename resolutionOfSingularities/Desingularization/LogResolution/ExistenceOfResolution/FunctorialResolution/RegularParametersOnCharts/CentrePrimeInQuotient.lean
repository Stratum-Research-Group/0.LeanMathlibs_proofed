import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.DistinguishedPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CentrePrimeInQuotient
open AlgebraicGeometry IsLocalRing

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.equation_mem_centrePrime {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) :
    χ.C.equation p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j :=
  Ideal.mem_comap.mpr (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrime_isPrime (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j).IsPrime := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.span_isPrime_of_distinguished Vp hd
  exact Ideal.comap_isPrime j _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ker_le_centrePrime {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) :
    RingHom.ker (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j := by
  rw [Ideal.mk_ker]
  exact (Ideal.span_singleton_le_iff_mem _).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.equation_mem_centrePrime χ j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.comap_centrePrimeInQuotient {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).comap (Ideal.Quotient.mk _) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
  exact sup_eq_left.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ker_le_centrePrime χ j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient_isPrime (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).IsPrime := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrime_isPrime Vp χ j hd
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ker_le_centrePrime χ j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.lift_not_mem_centrePrime (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hCh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (Tl : χ.S) (hTa : ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v) :
    Tl ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j := by
  obtain ⟨k, hk, r, v, hv, rfl⟩ := hTa
  obtain ⟨⟨τ₀, hL1, hL2, -⟩, hd⟩ := hCh
  obtain ⟨hT, hmul, -, -, hzero, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  intro hmem
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (χ.C.coord k ^ r * v)) = 0 := (hzero _).mpr (Ideal.mem_comap.mp hmem)
  have hpow : ∀ (x : WittVector p O) (n : ℕ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (x ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x ^ n := by
    intro x n
    induction n with
    | zero => simp only [pow_zero]; exact hunit 1 isUnit_one
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  obtain ⟨w, hw, hjt⟩ := hL1 k hk
  rw [map_mul, map_pow, hjt, hmul, hunit _ (hv.map j), mul_one, hpow, hmul, hT, hunit w hw, mul_one] at h0
  have hτ : τ₀ k = 0 := Vp.eq_zero _ (pow_eq_zero_iff'.mp h0).1
  exact hL2 (Finset.prod_eq_zero (Finset.mem_univ k) (by
    rw [hτ]; exact zero_pow (by have := χ.C.α_pos k hk; omega)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.mem_globalSectionsIdeal_of_mem_span {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) {x : R}
    (hx : x ∈ Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I)) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I := by
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.surjective
  change x ∈ Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)) at hx
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hx
  exact ⟨y, hy, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal_le_centrePrimeInQuotient (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (I : V.IdealSheafData) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j := by
  obtain ⟨-, -, -, -, hzero, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal
  rw [Ideal.span_le]
  intro x hx
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have key : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : NNReal) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
    refine le_csSup ⟨1, ?_⟩ ⟨s, hx, rfl⟩
    rintro _ ⟨s', -, rfl⟩
    exact_mod_cast hle1 _
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I = 0 := hFF
  rw [h0] at key
  have h3 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : NNReal) : ℝ) = 0 := le_antisymm key (NNReal.coe_nonneg _)
  have hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j := Ideal.mem_comap.mpr ((hzero _).mp (by exact_mod_cast h3))
  exact Ideal.mem_map_of_mem _ hs

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters_of_localRegularity {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalRegularity.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.ExistsIndependentGenerators.{u} p := by
  intro E O _ _ _ Vp _ _ χ j hCh hTA hFF
  have hd := hCh.2
  have hPb : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient_isPrime Vp χ j hd
  obtain ⟨Tl, hTl, hTa⟩ := hTA
  obtain ⟨hR, hQ, hc⟩ :=
    h E O Vp χ j hCh ⟨Tl, hTl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.lift_not_mem_centrePrime Vp χ j hCh Tl hTa⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal_le_centrePrimeInQuotient Vp χ j E.I hd hFF) hPb
  set R := Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j)
  obtain ⟨g, hm, hgJ, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.exists_linearIndependent_cotangent_of_regular_quotient (R := R) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I).map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) R)) E.c hc
  choose xs hxs using fun a => (IsLocalization.mem_map_algebraMap_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).primeCompl R).mp (hgJ a)
  choose G hG using fun a => Ideal.Quotient.mk_surjective ((xs a).1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)
  refine ⟨G, fun a => by rw [hG a]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.mem_globalSectionsIdeal_of_mem_span _ (xs a).1.2, ?_⟩
  intro lam t ht hmem a
  set φ : χ.S →+* R := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) R).comp (Ideal.Quotient.mk _) with hφ
  have hφP : ∀ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j, φ y ∈ maximalIdeal R := fun y hy =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j) _).mpr (Ideal.mem_map_of_mem _ hy)
  have hφcomap : ∀ y, φ y ∈ maximalIdeal R → y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j := by
    intro y hy
    have h' := (IsLocalization.AtPrime.to_map_mem_maximal_iff R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j) _).mp hy
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.comap_centrePrimeInQuotient χ j]
    exact h'
  have hφt : IsUnit (φ t) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j) _).mpr
    intro h'
    exact ht (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.comap_centrePrimeInQuotient χ j]; exact h')
  have hφEq : φ (χ.C.equation p) = 0 := by
    rw [hφ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero]
  have hsq : φ (t * ∑ a, lam a * G a) ∈ maximalIdeal R ^ 2 := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    rw [← hyz, map_add]
    refine Ideal.add_mem _ ?_ ?_
    · have h1 : φ y ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j).map φ ^ 2 := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hy
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφP) 2 h1
    · obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [map_mul, hφEq, mul_zero]
      exact zero_mem _
  have hsq' : ∑ a, φ (lam a) * φ (G a) ∈ maximalIdeal R ^ 2 := by
    obtain ⟨u, hu⟩ := hφt
    have h2 := Ideal.mul_mem_left _ (↑u⁻¹ : R) hsq
    rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul, map_sum] at h2
    simpa only [map_mul] using h2
  set us : Fin E.c → R := fun a => algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) R (xs a).2 with hus_def
  have hus : ∀ a, IsUnit (us a) := fun a => IsLocalization.map_units R (xs a).2
  have hφG : ∀ a, φ (G a) = g a * us a := fun a => by
    simp only [hφ, RingHom.comp_apply, hG a, hus_def]
    exact (hxs a).symm
  have hmG : ∀ a, φ (G a) ∈ maximalIdeal R := fun a => by
    rw [hφG]; exact Ideal.mul_mem_right _ _ (hm a)
  have hzero : ∑ a, (residue R (φ (lam a) * us a)) • (maximalIdeal R).toCotangent ⟨g a, hm a⟩ = 0 := by
    have h0 : (maximalIdeal R).toCotangent
        (∑ a, φ (lam a) • (⟨φ (G a), hmG a⟩ : maximalIdeal R)) = 0 := by
      rw [Ideal.toCotangent_eq_zero]
      simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hsq'
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : (⟨φ (G a), hmG a⟩ : maximalIdeal R) = us a • (⟨g a, hm a⟩ : maximalIdeal R) := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, smul_eq_mul, hφG]
      ring
    rw [hsplit, map_smul, map_smul, smul_smul]
    exact algebraMap_smul (ResidueField R) _ _
  have h4 := (Fintype.linearIndependent_iff.mp hli) _ hzero a
  rw [IsLocalRing.residue_eq_zero_iff] at h4
  apply hφcomap
  obtain ⟨u, hu⟩ := hus a
  have h5 := Ideal.mul_mem_right (↑u⁻¹ : R) _ h4
  rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at h5

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CentrePrimeInQuotient
