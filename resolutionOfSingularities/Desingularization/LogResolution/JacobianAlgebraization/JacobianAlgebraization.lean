import Desingularization.LogResolution.JacobianAlgebraization.RegularAwayFromJacobian
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion

theorem exists_quotient_ringHom_sq_dvd_sub (p : ℕ) [Fact p.Prime] {P E : Type u} [CommRing P] [CommRing E] [CharP P p] {D : ℕ} {v : Fin D → P}
    (hv : IsPBasis p v) {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) (φ : P →+* E) {l : ℕ} (F : Fin l → P)
    (Dr : Fin l → IntDerivation P) (M : ℕ) (j : E) (hj : j ∣ π ^ M) (hj' : π ^ (2 * M + 2) ∣ φ (jacobianDet Dr F) - j)
    (hF : ∀ i, π ^ (2 * M + 2) ∣ φ (F i)) :
    ∃ ψ : P ⧸ Ideal.span (Set.range F) →+* E, ∀ f, π ^ 2 ∣ ψ (Ideal.Quotient.mk _ f) - φ f := by
  obtain ⟨ψ, h1, h2⟩ := newtonApproximation p P E D v hv π hπ φ l F Dr M (2 * M + 2) (by omega)
    (dvd_pow_of_pow_succ_dvd_sub hπ hj ((pow_dvd_pow π (by omega)).trans hj')) hF
  refine ⟨Ideal.Quotient.lift _ ψ fun a ha => ?_, fun f => (pow_dvd_pow π (by omega)).trans (h2 f)⟩
  have : Ideal.span (Set.range F) ≤ RingHom.ker ψ := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
  exact this ha

theorem map_dvd_map_of_mem_span_sup {R E : Type u} [CommRing R] [CommRing E] (g : R →+* E) {l : ℕ} (F : Fin l → R) (hF : ∀ i, g (F i) = 0)
    {x y : R} (h : x ∈ Ideal.span {y} ⊔ Ideal.span (Set.range F)) : g y ∣ g x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  have : Ideal.span (Set.range F) ≤ RingHom.ker g := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hF i)
  rw [map_add, (RingHom.mem_ker).1 (this hb), add_zero]
  exact map_dvd g (Ideal.mem_span_singleton.1 ha)

theorem exists_dvd_sub_algebraMap_localizationAway {A : Type u} [CommRing A] (ε : A) (c : Localization.Away ε) (h : c ∣ algebraMap A _ ε - 1)
    (d : Localization.Away ε) : ∃ a : A, c ∣ d - algebraMap A _ a := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj ε d
  refine ⟨a, ?_⟩
  have h2 := h.trans (sub_dvd_pow_sub_pow (algebraMap A (Localization.Away ε) ε) 1 k)
  rw [← ha]
  convert (h2.mul_left d).neg_right using 1
  ring

theorem dvd_of_sq_dvd_sub_of_sq_dvd_sub {E : Type u} [CommRing E] {c x y : E} (h1 : c ^ 2 ∣ x - y) (h2 : c ^ 2 ∣ y - c) : c ∣ x := by
  have := dvd_add ((dvd_pow_self c two_ne_zero).trans (dvd_add h1 h2)) (dvd_refl c)
  convert this using 1; ring

variable (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m N l D M : ℕ} {v : Fin D → PolynomialRingOverPolynomial κ m N}
  {F : Fin l → PolynomialRingOverPowerSeries κ m N} {Dr : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)} {π : PolynomialRingOverPowerSeries κ m N} {F0 : Fin l → PolynomialRingOverPolynomial κ m N}
  {D0 : Fin l → IntDerivation (PolynomialRingOverPolynomial κ m N)} {π0 : PolynomialRingOverPolynomial κ m N}

theorem exists_ringHom_quotient_polynomialRingOverPowerSeries (hv : IsPBasis p (mapCoeToPowerSeries κ m N ∘ v)) (hF : ∀ i, F i - mapCoeToPowerSeries κ m N (F0 i) ∈ parameterIdeal κ m N ^ (2 * M + 2))
    (hπ : π - mapCoeToPowerSeries κ m N π0 ∈ parameterIdeal κ m N ^ (2 * M + 2)) (hj : jacobianDet Dr F - mapCoeToPowerSeries κ m N (jacobianDet D0 F0) ∈ parameterIdeal κ m N ^ (2 * M + 2))
    {C : Type u} [CommRing C] (g : PolynomialRingOverPolynomial κ m N →+* C) (hB : IsAdicComplete (Ideal.span {g π0}) C)
    (hgt : ∀ i, g π0 ∣ g (polynomialParameter κ N i)) (hgF : ∀ i, g (F0 i) = 0) (hgj : g (jacobianDet D0 F0) ∣ g π0 ^ M) :
    ∃ ga0 : PolynomialRingOverPowerSeries κ m N ⧸ Ideal.span (Set.range F) →+* C,
      (∀ x, g π0 ^ 2 ∣ ga0 (Ideal.Quotient.mk _ (mapCoeToPowerSeries κ m N x)) - g x) ∧ g π0 ∣ ga0 (Ideal.Quotient.mk _ π) := by
  have := charP_polynomialRingOverPowerSeries p (κ := κ) (m := m) (N := N)
  obtain ⟨G, hG⟩ := exists_ringHom_polynomialRingOverPowerSeries_extend (Ideal.span {g π0}) g fun i => Ideal.mem_span_singleton.2 (hgt i)
  have hGT : ∀ n x x0, x - mapCoeToPowerSeries κ m N x0 ∈ parameterIdeal κ m N ^ n → g π0 ^ n ∣ G x - g x0 := fun n x x0 hx => by
    have := pow_dvd_map_of_mem_span_pow _ G (g π0) (fun i => by rw [← mapCoeToPowerSeries_polynomialParameter, hG]; exact hgt i) n hx
    rwa [map_sub, hG] at this
  obtain ⟨ga0, h⟩ := exists_quotient_ringHom_sq_dvd_sub p hv hB G F Dr M _ hgj (hGT _ _ _ hj) fun i => by
    have := hGT _ _ _ (hF i)
    rwa [hgF, sub_zero] at this
  exact ⟨ga0, fun x => by rw [← hG x]; exact h _, dvd_of_sq_dvd_sub_of_sq_dvd_sub (h π) ((pow_dvd_pow _ (by omega)).trans (hGT _ _ _ hπ))⟩

end Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion
