import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SquareOfMaximalIdeal
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.map_mem_maximalIdeal_sq {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing B] (ψ : A →+* B) (I : Ideal A)
    (hI : ∀ b ∈ I, ¬ IsUnit (ψ b)) {x : A} (hx : x ∈ I ^ 2) : ψ x ∈ IsLocalRing.maximalIdeal B ^ 2 := by
  have h1 : I ≤ (IsLocalRing.maximalIdeal B).comap ψ := fun b hb => (IsLocalRing.mem_maximalIdeal _).2 (hI b hb)
  exact Ideal.le_comap_pow ψ 2 (Ideal.pow_right_mono h1 2 hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.germ_mem_maximalIdeal_sq_of_mem_sq {R : Type u} [CommRing R] {Y : Scheme.{u}} (c : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion c]
    (w : Spec (CommRingCat.of R)) (g : Γ(Y, ⊤))
    (h : (Scheme.ΓSpecIso (CommRingCat.of R)).hom (c.appTop g) ∈ (show PrimeSpectrum R from w).asIdeal ^ 2) :
    Y.presheaf.germ ⊤ (c.base w) trivial g ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (c.base w)) ^ 2 := by
  set ψ : R →+* (Spec (CommRingCat.of R)).presheaf.stalk w :=
    ((Spec (CommRingCat.of R)).presheaf.germ ⊤ w trivial).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    with hψdef
  have hψ : ∀ b ∈ (show PrimeSpectrum R from w).asIdeal, ¬ IsUnit (ψ b) := by
    intro b hb hu
    have hz : w ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv '' {b}) := by
      rw [Spec_zeroLocus_eq_zeroLocus]
      exact (PrimeSpectrum.mem_zeroLocus (show PrimeSpectrum R from w) _).2 (Set.singleton_subset_iff.2 hb)
    rw [Set.image_singleton, Scheme.mem_zeroLocus_iff] at hz
    exact hz _ rfl ((Scheme.mem_basicOpen (Spec (CommRingCat.of R)) (U := ⊤) _ w trivial).2 hu)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.map_mem_maximalIdeal_sq ψ _ hψ h
  have e1 : ψ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (c.appTop g)) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ w trivial (c.appTop g) := by
    simp [ψ]
  rw [e1] at h1
  have e2 : c.stalkMap w (Y.presheaf.germ ⊤ (c.base w) trivial g) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ w trivial (c.appTop g) :=
    Scheme.Hom.germ_stalkMap_apply c ⊤ w trivial g
  have hφi : ∀ b ∈ IsLocalRing.maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk w),
      ¬ IsUnit ((inv (c.stalkMap w)).hom b) := by
    intro b hb hu
    apply (IsLocalRing.mem_maximalIdeal _).1 hb
    have : (c.stalkMap w).hom ((inv (c.stalkMap w)).hom b) = b := by simp
    rw [← this]
    exact hu.map _
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.map_mem_maximalIdeal_sq (inv (c.stalkMap w)).hom _ hφi h1
  rw [← e2] at h2
  simpa using h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_single_coordinate_of_not_mem_sq {R : Type u} [CommRing R] {n : ℕ} (x : Fin n → R) (γ : Fin n → ℕ) (a : R) (u : Rˣ)
    (hxa : ∏ i, x i ^ γ i = a * u) (P : Ideal R) [P.IsPrime] (ha : a ∈ P) (ha2 : a ∉ P ^ 2) :
    ∃ k, 0 < γ k ∧ ∀ i ≠ k, x i ^ γ i ∉ P := by
  have hmem : ∏ i, x i ^ γ i ∈ P := hxa ▸ P.mul_mem_right _ ha
  obtain ⟨k, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
  have hγk : 0 < γ k := by
    rcases Nat.eq_zero_or_pos (γ k) with h | h
    · rw [h, pow_zero] at hk
      exact absurd ((Ideal.eq_top_iff_one _).2 hk) (Ideal.IsPrime.ne_top inferInstance)
    · exact h
  refine ⟨k, hγk, fun i hi hiP => ha2 ?_⟩
  have h2 : ∏ j, x j ^ γ j ∈ P ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) _ (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩), ← mul_assoc, sq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hk hiP)
  have : a = (∏ j, x j ^ γ j) * ↑u⁻¹ := by rw [hxa, mul_assoc, Units.mul_inv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SquareOfMaximalIdeal
