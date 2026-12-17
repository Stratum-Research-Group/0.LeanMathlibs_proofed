import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.PrincipalPowerNeighbourhoods
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

section
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.exists_mem_submonoid_mul_mem_of_fg (M : Submonoid R) [IsLocalization M S] (J I : Ideal R) (hJ : J.FG)
    (h : ∀ x ∈ J, algebraMap R S x ∈ I.map (algebraMap R S)) : ∃ s ∈ M, ∀ x ∈ J, s * x ∈ I := by
  classical
  obtain ⟨T, rfl⟩ := hJ
  have key : ∀ t ∈ T, ∃ c ∈ M, c * t ∈ I := by
    intro t ht
    obtain ⟨⟨⟨y, hy⟩, m⟩, hz⟩ := (IsLocalization.mem_map_algebraMap_iff M S).1 (h t (Ideal.subset_span ht))
    simp only at hz
    rw [← map_mul] at hz
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).1 hz
    refine ⟨c * m, mul_mem c.2 m.2, ?_⟩
    have : (c : R) * m * t = c * y := by rw [← hc]; ring
    rw [this]; exact I.mul_mem_left _ hy
  choose c hcM hcI using key
  refine ⟨∏ t ∈ T.attach, c t.1 t.2, prod_mem (fun t _ => hcM t.1 t.2), ?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨q, hq⟩ : c t ht ∣ ∏ t ∈ T.attach, c t.1 t.2 :=
      Finset.dvd_prod_of_mem (fun t : T => c t.1 t.2) (Finset.mem_attach _ ⟨t, ht⟩)
    rw [hq, mul_comm (c t ht) q, mul_assoc]; exact I.mul_mem_left _ (hcI t ht)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact I.add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.exists_primeCompl_mul_mem_of_map_eq_span [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p] (A : Ideal R) (g : R)
    (hg : algebraMap R S g ∈ nonZeroDivisors S) (hA : A.map (algebraMap R S) = Ideal.span {algebraMap R S g}) :
    ∃ h ∈ p.primeCompl, (∀ a ∈ A, h * a ∈ Ideal.span {g}) ∧ h * g ∈ A ∧ ∀ x, x * g = 0 → h * x = 0 := by
  obtain ⟨s1, hs1, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.exists_mem_submonoid_mul_mem_of_fg (S := S) p.primeCompl A (Ideal.span {g})
    (IsNoetherian.noetherian A) (fun x hx => by
      rw [Ideal.map_span, Set.image_singleton, ← hA]; exact Ideal.mem_map_of_mem _ hx)
  obtain ⟨s2, hs2, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.exists_mem_submonoid_mul_mem_of_fg (S := S) p.primeCompl (Ideal.span {g}) A
    ⟨{g}, by simp⟩ (fun x hx => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [hA, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨s3, hs3, h3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.exists_mem_submonoid_mul_mem_of_fg (S := S) p.primeCompl (LinearMap.ker (LinearMap.mulRight R g)) ⊥
    (IsNoetherian.noetherian _) (fun x hx => by
      have hx' : x * g = 0 := hx
      have : algebraMap R S x * algebraMap R S g = 0 := by rw [← map_mul, hx', map_zero]
      rw [(mul_right_mem_nonZeroDivisors_eq_zero_iff hg).1 this]; exact zero_mem _)
  refine ⟨s1 * s2 * s3, mul_mem (mul_mem hs1 hs2) hs3, ?_, ?_, ?_⟩
  · intro a ha
    have := h1 a ha
    rw [show s1 * s2 * s3 * a = (s2 * s3) * (s1 * a) by ring]; exact Ideal.mul_mem_left _ _ this
  · rw [show s1 * s2 * s3 * g = (s1 * s3) * (s2 * g) by ring]
    exact A.mul_mem_left _ (h2 g (Ideal.mem_span_singleton_self g))
  · intro x hx
    have := h3 x hx
    rw [Ideal.mem_bot] at this
    rw [show s1 * s2 * s3 * x = (s1 * s2) * (s3 * x) by ring, this, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.map_away_eq_span_of_mul_mem (A : Ideal R) (g h : R) (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away h T]
    (h1 : ∀ a ∈ A, h * a ∈ Ideal.span {g}) (h2 : h * g ∈ A) (h3 : ∀ x, x * g = 0 → h * x = 0) :
    A.map (algebraMap R T) = Ideal.span {algebraMap R T g} ∧ algebraMap R T g ∈ nonZeroDivisors T := by
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := T) h
  have inv : ∀ y : R, algebraMap R T y = ↑u⁻¹ * algebraMap R T (h * y) := by
    intro y; rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (h1 a ha)
    rw [Ideal.mem_comap, inv a, ← hr, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, inv]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h2)
  · rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨⟨x, m⟩, hxm⟩ := IsLocalization.surj (Submonoid.powers h) z
    simp only at hxm
    have e0 : algebraMap R T (x * g) = algebraMap R T 0 := by
      rw [map_mul, ← hxm, map_zero, mul_right_comm, hz, zero_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h) T).1 e0
    rw [mul_zero, ← mul_assoc] at hc
    have hx0 : h * (c * x) = 0 := h3 _ hc
    have hcu : IsUnit (algebraMap R T (h * c)) := by
      rw [map_mul]
      exact (IsLocalization.map_units T ⟨h, Submonoid.mem_powers h⟩).mul (IsLocalization.map_units T c)
    have hx : algebraMap R T x = 0 := by
      have : algebraMap R T (h * c) * algebraMap R T x = 0 := by rw [← map_mul, mul_assoc, hx0, map_zero]
      exact (hcu.mul_right_eq_zero).1 this
    have hmu := IsLocalization.map_units T m
    rw [hx] at hxm
    exact (hmu.mul_left_eq_zero).1 hxm

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.principal_power_nbhd_exists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.PrincipalStalkSpreads.{u} := by
  intro W I U w hw d g hN hg hmap
  let _ : Algebra Γ(W, U.1) (W.presheaf.stalk w) := (W.presheaf.germ U.1 w hw).hom.toAlgebra
  have _ : IsLocalization.AtPrime (W.presheaf.stalk w) (U.2.primeIdealOf ⟨w, hw⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨w, hw⟩
  obtain ⟨h, hp, h1, h2, h3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.exists_primeCompl_mul_mem_of_map_eq_span (S := W.presheaf.stalk w) (U.2.primeIdealOf ⟨w, hw⟩).asIdeal
    (I.ideal U ^ d) g hg hmap
  let _ : Algebra Γ(W, U.1) Γ(W, W.basicOpen h) := (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom.toAlgebra
  have _ : IsLocalization.Away h Γ(W, W.basicOpen h) := U.2.isLocalization_basicOpen h
  obtain ⟨e1, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.map_away_eq_span_of_mul_mem (I.ideal U ^ d) g h Γ(W, W.basicOpen h) h1 h2 h3
  refine ⟨W.affineBasicOpen h, algebraMap Γ(W, U.1) Γ(W, W.basicOpen h) g, ?_, e2, ?_⟩
  · show w ∈ W.basicOpen h
    rw [Scheme.mem_basicOpen W h w hw]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk w) _ h).2 hp
  · rw [← I.map_ideal_basicOpen U h]
    exact (Ideal.map_pow _ _ _).symm.trans e1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpreadingPrincipalIdeals.PrincipalPowerNeighbourhoods
