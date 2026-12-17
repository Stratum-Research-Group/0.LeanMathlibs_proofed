import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.NewtonLemma
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PowerSeriesAdicCompletion
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

section
variable {A E : Type u} [CommRing A] [CommRing E]

theorem pow_dvd_of_mem_span_pow {ι : Type} (t : ι → A) (g : A →+* E) (π : E) (h : ∀ i, π ∣ g (t i)) (n : ℕ) {x : A}
    (hx : x ∈ Ideal.span (Set.range t) ^ n) : π ^ n ∣ g x := by
  have h1 : (Ideal.span (Set.range t)).map g ≤ Ideal.span {π} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton.2 (h i)
  have := Ideal.pow_right_mono h1 n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem g hx)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

theorem associated_of_sq_dvd_sub {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) {x : E} (h : π ^ 2 ∣ x - π) : Associated x π := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, hu⟩ := isUnit_one_add_mul hπ c
  exact Associated.symm ⟨u, by rw [hu, sub_eq_iff_eq_add.1 hc]; ring⟩

theorem dvd_pow_of_pow_succ_dvd_sub {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) {j j' : E} {M : ℕ} (hj : j ∣ π ^ M)
    (h : π ^ (M + 1) ∣ j' - j) : j' ∣ π ^ M := by
  obtain ⟨w, hw⟩ := hj
  obtain ⟨c, hc⟩ := h
  obtain ⟨u, hu⟩ := isUnit_one_add_mul hπ (c * w)
  refine ⟨w * ↑u⁻¹, ?_⟩
  have e : j' * w = π ^ M * u := by rw [hu, sub_eq_iff_eq_add.1 hc, add_mul, ← hw]; ring
  rw [← mul_assoc, e, mul_assoc, Units.mul_inv, mul_one]

theorem exists_sub_one_mem_dvd_of_le_span_sup_pow (T : Ideal A) (hT : T.FG) (π j : A) (M n : ℕ) (hn : M + 2 ≤ n) (h1 : T ≤ Ideal.span {π} ⊔ T ^ n)
    (h2 : π ^ M ∈ Ideal.span {j} ⊔ T ^ n) :
    ∃ ε : A, ε - 1 ∈ Ideal.span {π} ⊔ T ∧ (∀ t ∈ T, π ∣ ε * t) ∧ j ∣ ε * π ^ M := by
  obtain ⟨e, he1, he2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := T) (N := Ideal.span {π})
    (N' := T) (P := T) hT le_rfl (h1.trans (sup_le_sup_left (by
      rw [Ideal.smul_eq_mul, ← pow_two]; exact Ideal.pow_le_pow_right (by omega)) _))
  have he : ∀ t ∈ T, π ∣ e * t := fun t ht =>
    Ideal.mem_span_singleton.1 (he2 (Submodule.smul_mem_pointwise_smul t e T ht))
  have hp : ∀ k : ℕ, ∀ x ∈ T ^ k, π ^ k ∣ e ^ k * x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => by rw [mul_add]; exact dvd_add ha hb
      have := mul_dvd_mul (ih a ha) (he b hb)
      rw [← pow_succ] at this
      convert this using 1; ring
  obtain ⟨a, ha, r, hr, hs⟩ := Submodule.mem_sup.1 h2
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 ha
  obtain ⟨c, hc⟩ := hp n r hr
  obtain ⟨b, rfl⟩ : ∃ b, n = M + 1 + b := ⟨n - M - 1, by omega⟩
  refine ⟨e * (e ^ (M + 1 + b) - π * (π ^ b * c)), ?_, fun t ht => ?_, ⟨e * e ^ (M + 1 + b) * w, ?_⟩⟩
  · have : e * (e ^ (M + 1 + b) - π * (π ^ b * c)) - 1 = π * (-(e * π ^ b * c)) + (e ^ (M + 1 + b + 1) - 1) := by ring
    rw [this]
    refine add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))) (Ideal.mem_sup_right ?_)
    have h3 := sub_dvd_pow_sub_pow e 1 (M + 1 + b + 1)
    rw [one_pow] at h3
    obtain ⟨q, hq⟩ := h3
    rw [hq]; exact T.mul_mem_right _ he1
  · convert (he t ht).mul_left (e ^ (M + 1 + b) - π * (π ^ b * c)) using 1; ring
  · have : e * (e ^ (M + 1 + b) - π * (π ^ b * c)) * π ^ M =
        e * (e ^ (M + 1 + b) * π ^ M - π ^ (M + 1 + b) * c) := by ring
    rw [this, ← hc, ← hs]; ring

theorem jacobianDet_sub_mem_of_sub_mem (ι : A →+* E) (K : Ideal E) {l : ℕ} (D0 : Fin l → IntDerivation A) (F0 : Fin l → A) (D : Fin l → IntDerivation E) (F : Fin l → E)
    (h : ∀ i j, (D j).1 (F i) - ι ((D0 j).1 (F0 i)) ∈ K) : jacobianDet D F - ι (jacobianDet D0 F0) ∈ K := by
  rw [← Ideal.Quotient.eq, jacobianDet, jacobianDet, ← RingHom.comp_apply, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.2 (h i j)

theorem bijective_and_associated_of_approx {C : Type u} [CommRing C] [IsNoetherianRing C] {a : E} {c : C} (hE : IsAdicComplete (Ideal.span {a}) E)
    (hC : IsAdicComplete (Ideal.span {c}) C) (be : C →+* E) (ga : E →+* C) (φ : A →+* E) (g : A →+* C) (π₀ : A)
    (hg : g π₀ = c) (hφ : a ^ 2 ∣ φ π₀ - a) (hbe : ∀ x, a ^ 2 ∣ be (g x) - φ x) (hga : ∀ x, c ^ 2 ∣ ga (φ x) - g x)
    (hga' : c ∣ ga a) (sE : ∀ y, ∃ x, a ∣ y - φ x) (sC : ∀ y, ∃ x, c ∣ y - g x) :
    Function.Bijective be ∧ Associated (be c) a := by
  have h1 : Associated (be c) a := associated_of_sq_dvd_sub hE (by
    have := dvd_add (hbe π₀) hφ
    rw [hg] at this; simpa using this)
  have h2 : ∀ x, c ^ 2 ∣ ga (be (g x)) - g x := fun x => by
    have := dvd_add ((pow_dvd_pow_of_dvd hga' 2).trans (by simpa using map_dvd ga (hbe x))) (hga x)
    simpa using this
  have h3 : Function.Surjective (ga.comp be) := surjective_of_surjective_mod hC hC _ (associated_of_sq_dvd_sub hC (by
    have := h2 π₀
    rwa [hg] at this)) fun y => by
      obtain ⟨x, hx⟩ := sC y
      refine ⟨g x, ?_⟩
      have := dvd_sub hx ((dvd_pow_self c two_ne_zero).trans (h2 x))
      convert this using 1
      simp
  refine ⟨⟨Function.Injective.of_comp (f := ga) (injective_of_surjective _ h3), surjective_of_surjective_mod hC hE be h1 fun y => ?_⟩, h1⟩
  obtain ⟨x, hx⟩ := sE y
  refine ⟨g x, ?_⟩
  have := dvd_sub hx ((dvd_pow_self a two_ne_zero).trans (hbe x))
  convert this using 1
  ring
end

variable {κ : Type u} [Field κ] {m N : ℕ}

theorem mem_sup_pow_of_mapToPowerSeries_mem_map_sup_pow (n : ℕ) (J0 : Ideal (MvPolynomialOverPolynomial κ m N)) (x0 : MvPolynomialOverPolynomial κ m N)
    (h : mapToPowerSeries κ m N x0 ∈ J0.map (mapToPowerSeries κ m N) ⊔ tIdealOverPowerSeries κ m N ^ n) : x0 ∈ J0 ⊔ tIdealOverPolynomial κ m N ^ n := by
  have key : ∀ x ∈ J0.map (mapToPowerSeries κ m N), ∃ y ∈ J0, x - mapToPowerSeries κ m N y ∈ tIdealOverPowerSeries κ m N ^ n := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∃ y ∈ J0, x - mapToPowerSeries κ m N y ∈ tIdealOverPowerSeries κ m N ^ n) ?_ ⟨0, J0.zero_mem, by simp⟩
      ?_ ?_ hx
    · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, by simp⟩
    · rintro a b - - ⟨y, hy, h1⟩ ⟨z, hz, h2⟩
      exact ⟨y + z, add_mem hy hz, by convert add_mem h1 h2 using 1; rw [map_add]; ring⟩
    · rintro r a - ⟨y, hy, h1⟩
      obtain ⟨r0, hr⟩ := exists_sub_mapToPowerSeries_mem_pow n r
      refine ⟨r0 * y, J0.mul_mem_left _ hy, ?_⟩
      convert add_mem (Ideal.mul_mem_left _ r h1) (Ideal.mul_mem_right (mapToPowerSeries κ m N y) _ hr) using 1
      rw [map_mul, smul_eq_mul]; ring
  obtain ⟨a, ha, r, hr, hs⟩ := Submodule.mem_sup.1 h
  obtain ⟨y, hy, h1⟩ := key a ha
  have : x0 - y ∈ tIdealOverPolynomial κ m N ^ n := mem_pow_of_mapToPowerSeries_mem_pow n _ (by
    rw [map_sub, ← hs]; convert add_mem h1 hr using 1; ring)
  have e : x0 = y + (x0 - y) := by ring
  rw [e]; exact add_mem (Ideal.mem_sup_left hy) (Ideal.mem_sup_right this)

theorem span_sup_span_le_map_sup_pow_of_sub_mem_pow (n : ℕ) {l : ℕ} (F : Fin l → MvPolynomialOverPowerSeries κ m N) (F0 : Fin l → MvPolynomialOverPolynomial κ m N) (x : MvPolynomialOverPowerSeries κ m N) (x0 : MvPolynomialOverPolynomial κ m N)
    (hF : ∀ i, F i - mapToPowerSeries κ m N (F0 i) ∈ tIdealOverPowerSeries κ m N ^ n) (hx : x - mapToPowerSeries κ m N x0 ∈ tIdealOverPowerSeries κ m N ^ n) :
    Ideal.span {x} ⊔ Ideal.span (Set.range F) ≤
      (Ideal.span {x0} ⊔ Ideal.span (Set.range F0)).map (mapToPowerSeries κ m N) ⊔ tIdealOverPowerSeries κ m N ^ n := by
  have k : ∀ y y0, y0 ∈ Ideal.span {x0} ⊔ Ideal.span (Set.range F0) → y - mapToPowerSeries κ m N y0 ∈ tIdealOverPowerSeries κ m N ^ n →
      y ∈ (Ideal.span {x0} ⊔ Ideal.span (Set.range F0)).map (mapToPowerSeries κ m N) ⊔ tIdealOverPowerSeries κ m N ^ n := fun y y0 h0 h => by
    have e : y = mapToPowerSeries κ m N y0 + (y - mapToPowerSeries κ m N y0) := by ring
    rw [e]; exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h0)) (Ideal.mem_sup_right h)
  refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ rfl; exact k _ x0 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) hx
  · rintro _ ⟨i, rfl⟩; exact k _ (F0 i) (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)) (hF i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
