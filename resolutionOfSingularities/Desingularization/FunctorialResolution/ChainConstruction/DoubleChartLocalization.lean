import Desingularization.FunctorialResolution.ChainConstruction.CenterCharts
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
open scoped Pointwise

theorem exists_principal_of_mul_eq_span {R : Type*} [CommRing R] [IsLocalRing R] (I J : Ideal R) (t : R)
    (ht : t ∈ nonZeroDivisors R) (h : I * J = Ideal.span {t}) :
    ∃ b ∈ nonZeroDivisors R, J = Ideal.span {b} := by
  classical
  have ht' := mem_nonZeroDivisors_iff_right.mp ht
  have key : ∃ x ∈ I, ∃ y ∈ J, ∃ r : R, x * y = t * r ∧ IsUnit r := by
    by_contra hne
    push Not at hne
    have hle : I * J ≤ Ideal.span {t} * IsLocalRing.maximalIdeal R := by
      refine Ideal.mul_le.mpr fun x hx y hy => ?_
      have hxy : x * y ∈ Ideal.span {t} := h ▸ Ideal.mul_mem_mul hx hy
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxy
      have hr' : x * y = t * r := by rw [← hr, mul_comm]
      rw [hr']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t)
        ((IsLocalRing.mem_maximalIdeal r).mpr (hne x hx y hy r hr'))
    have htm : t ∈ Ideal.span {t} * IsLocalRing.maximalIdeal R :=
      hle (h ▸ Ideal.mem_span_singleton_self t)
    obtain ⟨z, hz, hzt⟩ := Ideal.mem_span_singleton_mul.mp htm
    have h0 : (1 - z) * t = 0 := by rw [sub_mul, one_mul, mul_comm, hzt, sub_self]
    have hz1 : z = 1 := (sub_eq_zero.mp (ht' _ h0)).symm
    exact (IsLocalRing.mem_maximalIdeal z).mp hz (hz1 ▸ isUnit_one)
  obtain ⟨x, hx, y, hy, r, hxy, hr⟩ := key
  refine ⟨y, ?_, ?_⟩
  · refine mem_nonZeroDivisors_iff_right.mpr fun z hz => ?_
    have h0 : (r * z) * t = 0 := by
      calc (r * z) * t = z * (t * r) := by ring
        _ = z * (x * y) := by rw [hxy]
        _ = x * (z * y) := by ring
        _ = 0 := by rw [hz, mul_zero]
    exact hr.mul_right_eq_zero.mp (ht' _ h0)
  · apply le_antisymm
    · intro w hw
      have hxw : x * w ∈ Ideal.span {t} := h ▸ Ideal.mul_mem_mul hx hw
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hxw
      have h0 : (r * w - y * s) * t = 0 := by
        calc (r * w - y * s) * t = w * (t * r) - y * (s * t) := by ring
          _ = 0 := by rw [← hxy, hs]; ring
      have hrw : r * w = y * s := sub_eq_zero.mp (ht' _ h0)
      refine Ideal.mem_span_singleton'.mpr ⟨s * ↑hr.unit⁻¹, ?_⟩
      calc s * ↑hr.unit⁻¹ * y = ↑hr.unit⁻¹ * (y * s) := by ring
        _ = ↑hr.unit⁻¹ * (r * w) := by rw [hrw]
        _ = w := by rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    · exact (Ideal.span_singleton_le_iff_mem _).mpr hy

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem isUnit_mul_inverse {x y : K} (hx : IsUnit x) (hy : IsUnit y) :
    IsUnit (x * Ring.inverse y) := by
  exact hx.mul hy.ringInverse

private lemma inverse_mul_inverse_of_isUnit {x y : K} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x * Ring.inverse y) = y * Ring.inverse x := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [Ring.inverse_unit b, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit a, mul_inv_rev, inv_inv,
    Units.val_mul]

private lemma mem_normalizedBlowup_of_mem_adjoin {X G : Set K} {g x : K}
    (hx : x ∈ Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) :
    x ∈ normalizedBlowupSubalgebra (A := A) X G g := by
  rw [normalizedBlowupSubalgebra.eq_1, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))

private lemma generator_mem_centerChart {mc : ℕ} (cc : Fin mc → A) (b : A) (k : Fin mc) :
    algebraMap A K (cc k) * Ring.inverse (algebraMap A K b) ∈ centerChart (K := K) cc b := by
  rw [centerChart.eq_1]
  exact mem_normalizedBlowup_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨_, ⟨k, rfl⟩, rfl⟩))

private lemma mul_inverse_mem_centerChart {mc : ℕ} (cc : Fin mc → A) (b x : A)
    (hx : x ∈ Ideal.span (Set.range cc)) :
    algebraMap A K x * Ring.inverse (algebraMap A K b) ∈ centerChart (K := K) cc b := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
  simp only [smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun k _ => ?_
  rw [mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (generator_mem_centerChart cc b k)

private lemma adjoinInverse_normalizedBlowup_le {X G : Set K} {g t : K} {D : Subalgebra A K}
    (hD : IsIntegrallyClosedSubalgebra D) (hX : X ⊆ D) (hG : ∀ n ∈ G, n * Ring.inverse g ∈ D)
    (ht : Ring.inverse t ∈ D) : adjoinInverse (normalizedBlowupSubalgebra (A := A) X G g) t ≤ D := by
  rw [adjoinInverse.eq_1, Algebra.adjoin_le_iff]
  rintro z (hz | rfl)
  · have hS : Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ D := by
      rw [Algebra.adjoin_le_iff]
      rintro w (hw | ⟨n, hn, rfl⟩)
      · exact hX hw
      · exact hG n hn
    have hz' : z ∈ normalizedBlowupSubalgebra (A := A) X G g := hz
    rw [normalizedBlowupSubalgebra.eq_1, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz'
    exact hD z (isIntegral_of_le hS hz')
  · exact ht

private lemma adjoinInverse_centerChart_le_of_closed {mc : ℕ} (cc : Fin mc → A) (b : A) {t : K} {D : Subalgebra A K}
    (hD : IsIntegrallyClosedSubalgebra D)
    (hG : ∀ k, algebraMap A K (cc k) * Ring.inverse (algebraMap A K b) ∈ D) (ht : Ring.inverse t ∈ D) :
    adjoinInverse (centerChart (K := K) cc b) t ≤ D := by
  rw [centerChart.eq_1]
  refine adjoinInverse_normalizedBlowup_le hD ?_ ?_ ht
  · rintro _ ⟨a, rfl⟩
    exact D.algebraMap_mem a
  · rintro _ ⟨k, rfl⟩
    exact hG k

private lemma isIntegrallyClosed_adjoinInverse_centerChart {mc : ℕ} (cc : Fin mc → A) (b : A) {t : K}
    (ht : t ∈ centerChart (K := K) cc b) (hu : IsUnit t) :
    IsIntegrallyClosedSubalgebra (adjoinInverse (centerChart (K := K) cc b) t) :=
  isIntegrallyClosedSubalgebra_adjoinInverse
    (by rw [centerChart.eq_1]; exact isIntegrallyClosedSubalgebra_normalizedBlowupSubalgebra _ _ _) ht hu

theorem double_chart_localization_cover [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hnzd : ∀ i, cc i ∈ nonZeroDivisors A) {a b : ℕ}
    (cg : Fin a → A) (cg' : Fin b → A) (hg : Ideal.span (Set.range cg) = 𝔠)
    (hg' : Ideal.span (Set.range cg') = 𝔠 * IS) (hgg : ∀ j j', cg j * cg' j' ∈ nonZeroDivisors A)
    (i : Fin mc) (𝔮 : Ideal (centerChart (K := K) cc (cc i))) (h𝔮 : 𝔮.IsPrime) :
    ∃ (j : Fin a) (j' : Fin b) (t : K) (ht : t ∈ centerChart (K := K) cc (cc i)) (t' : K),
      (⟨t, ht⟩ : centerChart (K := K) cc (cc i)) ∉ 𝔮 ∧ t ∈ nonZeroDivisors K ∧ t' ∈ nonZeroDivisors K ∧
      t' ∈ centerChart (K := K) cc (cg j * cg' j') ∧
      adjoinInverse (centerChart (K := K) cc (cc i)) t = adjoinInverse (centerChart (K := K) cc (cg j * cg' j')) t' := by
  classical
  have hci : IsUnit (algebraMap A K (cc i)) := IsLocalization.map_units K (⟨cc i, hnzd i⟩ : nonZeroDivisors A)
  have hspan' : Ideal.span (Set.range cc) = Ideal.span (Set.range cg * Set.range cg') := by
    rw [hspan, ← hg', ← hg, Ideal.span_mul_span']
  have hmem : ∀ x ∈ Ideal.span (Set.range cc),
      algebraMap A K x * Ring.inverse (algebraMap A K (cc i)) ∈ centerChart (K := K) cc (cc i) :=
    fun x hx => mul_inverse_mem_centerChart cc (cc i) x hx
  have hprod : ∀ j j', cg j * cg' j' ∈ Ideal.span (Set.range cc) := by
    intro j j'
    rw [hspan']
    exact Ideal.subset_span (Set.mul_mem_mul ⟨j, rfl⟩ ⟨j', rfl⟩)
  have hex : ∃ j j', (⟨algebraMap A K (cg j * cg' j') * Ring.inverse (algebraMap A K (cc i)),
      hmem _ (hprod j j')⟩ : centerChart (K := K) cc (cc i)) ∉ 𝔮 := by
    by_contra hne
    push Not at hne
    let N : Submodule A A :=
      { carrier := {x | ∃ h : x ∈ Ideal.span (Set.range cc),
          (⟨algebraMap A K x * Ring.inverse (algebraMap A K (cc i)), hmem x h⟩ :
            centerChart (K := K) cc (cc i)) ∈ 𝔮}
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨add_mem ha hb, ?_⟩
          convert 𝔮.add_mem ha' hb' using 1
          exact Subtype.ext (by simp [add_mul])
        zero_mem' := by
          refine ⟨Submodule.zero_mem _, ?_⟩
          convert 𝔮.zero_mem using 1
          exact Subtype.ext (by simp)
        smul_mem' := by
          rintro c x ⟨hx, hx'⟩
          refine ⟨Submodule.smul_mem _ c hx, ?_⟩
          convert 𝔮.mul_mem_left (algebraMap A (centerChart (K := K) cc (cc i)) c) hx' using 1
          exact Subtype.ext (by simp [mul_assoc]) }
    have hle : Ideal.span (Set.range cg * Set.range cg') ≤ N := by
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
      exact ⟨hprod j j', hne j j'⟩
    have hcm : cc i ∈ Ideal.span (Set.range cg * Set.range cg') := hspan' ▸ Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨_, h2⟩ := hle hcm
    apply h𝔮.ne_top
    rw [Ideal.eq_top_iff_one]
    convert h2 using 1
    exact Subtype.ext (by simp [Ring.mul_inverse_cancel _ hci])
  obtain ⟨j, j', hq⟩ := hex
  have hgu : IsUnit (algebraMap A K (cg j * cg' j')) :=
    IsLocalization.map_units K (⟨_, hgg j j'⟩ : nonZeroDivisors A)
  have htu := isUnit_mul_inverse hgu hci
  have htu' := isUnit_mul_inverse hci hgu
  have htmem := hmem _ (hprod j j')
  have htmem' := generator_mem_centerChart (K := K) cc (cg j * cg' j') i
  have hg1 := Ring.mul_inverse_cancel _ hgu
  have hc1 := Ring.mul_inverse_cancel _ hci
  refine ⟨j, j', _, htmem, _, hq, htu.mem_nonZeroDivisors, htu'.mem_nonZeroDivisors, htmem', ?_⟩
  apply le_antisymm
  · refine adjoinInverse_centerChart_le_of_closed cc (cc i)
      (isIntegrallyClosed_adjoinInverse_centerChart cc _ htmem' htu') (fun k => ?_) ?_
    · have e : algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cc i)) =
          (algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cg j * cg' j'))) *
            Ring.inverse (algebraMap A K (cc i) * Ring.inverse (algebraMap A K (cg j * cg' j'))) := by
        rw [inverse_mul_inverse_of_isUnit hci hgu]
        linear_combination (-(algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cc i)))) * hg1
      rw [e]
      exact Subalgebra.mul_mem _ (le_adjoinInverse _ _ (generator_mem_centerChart cc _ k))
        (inverse_mem_adjoinInverse _ _)
    · rw [inverse_mul_inverse_of_isUnit hgu hci]
      exact le_adjoinInverse _ _ htmem'
  · refine adjoinInverse_centerChart_le_of_closed cc _
      (isIntegrallyClosed_adjoinInverse_centerChart cc (cc i) htmem htu) (fun k => ?_) ?_
    · have e : algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cg j * cg' j')) =
          (algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cc i))) *
            Ring.inverse (algebraMap A K (cg j * cg' j') * Ring.inverse (algebraMap A K (cc i))) := by
        rw [inverse_mul_inverse_of_isUnit hgu hci]
        linear_combination (-(algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cg j * cg' j')))) * hc1
      rw [e]
      exact Subalgebra.mul_mem _ (le_adjoinInverse _ _ (generator_mem_centerChart cc _ k))
        (inverse_mem_adjoinInverse _ _)
    · rw [inverse_mul_inverse_of_isUnit hci hgu]
      exact le_adjoinInverse _ _ htmem

theorem double_chart_localization_principal [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) (hnzd : ∀ i, cc i ∈ nonZeroDivisors A) (i : Fin mc)
    (R : Subalgebra A K) (hR : centerChart (K := K) cc (cc i) ≤ R) (P : Ideal R) [P.IsPrime] :
    ∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
      IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t} := by
  classical
  have hci : IsUnit (algebraMap A K (cc i)) := IsLocalization.map_units K (⟨cc i, hnzd i⟩ : nonZeroDivisors A)
  have hfac : ∀ k, algebraMap A (Localization.AtPrime P) (cc k) =
      algebraMap R (Localization.AtPrime P)
        ⟨algebraMap A K (cc k) * Ring.inverse (algebraMap A K (cc i)),
          hR (generator_mem_centerChart cc (cc i) k)⟩ * algebraMap A (Localization.AtPrime P) (cc i) := by
    intro k
    rw [IsScalarTower.algebraMap_apply A R (Localization.AtPrime P) (cc k),
      IsScalarTower.algebraMap_apply A R (Localization.AtPrime P) (cc i), ← map_mul]
    congr 1
    apply Subtype.ext
    simp [mul_assoc, Ring.inverse_mul_cancel _ hci]
  have hmap : (Ideal.span (Set.range cc)).map (algebraMap A (Localization.AtPrime P)) =
      Ideal.span {algebraMap A (Localization.AtPrime P) (cc i)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [hfac k]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨cc i, ⟨i, rfl⟩, rfl⟩
  have hnz : algebraMap A (Localization.AtPrime P) (cc i) ∈ nonZeroDivisors (Localization.AtPrime P) := by
    rw [IsScalarTower.algebraMap_apply A R (Localization.AtPrime P)]
    apply IsLocalization.map_nonZeroDivisors_le P.primeCompl (Localization.AtPrime P)
    refine ⟨algebraMap A R (cc i), ?_, rfl⟩
    refine mem_nonZeroDivisors_iff_right.mpr fun z hz => ?_
    have h0 : (z : K) * algebraMap A K (cc i) = 0 := by simpa using congrArg Subtype.val hz
    exact Subtype.ext (by simpa using hci.mul_left_eq_zero.mp h0)
  have h2 : 𝔠.map (algebraMap A (Localization.AtPrime P)) *
      (𝔠 * IS).map (algebraMap A (Localization.AtPrime P)) =
        Ideal.span {algebraMap A (Localization.AtPrime P) (cc i)} := by
    rw [← Ideal.map_mul, ← hspan, hmap]
  obtain ⟨b, hb, hbJ⟩ := exists_principal_of_mul_eq_span _ _ _ hnz h2
  have h3 : 𝔠.map (algebraMap A (Localization.AtPrime P)) * IS.map (algebraMap A (Localization.AtPrime P)) =
      Ideal.span {b} := by
    rw [← Ideal.map_mul, ← hbJ, Ideal.map_mul]
  exact exists_principal_of_mul_eq_span _ _ _ hb h3

theorem double_chart_localization : DoubleChartLocalization.{u} := by
  unfold DoubleChartLocalization
  intro A K _ _ _ _ 𝔠 IS mc cc hspan hnzd
  exact ⟨fun a b cg cg' hg hg' hgg i 𝔮 h𝔮 =>
      double_chart_localization_cover 𝔠 IS cc hspan hnzd cg cg' hg hg' hgg i 𝔮 h𝔮,
    fun i R hR P _ => double_chart_localization_principal 𝔠 IS cc hspan hnzd i R hR P⟩

end Desingularization.FunctorialResolution.ChainConstruction
