import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.Spans
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealOverlaps

open Desingularization.FunctorialResolution.ChainConstruction

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma isUnit_ringInverse {x : K} (hx : IsUnit x) : IsUnit (Ring.inverse x) := by
  exact hx.ringInverse

lemma isIntegral_mono {B Y : Subalgebra A K} (h : B ≤ Y) {z : K} (hz : IsIntegral B z) : IsIntegral Y z := by
  obtain ⟨p, hp, hpz⟩ := hz
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, by rw [Polynomial.eval₂_map]; exact hpz⟩

lemma integrallyClosed_of_integral_extension {B Y : Subalgebra A K} (hBY : B ≤ Y) (hY : ∀ y ∈ Y, IsIntegral B y)
    (hY' : ∀ z : K, IsIntegral B z → z ∈ Y) : ∀ z : K, IsIntegral Y z → z ∈ Y := by
  intro z hz
  letI : Algebra B Y := (Subalgebra.inclusion hBY).toRingHom.toAlgebra
  haveI : IsScalarTower B Y K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral B Y := ⟨fun y => (isIntegral_algHom_iff (IsScalarTower.toAlgHom B Y K) Subtype.val_injective).mp (hY y y.2)⟩
  exact hY' z (isIntegral_trans z hz)

lemma mem_blowupChart {Xs G : Set K} {g x : K} :
    x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) Xs G g ↔ IsIntegral (Algebra.adjoin A (Xs ∪ (fun n => n * Ring.inverse g) '' G)) x := by
  exact Iff.rfl

lemma generator_mem_blowupChart {Xs G : Set K} {g x : K} (hx : x ∈ Xs ∪ (fun n => n * Ring.inverse g) '' G) :
    x ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) Xs G g := by
  rw [mem_blowupChart]
  exact isIntegral_algebraMap (R := ↥(Algebra.adjoin A (Xs ∪ (fun n => n * Ring.inverse g) '' G))) (A := K) (x := ⟨x, Algebra.subset_adjoin hx⟩)

lemma blowupChart_integrallyClosed (Xs G : Set K) (g : K) : ∀ z : K, IsIntegral (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) Xs G g) z → z ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) Xs G g := by
  intro z hz
  refine integrallyClosed_of_integral_extension (B := Algebra.adjoin A (Xs ∪ (fun n => n * Ring.inverse g) '' G)) ?_ ?_ ?_ z hz
  · intro y hy
    rw [mem_blowupChart]
    exact isIntegral_algebraMap (R := ↥(Algebra.adjoin A (Xs ∪ (fun n => n * Ring.inverse g) '' G))) (A := K) (x := ⟨y, hy⟩)
  · intro y hy
    exact mem_blowupChart.1 hy
  · intro w hw
    exact mem_blowupChart.2 hw

lemma blowupChart_le {Xs G : Set K} {g : K} {Y : Subalgebra A K} (hY : ∀ z : K, IsIntegral Y z → z ∈ Y)
    (hgen : Xs ∪ (fun n => n * Ring.inverse g) '' G ⊆ Y) : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) Xs G g ≤ Y := by
  intro x hx
  exact hY x (isIntegral_mono (Algebra.adjoin_le hgen) (mem_blowupChart.1 hx))

lemma mem_localization_of_mem {Y : Subalgebra A K} {t x : K} (hx : x ∈ Y) : x ∈ adjoinInverse Y t := by
  unfold adjoinInverse
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

lemma inverse_mem_localization (Y : Subalgebra A K) (t : K) : Ring.inverse t ∈ adjoinInverse Y t := by
  unfold adjoinInverse
  exact Algebra.subset_adjoin (Set.mem_union_right _ rfl)

lemma le_localization (Y : Subalgebra A K) (t : K) : Y ≤ adjoinInverse Y t := by
  exact fun _ hx => mem_localization_of_mem hx

lemma localization_le {Y Z : Subalgebra A K} {t : K} (hY : Y ≤ Z) (ht : Ring.inverse t ∈ Z) : adjoinInverse Y t ≤ Z := by
  unfold adjoinInverse
  exact Algebra.adjoin_le (Set.union_subset (fun x hx => hY hx) (Set.singleton_subset_iff.2 ht))

lemma exists_pow_mul_mem_of_mem_localization {Y : Subalgebra A K} {t : K} (ht : t ∈ Y) (htu : IsUnit t) {z : K} (hz : z ∈ adjoinInverse Y t) :
    ∃ N : ℕ, t ^ N * z ∈ Y := by
  unfold adjoinInverse at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by rw [pow_one, Ring.mul_inverse_cancel t htu]; exact Y.one_mem⟩
  | algebraMap r => exact ⟨0, by simpa using Y.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e : t ^ (a + b) * (x + y) = t ^ b * (t ^ a * x) + t ^ a * (t ^ b * y) := by ring
    rw [e]
    exact Y.add_mem (Y.mul_mem (Y.pow_mem ht _) ha) (Y.mul_mem (Y.pow_mem ht _) hb)
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e : t ^ (a + b) * (x * y) = (t ^ a * x) * (t ^ b * y) := by ring
    rw [e]
    exact Y.mul_mem ha hb

lemma localization_integrallyClosed {Y : Subalgebra A K} (hY : ∀ z : K, IsIntegral Y z → z ∈ Y) {t : K} (ht : t ∈ Y) (htu : IsUnit t) :
    ∀ z : K, IsIntegral (adjoinInverse Y t) z → z ∈ adjoinInverse Y t := by
  intro z hz
  obtain ⟨p, hpm, hpz⟩ := hz
  have hN : ∀ n : ℕ, ∃ N : ℕ, ∀ k < n, t ^ N * ((p.coeff k : adjoinInverse Y t) : K) ∈ Y := by
    intro n
    induction n with
    | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_mem_localization ht htu (p.coeff n).2
      refine ⟨N + M, fun k hk => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hk | rfl
      · have e : t ^ (N + M) * ((p.coeff k : adjoinInverse Y t) : K) = t ^ M * (t ^ N * (p.coeff k : K)) := by ring
        rw [e]
        exact Y.mul_mem (Y.pow_mem ht _) (hN k hk)
      · have e : t ^ (N + M) * ((p.coeff k : adjoinInverse Y t) : K) = t ^ N * (t ^ M * (p.coeff k : K)) := by ring
        rw [e]
        exact Y.mul_mem (Y.pow_mem ht _) hM
  obtain ⟨N, hN⟩ := hN (p.natDegree + 1)
  have htN : t ^ N ∈ adjoinInverse Y t := le_localization Y t (Y.pow_mem ht N)
  obtain ⟨s, hsK⟩ : ∃ s : adjoinInverse Y t, (s : K) = t ^ N := ⟨⟨t ^ N, htN⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p.scaleRoots s := ⟨_, rfl⟩
  have hqm : q.Monic := hq ▸ (Polynomial.monic_scaleRoots_iff s).2 hpm
  have hlift : q ∈ Polynomial.lifts (Subalgebra.inclusion (le_localization Y t)).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    have hmem : ((q.coeff k : adjoinInverse Y t) : K) ∈ Y := by
      rw [hq, Polynomial.coeff_scaleRoots, Subalgebra.coe_mul, Subalgebra.coe_pow, hsK]
      rcases lt_trichotomy k p.natDegree with hk | rfl | hk
      · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
        rw [hj]
        have e : ((p.coeff k : adjoinInverse Y t) : K) * (t ^ N) ^ (j + 1) = (t ^ N * (p.coeff k : K)) * (t ^ N) ^ j := by ring
        rw [e]
        exact Y.mul_mem (hN k (by omega)) (Y.pow_mem (Y.pow_mem ht N) j)
      · rw [Polynomial.Monic.coeff_natDegree hpm, Nat.sub_self, pow_zero]
        simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
        simp
    exact ⟨⟨_, hmem⟩, Subtype.ext rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hqm
  have e : (algebraMap (adjoinInverse Y t) K).comp (Subalgebra.inclusion (le_localization Y t)).toRingHom = algebraMap Y K := by
    ext; rfl
  have hw : IsIntegral Y (t ^ N * z) := by
    refine ⟨q', hq'm, ?_⟩
    rw [← e, ← Polynomial.eval₂_map, hq'map, hq, ← hsK]
    exact (Polynomial.scaleRoots_eval₂_mul (algebraMap (adjoinInverse Y t) K) z s).trans (by rw [hpz, mul_zero])
  have hwY := hY _ hw
  have ez : z = Ring.inverse t ^ N * (t ^ N * z) := by
    rw [← mul_assoc, ← mul_pow, mul_comm (Ring.inverse t) t, Ring.mul_inverse_cancel t htu, one_pow, one_mul]
  rw [ez]
  exact (adjoinInverse Y t).mul_mem ((adjoinInverse Y t).pow_mem (inverse_mem_localization Y t) _) (mem_localization_of_mem hwY)

lemma mul_mem_of_mem_span {C Y : Subalgebra A K} (hC : C ≤ Y) {ι : Type*} (f : ι → K) (w : K) (hf : ∀ m, f m * w ∈ Y)
    {x : K} (hx : x ∈ Submodule.span C (Set.range f)) : x * w ∈ Y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact hf m
  | zero => rw [zero_mul]; exact Y.zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact Y.add_mem hx hy
  | smul c x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact Y.mul_mem (hC c.2) hx

variable [IsLocalization (nonZeroDivisors A) K]

include A in
lemma isUnit_of_mem_nonZeroDivisors {x : K} (hx : x ∈ nonZeroDivisors K) : IsUnit x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  dsimp only at hx ⊢
  have hinj := IsLocalization.injective K (le_refl (nonZeroDivisors A))
  have ha : a ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro b hb
    apply hinj
    rw [map_zero]
    have h1 : (algebraMap A K b) * IsLocalization.mk' K a s = 0 := by
      rw [← IsLocalization.mk'_one (M := nonZeroDivisors A) K b, ← IsLocalization.mk'_mul, one_mul, hb, IsLocalization.mk'_zero]
    exact (mem_nonZeroDivisors_iff_right.1 hx) _ h1
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  refine (IsLocalization.map_units K (⟨a, ha⟩ : nonZeroDivisors A)).mul (IsUnit.of_mul_eq_one ((algebraMap A K) s) ?_)
  rw [IsLocalization.mk'_spec, map_one]

end

private lemma ring_inverse_eq_of_mul_eq_one' {R : Type*} [CommRing R] {x y : R} (hx : IsUnit x) (h : x * y = 1) :
    Ring.inverse x = y := by
  calc Ring.inverse x = Ring.inverse x * (x * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel x hx, one_mul]

private lemma centerChart_eq_blowupChart' {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {mc : ℕ} (cc : Fin mc → A) (a : A) :
    centerChart (K := K) cc a = _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A)
      (Set.range (algebraMap A K)) (Set.range (algebraMap A K ∘ cc)) (algebraMap A K a) := rfl

theorem overlap_eq_localization : OverlapIsLocalization.{u} := by
  unfold OverlapIsLocalization
  intro A K _ _ _ _ IS mc cc hcc mn nnG hcov i l i' l'
  unfold SecondGeneratorsCover at hcov
  obtain ⟨hgen, -, -, hspan⟩ := hcov
  have hunitA : ∀ j, IsUnit (algebraMap A K (cc j)) := fun j =>
    IsLocalization.map_units K (⟨cc j, hcc j⟩ : nonZeroDivisors A)
  have hunitG : ∀ j (m : Fin (mn j)), IsUnit (nnG j m) := fun j m =>
    Desingularization.FunctorialResolution.ValuativeIdealOverlaps.isUnit_of_mem_nonZeroDivisors (A := A) (hgen j m).2
  have hsp := hspan i i'
  set Ci := centerChart (K := K) cc (cc i) with hCi
  set Ci' := centerChart (K := K) cc (cc i') with hCi'
  set R := secondChart (K := K) cc nnG i l with hR
  set R' := secondChart (K := K) cc nnG i' l' with hR'
  have hRdef : R = _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A)
      (Ci : Set K) (Set.range (nnG i)) (nnG i l) := rfl
  have hR'def : R' = _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A)
      (Ci' : Set K) (Set.range (nnG i')) (nnG i' l') := rfl
  have hRic : ∀ z : K, IsIntegral R z → z ∈ R := by
    rw [hRdef]; exact blowupChart_integrallyClosed _ _ _
  have hCiR : ∀ x ∈ Ci, x ∈ R := fun x hx => by
    rw [hRdef]; exact generator_mem_blowupChart (Or.inl hx)
  have hCi'R' : ∀ x ∈ Ci', x ∈ R' := fun x hx => by
    rw [hR'def]; exact generator_mem_blowupChart (Or.inl hx)
  have hgR : ∀ m, nnG i m * Ring.inverse (nnG i l) ∈ R := fun m => by
    rw [hRdef]; exact generator_mem_blowupChart (Or.inr ⟨nnG i m, ⟨m, rfl⟩, rfl⟩)
  have hgR' : ∀ m, nnG i' m * Ring.inverse (nnG i' l') ∈ R' := fun m => by
    rw [hR'def]; exact generator_mem_blowupChart (Or.inr ⟨nnG i' m, ⟨m, rfl⟩, rfl⟩)
  have hCi_gen : ∀ j, algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i)) ∈ Ci := fun j => by
    rw [hCi, centerChart_eq_blowupChart']
    exact generator_mem_blowupChart (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
  have hCi'_le : ∀ Y : Subalgebra A K, (∀ z : K, IsIntegral Y z → z ∈ Y) →
      (∀ j, algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i')) ∈ Y) → Ci' ≤ Y := by
    intro Y hY hgenY
    rw [hCi', centerChart_eq_blowupChart']
    refine blowupChart_le hY (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, rfl⟩
      exact Y.algebraMap_mem a
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact hgenY j
  have hR'_le : ∀ Y : Subalgebra A K, (∀ z : K, IsIntegral Y z → z ∈ Y) → Ci' ≤ Y →
      (∀ m, nnG i' m * Ring.inverse (nnG i' l') ∈ Y) → R' ≤ Y := by
    intro Y hY hC hg
    rw [hR'def]
    refine blowupChart_le hY (Set.union_subset (fun x hx => hC hx) ?_)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact hg m
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap A K (cc i') * Ring.inverse (algebraMap A K (cc i)) := ⟨_, rfl⟩
  have htR : t ∈ R := hCiR t (by rw [ht]; exact hCi_gen i')
  have htu : IsUnit t := by rw [ht]; exact (hunitA i').mul (hunitA i).ringInverse
  have hinvt : Ring.inverse t = algebraMap A K (cc i) * Ring.inverse (algebraMap A K (cc i')) := by
    apply ring_inverse_eq_of_mul_eq_one' htu
    rw [ht]
    calc _ = (algebraMap A K (cc i') * Ring.inverse (algebraMap A K (cc i'))) *
          (algebraMap A K (cc i) * Ring.inverse (algebraMap A K (cc i))) := by ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ (hunitA i'), Ring.mul_inverse_cancel _ (hunitA i), one_mul]
  have hinvtCi' : Ring.inverse t ∈ Ci' := by
    rw [hinvt, hCi', centerChart_eq_blowupChart']
    exact generator_mem_blowupChart (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)
  have hRt_ic := localization_integrallyClosed hRic htR htu
  have hCi'_Rt : Ci' ≤ adjoinInverse R t := hCi'_le _ hRt_ic (fun j => by
    have e : algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i')) =
        (algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i))) * Ring.inverse t := by
      rw [hinvt]
      calc _ = algebraMap A K (cc j) * Ring.inverse (algebraMap A K (cc i')) *
            (algebraMap A K (cc i) * Ring.inverse (algebraMap A K (cc i))) := by
            rw [Ring.mul_inverse_cancel _ (hunitA i), mul_one]
        _ = _ := by ring
    rw [e]
    exact (adjoinInverse R t).mul_mem (mem_localization_of_mem (hCiR _ (hCi_gen j))) (inverse_mem_localization R t))
  have hD_Rt : Algebra.adjoin A ((Ci : Set K) ∪ Ci') ≤ adjoinInverse R t :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => mem_localization_of_mem (hCiR x hx)) (fun x hx => hCi'_Rt hx))
  have hg'g : nnG i' l' * Ring.inverse (nnG i l) ∈ adjoinInverse R t := by
    have hmem : nnG i' l' ∈ Submodule.span (Algebra.adjoin A ((Ci : Set K) ∪ Ci')) (Set.range (nnG i)) := by
      rw [hsp]; exact Submodule.subset_span ⟨l', rfl⟩
    exact mul_mem_of_mem_span hD_Rt (nnG i) _ (fun m => mem_localization_of_mem (hgR m)) hmem
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_localization htR htu hg'g
  obtain ⟨u', hu'⟩ : ∃ u', u' = t ^ N * (nnG i' l' * Ring.inverse (nnG i l)) := ⟨_, rfl⟩
  have hu'R : u' ∈ R := by rw [hu']; exact hN
  obtain ⟨h, hh⟩ : ∃ h, h = t * u' := ⟨_, rfl⟩
  have hhR : h ∈ R := by rw [hh]; exact R.mul_mem htR hu'R
  have hhu : IsUnit h := by
    rw [hh, hu']
    exact htu.mul ((htu.pow N).mul ((hunitG i' l').mul (hunitG i l).ringInverse))
  have hinvh : Ring.inverse h = Ring.inverse t ^ (N + 1) * (nnG i l * Ring.inverse (nnG i' l')) := by
    apply ring_inverse_eq_of_mul_eq_one' hhu
    rw [hh, hu']
    calc _ = (t * Ring.inverse t) ^ (N + 1) * (nnG i l * Ring.inverse (nnG i l)) *
          (nnG i' l' * Ring.inverse (nnG i' l')) := by ring
      _ = 1 := by
        rw [Ring.mul_inverse_cancel _ htu, Ring.mul_inverse_cancel _ (hunitG i l),
          Ring.mul_inverse_cancel _ (hunitG i' l'), one_pow, one_mul, one_mul]
  have hRE : ∀ x ∈ R, x ∈ Algebra.adjoin A ((R : Set K) ∪ R') := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hR'E : ∀ x ∈ R', x ∈ Algebra.adjoin A ((R : Set K) ∪ R') := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hDE : Algebra.adjoin A ((Ci : Set K) ∪ Ci') ≤ Algebra.adjoin A ((R : Set K) ∪ R') :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => hRE x (hCiR x hx)) (fun x hx => hR'E x (hCi'R' x hx)))
  have hgg' : nnG i l * Ring.inverse (nnG i' l') ∈ Algebra.adjoin A ((R : Set K) ∪ R') := by
    have hmem : nnG i l ∈ Submodule.span (Algebra.adjoin A ((Ci : Set K) ∪ Ci')) (Set.range (nnG i')) := by
      rw [← hsp]; exact Submodule.subset_span ⟨l, rfl⟩
    exact mul_mem_of_mem_span hDE (nnG i') _ (fun m => hR'E _ (hgR' m)) hmem
  have hle1 : adjoinInverse R h ≤ Algebra.adjoin A ((R : Set K) ∪ R') := by
    refine localization_le (fun x hx => hRE x hx) ?_
    rw [hinvh]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hR'E _ (hCi'R' _ hinvtCi')) _) hgg'
  have hRh_ic := localization_integrallyClosed hRic hhR hhu
  have hRt_Rh : adjoinInverse R t ≤ adjoinInverse R h := by
    refine localization_le (le_localization R h) ?_
    have e : Ring.inverse t = u' * Ring.inverse h := by
      apply ring_inverse_eq_of_mul_eq_one' htu
      rw [← mul_assoc, ← hh, Ring.mul_inverse_cancel _ hhu]
    rw [e]
    exact Subalgebra.mul_mem _ (mem_localization_of_mem hu'R) (inverse_mem_localization R h)
  have hgg'h : nnG i l * Ring.inverse (nnG i' l') ∈ adjoinInverse R h := by
    have e : nnG i l * Ring.inverse (nnG i' l') = t ^ (N + 1) * Ring.inverse h := by
      rw [hinvh]
      calc _ = (t * Ring.inverse t) ^ (N + 1) * (nnG i l * Ring.inverse (nnG i' l')) := by
            rw [Ring.mul_inverse_cancel _ htu, one_pow, one_mul]
        _ = _ := by ring
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mem_localization_of_mem htR) _) (inverse_mem_localization R h)
  have hR'_Rh : R' ≤ adjoinInverse R h := by
    refine hR'_le _ hRh_ic (hCi'_Rt.trans hRt_Rh) (fun m => ?_)
    have hmem : nnG i' m ∈ Submodule.span (Algebra.adjoin A ((Ci : Set K) ∪ Ci')) (Set.range (nnG i)) := by
      rw [hsp]; exact Submodule.subset_span ⟨m, rfl⟩
    refine mul_mem_of_mem_span (hD_Rt.trans hRt_Rh) (nnG i) (Ring.inverse (nnG i' l')) (fun k => ?_) hmem
    have e : nnG i k * Ring.inverse (nnG i' l') =
        (nnG i k * Ring.inverse (nnG i l)) * (nnG i l * Ring.inverse (nnG i' l')) := by
      calc _ = nnG i k * Ring.inverse (nnG i' l') * (nnG i l * Ring.inverse (nnG i l)) := by
            rw [Ring.mul_inverse_cancel _ (hunitG i l), mul_one]
        _ = _ := by ring
    rw [e]
    exact Subalgebra.mul_mem _ (mem_localization_of_mem (hgR k)) hgg'h
  have hle2 : Algebra.adjoin A ((R : Set K) ∪ R') ≤ adjoinInverse R h :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => le_localization R h hx) (fun x hx => hR'_Rh hx))
  exact ⟨h, hhR, hhu.mem_nonZeroDivisors, le_antisymm hle2 hle1⟩

end

end Desingularization.FunctorialResolution.ValuativeIdealOverlaps
