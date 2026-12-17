import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChartNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.BoundaryEquation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals

theorem unitMonomial_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem unitMonomial_nsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) :
    unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => unfold unitMonomial; simp
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => hS hy) R.zero_mem
    (fun _ _ _ _ hx hy => R.add_mem hx hy) (fun a x _ hx => ?_) hx
  rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

theorem boundaryIdealWithDivisors_subset {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K}
    (hπ : π R ⊆ R) : boundaryIdealWithDivisors π D R ⊆ R := by
  refine spanIn_subset ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (hπ ha) hb.1

theorem unitMonomial_mem_of_mem_spec [FaithfulSMul k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A) {q : Fin r → ℤ}
    (hq : q ∈ Q) : unitMonomial e q ∈ R := by
  obtain ⟨P, -, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (P : Ideal A) : A ≤ localizationAt A P :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  have hy0 : y ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hy h.2.2

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

def kernelFace {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (φ : (Fin r → ℤ) →+ ℤ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {q | q ∈ Q ∧ φ q = 0}
  zero_mem' := ⟨Q.zero_mem, map_zero φ⟩
  add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩

theorem mem_kernelFace {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {φ : (Fin r → ℤ) →+ ℤ} {q : Fin r → ℤ} :
    q ∈ kernelFace Q φ ↔ q ∈ Q ∧ φ q = 0 := Iff.rfl

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e (0 : Fin r → ℤ) = 1 := by simp [unitMonomial]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by
  unfold unitMonomial; exact Units.ne_zero _

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : unitMonomial e (Pi.single j 1) = (e j : K) := by
  classical
  unfold unitMonomial
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ j) h

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {r : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (G : AddSubmonoid (Fin r → ℤ))

abbrev faceIdeal (R : Subalgebra k K) : Ideal R := Ideal.span {x : R | ∃ a ∈ Q, a ∉ G ∧ (x : K) = unitMonomial e a}

variable {Q e G} {R : Subalgebra k K}

theorem not_isUnitIn_localizationAt_faceIdeal (hP : (faceIdeal Q e G R).IsPrime) (hmemR : ∀ a ∈ Q, unitMonomial e a ∈ R) {a : Fin r → ℤ} (ha : a ∈ Q)
    (haG : a ∉ G) : ¬ IsUnitIn (localizationAt R (faceIdeal Q e G R)) (unitMonomial e a) := by
  change ¬ IsUnitIn (localizationAt R (faceIdeal Q e G R)) ((⟨unitMonomial e a, hmemR a ha⟩ : R) : K)
  rw [AwayLocalization.isUnitIn_localizationAt_iff hP]
  exact fun h => h (Ideal.subset_span ⟨a, ha, haG, rfl⟩)

theorem isUnitIn_localizationAt_faceIdeal (hP : (faceIdeal Q e G R).IsPrime) (hmemR : ∀ a ∈ Q, unitMonomial e a ∈ R) (hGQ : G ≤ Q)
    (hG : ∀ a (ha : a ∈ G), (⟨unitMonomial e a, hmemR a (hGQ ha)⟩ : R) ∉ faceIdeal Q e G R) {a : Fin r → ℤ} (ha : a ∈ G) :
    IsUnitIn (localizationAt R (faceIdeal Q e G R)) (unitMonomial e a) := by
  change IsUnitIn (localizationAt R (faceIdeal Q e G R)) ((⟨unitMonomial e a, hmemR a (hGQ ha)⟩ : R) : K)
  rw [AwayLocalization.isUnitIn_localizationAt_iff hP]
  exact hG a ha

theorem le_localizationAt_faceIdeal (hmemR : ∀ a ∈ Q, unitMonomial e a ∈ R) {R' : Subalgebra k K} (hR' : R' ∈ spec R)
    (hnon : ∀ a ∈ Q, a ∉ G → ¬ IsUnitIn R' (unitMonomial e a)) : R' ≤ localizationAt R (faceIdeal Q e G R) := by
  obtain ⟨P', hP', rfl⟩ := hR'
  apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.localizationAt_le_localizationAt
  rw [Ideal.span_le]
  rintro x ⟨a, ha, haF, hx⟩
  have hx' : x = ⟨unitMonomial e a, hmemR a ha⟩ := Subtype.ext hx
  have := hnon a ha haF
  rw [hx']
  by_contra hn
  exact this ((AwayLocalization.isUnitIn_localizationAt_iff hP' _).2 hn)

theorem nonUnitsIn_localizationAt_faceIdeal_subset_spanIn (hP : (faceIdeal Q e G R).IsPrime) {τ : K}
    (hgen : ∀ a ∈ Q, a ∉ G → unitMonomial e a ∈ spanIn (localizationAt R (faceIdeal Q e G R)) {τ}) {y : K}
    (hy : y ∈ nonUnitsIn (localizationAt R (faceIdeal Q e G R))) : y ∈ spanIn (localizationAt R (faceIdeal Q e G R)) {τ} := by
  set η := localizationAt R (faceIdeal Q e G R) with hη
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP).1 hy.1
  have haP : a ∈ faceIdeal Q e G R := by
    by_contra ha
    apply hy.2
    rw [div_eq_mul_inv]
    exact isUnitIn_mul (isUnitIn_localizationAt ha) (isUnitIn_inv (isUnitIn_localizationAt hb))
  have key : ∀ z : R, z ∈ faceIdeal Q e G R → ∃ g ∈ η, (z : K) = g * τ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, hcG, hxc⟩ := hx
      rw [hxc]; exact mem_spanIn_singleton.1 (hgen c hc hcG)
    | zero => exact ⟨0, η.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g₁, hg₁, e₁⟩ := hx
      obtain ⟨g₂, hg₂, e₂⟩ := hy
      exact ⟨g₁ + g₂, η.add_mem hg₁ hg₂, by rw [Subalgebra.coe_add, e₁, e₂]; ring⟩
    | smul c x _ hx =>
      obtain ⟨g, hg, e₁⟩ := hx
      refine ⟨c * g, η.mul_mem (le_localizationAt R _ c.2) hg, ?_⟩
      rw [smul_eq_mul, Subalgebra.coe_mul, e₁]; ring
  obtain ⟨g, hg, hag⟩ := key a haP
  refine mem_spanIn_singleton.2 ⟨g * (b : K)⁻¹, η.mul_mem hg (isUnitIn_localizationAt hb).2.2, ?_⟩
  rw [hag, div_eq_mul_inv]; ring

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals
