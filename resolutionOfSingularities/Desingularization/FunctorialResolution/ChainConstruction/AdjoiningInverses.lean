import Desingularization.FunctorialResolution.ChainConstruction.Definitions
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def IsIntegrallyClosedSubalgebra (R : Subalgebra A K) : Prop := ∀ x : K, IsIntegral R x → x ∈ R

theorem isIntegral_of_le {R R' : Subalgebra A K} (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x := by
  letI : Algebra R R' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower R R' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegrallyClosedSubalgebra_integralClosure (T : Subalgebra A K) : IsIntegrallyClosedSubalgebra ((integralClosure T K).restrictScalars A) := by
  intro x hx
  have hx' : IsIntegral (integralClosure T K) x := hx
  let C := integralClosure T K
  letI aRC : Algebra T C := C.algebra
  letI aCG : Algebra C K := C.toAlgebra
  letI aRG : Algebra T K := T.toAlgebra
  letI : @IsScalarTower T C K aRC.toSMul aCG.toSMul aRG.toSMul :=
    @IsScalarTower.of_algebraMap_eq T C K T.toCommSemiring C.toCommSemiring inferInstance
      aRC aCG aRG (fun _ => rfl)
  exact isIntegral_trans (R := T) (A := C) x hx'

theorem isIntegrallyClosedSubalgebra_normalizedBlowupSubalgebra (X G : Set K) (g : K) : IsIntegrallyClosedSubalgebra (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) X G g) := by
  rw [normalizedBlowupSubalgebra.eq_1]
  exact isIntegrallyClosedSubalgebra_integralClosure _

theorem le_adjoinInverse (R : Subalgebra A K) (t : K) : R ≤ adjoinInverse R t := by
  rw [adjoinInverse.eq_1]
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem inverse_mem_adjoinInverse (R : Subalgebra A K) (t : K) : Ring.inverse t ∈ adjoinInverse R t := by
  rw [adjoinInverse.eq_1]
  exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))

theorem exists_mul_pow_mem_of_mem_adjoinInverse (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t) {z : K} (hz : z ∈ adjoinInverse R t) :
    ∃ n : ℕ, z * t ^ n ∈ R := by
  rw [adjoinInverse.eq_1] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by rw [pow_one, Ring.inverse_mul_cancel _ hu]; exact R.one_mem⟩
  | algebraMap r => exact ⟨0, by simpa using R.algebraMap_mem r⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨n, hn⟩ := ihy
    refine ⟨m + n, ?_⟩
    have e : (x + y) * t ^ (m + n) = x * t ^ m * t ^ n + y * t ^ n * t ^ m := by ring
    rw [e]
    exact R.add_mem (R.mul_mem hm (R.pow_mem ht n)) (R.mul_mem hn (R.pow_mem ht m))
  | mul x y _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨n, hn⟩ := ihy
    refine ⟨m + n, ?_⟩
    have e : (x * y) * t ^ (m + n) = (x * t ^ m) * (y * t ^ n) := by ring
    rw [e]
    exact R.mul_mem hm hn

theorem mem_adjoinInverse_iff (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t) (z : K) :
    z ∈ adjoinInverse R t ↔ ∃ n : ℕ, z * t ^ n ∈ R := by
  refine ⟨exists_mul_pow_mem_of_mem_adjoinInverse R ht hu, ?_⟩
  rintro ⟨n, hn⟩
  have e : z = z * t ^ n * Ring.inverse t ^ n := by
    rw [mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ hu, one_pow, mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ (le_adjoinInverse R t hn)
    (Subalgebra.pow_mem _ (inverse_mem_adjoinInverse R t) n)

theorem adjoinInverse_isLocalization (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t) :
    letI : Algebra R (adjoinInverse R t) := (Subalgebra.inclusion (le_adjoinInverse R t)).toRingHom.toAlgebra
    IsLocalization (Submonoid.powers (⟨t, ht⟩ : R)) (adjoinInverse R t) := by
  letI : Algebra R (adjoinInverse R t) := (Subalgebra.inclusion (le_adjoinInverse R t)).toRingHom.toAlgebra
  have hmap : ∀ r : R, ((algebraMap R (adjoinInverse R t) r : adjoinInverse R t) : K) = (r : K) := fun _ => rfl
  have hunit : IsUnit (algebraMap R (adjoinInverse R t) ⟨t, ht⟩) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨Ring.inverse t, inverse_mem_adjoinInverse R t⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hmap, Subalgebra.coe_one]
    exact Ring.mul_inverse_cancel _ hu
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, k, rfl⟩
    simpa only [map_pow] using hunit.pow k
  · intro z
    obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_mem_adjoinInverse R ht hu z.2
    refine ⟨(⟨(z : K) * t ^ n, hn⟩, ⟨⟨t, ht⟩ ^ n, n, rfl⟩), ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hmap, SubmonoidClass.coe_pow]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := by
      have := congrArg (fun w : adjoinInverse R t => (w : K)) hxy
      simpa only [hmap] using this
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext this

theorem isIntegrallyClosedSubalgebra_adjoinInverse {R : Subalgebra A K} (hR : IsIntegrallyClosedSubalgebra R) {t : K} (ht : t ∈ R) (hu : IsUnit t) : IsIntegrallyClosedSubalgebra (adjoinInverse R t) := by
  intro x hx
  letI : Algebra R (adjoinInverse R t) := (Subalgebra.inclusion (le_adjoinInverse R t)).toRingHom.toAlgebra
  haveI : IsLocalization (Submonoid.powers (⟨t, ht⟩ : R)) (adjoinInverse R t) := adjoinInverse_isLocalization R ht hu
  haveI : IsScalarTower R (adjoinInverse R t) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, k, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨t, ht⟩ : R)) x hx
  have hmem : ((⟨t, ht⟩ : R) ^ k : R) • x ∈ R := hR _ hm
  rw [mem_adjoinInverse_iff R ht hu]
  refine ⟨k, ?_⟩
  rw [Subalgebra.smul_def, SubmonoidClass.coe_pow] at hmem
  rw [mul_comm]
  exact hmem

end Desingularization.FunctorialResolution.ChainConstruction
