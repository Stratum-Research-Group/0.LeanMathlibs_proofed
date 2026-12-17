import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSpherePointOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem mem_spanIn_singleton_iff {R : Subalgebra Λ K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem add_mem_radicalIn {R : Subalgebra Λ K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radicalIn R {m}) (hy : y ∈ radicalIn R {m}) :
    x + y ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radicalIn {R : Subalgebra Λ K} {m x : K} (r : R) (hx : x ∈ radicalIn R {m}) : (r : K) * x ∈ radicalIn R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 ha
  refine mem_spanIn_singleton_iff.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]; push_cast; ring

theorem spanIn_subset_radicalIn {R : Subalgebra Λ K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radicalIn R {m}) :
    spanIn R S ⊆ radicalIn R {m} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radicalIn hm ha hb
  | smul r a _ ha => exact mul_mem_radicalIn r ha

theorem radicalIn_mono {R R' : Subalgebra Λ K} (h : R ≤ R') {m x : K} (hx : x ∈ radicalIn R {m}) : x ∈ radicalIn R' {m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  exact ⟨h hxR, n, NormSphereGermAxioms.spanIn_subset_spanIn_of_le h (fun y hy => Submodule.subset_span hy) hn⟩

theorem isIntegral_mono {C C' : Subalgebra Λ K} (h : C ≤ C') {x : K} (hx : IsIntegral C x) : IsIntegral C' x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

variable [FaithfulSMul Λ K]

theorem mem_of_isIntegral_of_isNormalVariety {W : PointSpace Λ K} (hW : IsNormalVariety W) {R : Subalgebra Λ K} (hR : R ∈ W) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  obtain ⟨⟨S, -, -, hch, hWS⟩, -⟩ := hW
  rw [hWS] at hR
  simp only [mem_iUnion] at hR
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral hp (hch A hA).2.2

theorem normalization_le {C R : Subalgebra Λ K} (h : C ≤ R) (hN : ∀ x : K, IsIntegral R x → x ∈ R) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C ≤ R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hN x (isIntegral_mono h hx)

theorem le_normalization (C : Subalgebra Λ K) : C ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C := fun x hx =>
  (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_normalization_iff).2 (isIntegral_algebraMap (R := C) (x := ⟨x, hx⟩))

theorem toFun_eq_one_iff_isUnitIn {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hc : w.IsCentredAt R) {f : K} (hf : f ∈ R) :
    w.v f = 1 ↔ IsUnitIn R f := by
  have h1 := (hc.2 f hf).1
  have h2 := (hc.2 f hf).2
  constructor
  · intro h; by_contra hu; have := h2.2 hu; linarith
  · intro hu; by_contra hne; exact (h2.1 (lt_of_le_of_ne h1 hne)) hu

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization
