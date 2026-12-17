import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace StableIdealsRestrict
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residue_mem_residueImage {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {x : ξ} (hx : (x : K) ∈ R) :
    ρ x ∈ residueImage ρ R := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

def preimageSubmodule {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R' : Subalgebra k K'} (hRξ : R ≤ ξ) (hR' : residueImage ρ R ≤ R')
    (N : Submodule R' K') : Submodule R K where
  carrier := {x | ∃ hx : x ∈ ξ, ρ ⟨x, hx⟩ ∈ N}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨ξ.add_mem ha hb, ?_⟩
    have : (⟨a + b, ξ.add_mem ha hb⟩ : ξ) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact N.add_mem ha' hb'
  zero_mem' := ⟨ξ.zero_mem, by
    have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
    rw [this, map_zero]; exact N.zero_mem⟩
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    have hr : (r : K) ∈ ξ := hRξ r.2
    have hm : (r : K) * a ∈ ξ := ξ.mul_mem hr ha
    show ∃ hx : (r : K) * a ∈ ξ, ρ ⟨(r : K) * a, hx⟩ ∈ N
    refine ⟨hm, ?_⟩
    have : (⟨(r : K) * a, hm⟩ : ξ) = ⟨r, hr⟩ * ⟨a, ha⟩ := rfl
    rw [this, map_mul]
    have hrR : ρ ⟨r, hr⟩ ∈ R' := hR' (residue_mem_residueImage ρ r.2)
    exact N.smul_mem (⟨_, hrR⟩ : R') ha'

theorem one_le_preimageSubmodule {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R' : Subalgebra k K'} (hRξ : R ≤ ξ)
    (hR' : residueImage ρ R ≤ R') : (1 : Submodule R K) ≤ preimageSubmodule ρ hRξ hR' 1 := by
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
  have hy : (y : K) ∈ ξ := hRξ y.2
  refine ⟨hy, Submodule.mem_one.2 ⟨⟨ρ ⟨y, hy⟩, hR' (residue_mem_residueImage ρ y.2)⟩, rfl⟩⟩

theorem mul_le_preimageSubmodule {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R' : Subalgebra k K'} (hRξ : R ≤ ξ)
    (hR' : residueImage ρ R ≤ R') {M M' : Submodule R K} {N N' : Submodule R' K'} (h : M ≤ preimageSubmodule ρ hRξ hR' N)
    (h' : M' ≤ preimageSubmodule ρ hRξ hR' N') : M * M' ≤ preimageSubmodule ρ hRξ hR' (N * N') := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨ha1, ha2⟩ := h ha
  obtain ⟨hb1, hb2⟩ := h' hb
  refine ⟨ξ.mul_mem ha1 hb1, ?_⟩
  have : (⟨a * b, ξ.mul_mem ha1 hb1⟩ : ξ) = ⟨a, ha1⟩ * ⟨b, hb1⟩ := rfl
  rw [this, map_mul]
  exact Submodule.mul_mem_mul ha2 hb2

theorem pow_le_preimageSubmodule {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R' : Subalgebra k K'} (hRξ : R ≤ ξ)
    (hR' : residueImage ρ R ≤ R') {M : Submodule R K} {N : Submodule R' K'} (h : M ≤ preimageSubmodule ρ hRξ hR' N) :
    ∀ n : ℕ, M ^ n ≤ preimageSubmodule ρ hRξ hR' (N ^ n)
  | 0 => by simpa using one_le_preimageSubmodule ρ hRξ hR'
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_preimageSubmodule ρ hRξ hR' (pow_le_preimageSubmodule ρ hRξ hR' h n) h

theorem span_le_preimageSubmodule {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R' : Subalgebra k K'} (hRξ : R ≤ ξ)
    (hR' : residueImage ρ R ≤ R') {I : Set K} (hI : I ⊆ R) :
    Submodule.span R I ≤ preimageSubmodule ρ hRξ hR' (Submodule.span R' (residueImageSet ρ I)) :=
  Submodule.span_le.2 fun x hx => ⟨hRξ (hI hx), Submodule.subset_span ⟨⟨x, hRξ (hI hx)⟩, hx, rfl⟩⟩

theorem residue_mem_integralClosureIdeal {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R' : Subalgebra k K'} (hRξ : R ≤ ξ)
    (hR' : residueImage ρ R ≤ R') {I : Set K} (hI : I ⊆ R) {g : K} (hg : g ∈ ξ) (hgi : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) :
    ρ ⟨g, hg⟩ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (residueImageSet ρ I) := by
  obtain ⟨n, c, hn, hc, heq⟩ := hgi
  have hC : ∀ i, ∃ hx : c i ∈ ξ, ρ ⟨c i, hx⟩ ∈ (Submodule.span R' (residueImageSet ρ I)) ^ i := fun i =>
    pow_le_preimageSubmodule ρ hRξ hR' (span_le_preimageSubmodule ρ hRξ hR' hI) i (hc i)
  choose hcξ hcρ using hC
  refine ⟨n, fun i => ρ ⟨c i, hcξ i⟩, hn, hcρ, ?_⟩
  have h0 : ((⟨g, hg⟩ : ξ) ^ n + ∑ i ∈ Finset.range n, (⟨c (n - i), hcξ (n - i)⟩ : ξ) * ⟨g, hg⟩ ^ i) = 0 := by
    apply Subtype.ext
    push_cast
    exact heq
  have := congrArg ρ h0
  rw [map_add, map_pow, map_sum, map_zero] at this
  simp only [map_mul, map_pow] at this
  exact this

theorem zero_mem_integralClosureIdeal (R : Subalgebra k K) (I : Set K) : (0 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I :=
  ⟨1, fun _ => 0, one_pos, fun _ => Submodule.zero_mem _, by simp⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {I S : Set K} (hS : S ⊆ radicalIn R I) : spanIn R S ⊆ radicalIn R I := by
  let 𝔞 : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have key : ∀ x, x ∈ radicalIn R I ↔ ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ 𝔞.radical := by
    intro x
    constructor
    · rintro ⟨hx, n, hn⟩
      exact ⟨hx, n, by
        show Algebra.linearMap R K (⟨x, hx⟩ ^ n) ∈ Submodule.span R I
        simpa [spanIn] using hn⟩
    · rintro ⟨hx, n, hn⟩
      refine ⟨hx, n, ?_⟩
      have : Algebra.linearMap R K (⟨x, hx⟩ ^ n) ∈ Submodule.span R I := hn
      simpa [spanIn] using this
  intro y hy
  change y ∈ Submodule.span R S at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨R.zero_mem, 1, by simp [spanIn]⟩
  | add x y _ _ hx hy =>
    rw [key] at hx hy ⊢
    obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨R.add_mem hx hy, 𝔞.radical.add_mem hx' hy'⟩
  | smul a x _ hx =>
    rw [key] at hx ⊢
    obtain ⟨hx, hx'⟩ := hx
    exact ⟨R.mul_mem a.2 hx, 𝔞.radical.mul_mem_left a hx'⟩

end
end StableIdealsRestrict
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
