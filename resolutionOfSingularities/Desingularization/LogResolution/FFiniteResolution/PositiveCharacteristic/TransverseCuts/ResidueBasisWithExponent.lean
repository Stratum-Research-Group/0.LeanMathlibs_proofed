import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictResidue
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsResidueBasisWithExponent {L : Type u} [Field L] [Algebra k L] (p : ℕ) (R : Subalgebra k L) {d : ℕ} (W : Fin d → L) : Prop :=
  (∀ i, W i ∈ R) ∧
  (∀ f ∈ R, ∃ c : (Fin d → Fin p) → L, (∀ β, c β ∈ R) ∧
      f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p ∈ nonUnitsIn R) ∧
  (∀ c : (Fin d → Fin p) → L, (∀ β, c β ∈ R) →
      ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p ∈ nonUnitsIn R → ∀ β, c β ∈ nonUnitsIn R)

theorem isResiduePBasisLift_iff_isResidueBasisWithExponent {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {d : ℕ} {W : Fin d → L} :
    IsResiduePBasisLift R W ↔ IsResidueBasisWithExponent (ringExpChar L) R W := Iff.rfl

variable {B ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem restrictResidue_sum_prod_pow_mul_pow (h : B ≤ ξ) {p d : ℕ} (W : Fin d → B) (g : (Fin d → Fin p) → B) :
    restrictResidue ρ h (∑ β, (∏ i, W i ^ (β i : ℕ)) * g β ^ p) =
      ∑ β, (∏ i, restrictResidue ρ h (W i) ^ (β i : ℕ)) * restrictResidue ρ h (g β) ^ p := by
  simp only [map_sum, map_mul, map_prod, map_pow]

theorem coe_sum_prod_pow_mul_pow {p d : ℕ} (W : Fin d → B) (g : (Fin d → Fin p) → B) :
    ((∑ β, (∏ i, W i ^ (β i : ℕ)) * g β ^ p : B) : K) = ∑ β, (∏ i, (W i : K) ^ (β i : ℕ)) * (g β : K) ^ p := by
  show B.val _ = _
  simp only [map_sum, map_mul, map_prod, map_pow]
  rfl

theorem isResidueBasisWithExponent_residueImage (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {p d : ℕ} (W : Fin d → B)
    (hres : IsResidueBasisWithExponent p B (fun i => (W i : K))) : IsResidueBasisWithExponent p (residueImage ρ B) (fun i => restrictResidue ρ h (W i)) := by
  classical
  refine ⟨fun i => restrictResidue_mem_residueImage h _, fun z hz => ?_, fun c hc hs β => ?_⟩
  · obtain ⟨b, rfl⟩ := (mem_residueImage_iff h).1 hz
    obtain ⟨c, hcB, hc⟩ := hres.2.1 b b.2
    let g : (Fin d → Fin p) → B := fun β => ⟨c β, hcB β⟩
    refine ⟨fun β => restrictResidue ρ h (g β), fun β => restrictResidue_mem_residueImage h _, ?_⟩
    have e : restrictResidue ρ h (b - ∑ β, (∏ i, W i ^ (β i : ℕ)) * g β ^ p) =
        restrictResidue ρ h b - ∑ β, (∏ i, restrictResidue ρ h (W i) ^ (β i : ℕ)) * restrictResidue ρ h (g β) ^ p := by
      rw [map_sub, restrictResidue_sum_prod_pow_mul_pow]
    rw [← e]
    apply restrictResidue_mem_nonUnitsIn hB hρ h
    rw [Subalgebra.coe_sub, coe_sum_prod_pow_mul_pow]
    exact hc
  · choose g hg using fun β => (mem_residueImage_iff h).1 (hc β)
    have e : ∑ β, (∏ i, restrictResidue ρ h (W i) ^ (β i : ℕ)) * c β ^ p =
        restrictResidue ρ h (∑ β, (∏ i, W i ^ (β i : ℕ)) * g β ^ p) := by
      rw [restrictResidue_sum_prod_pow_mul_pow]; simp only [hg]
    rw [e] at hs
    have h1 := mem_nonUnitsIn_of_restrictResidue_mem hρ h _ hs
    rw [coe_sum_prod_pow_mul_pow] at h1
    have h2 := hres.2.2 (fun β => (g β : K)) (fun β => (g β).2) h1 β
    rw [← hg β]
    exact restrictResidue_mem_nonUnitsIn hB hρ h _ h2

theorem isResidueBasisWithExponent_of_residueImage (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {p d : ℕ} (W : Fin d → B)
    (hres : IsResidueBasisWithExponent p (residueImage ρ B) (fun i => restrictResidue ρ h (W i))) : IsResidueBasisWithExponent p B (fun i => (W i : K)) := by
  classical
  refine ⟨fun i => (W i).2, fun f hf => ?_, fun c hc hs β => ?_⟩
  · obtain ⟨c', hc'B, hc'⟩ := hres.2.1 (restrictResidue ρ h ⟨f, hf⟩) (restrictResidue_mem_residueImage h _)
    choose g hg using fun β => (mem_residueImage_iff h).1 (hc'B β)
    refine ⟨fun β => (g β : K), fun β => (g β).2, ?_⟩
    have e : restrictResidue ρ h (⟨f, hf⟩ - ∑ β, (∏ i, W i ^ (β i : ℕ)) * g β ^ p) =
        restrictResidue ρ h ⟨f, hf⟩ - ∑ β, (∏ i, restrictResidue ρ h (W i) ^ (β i : ℕ)) * c' β ^ p := by
      rw [map_sub, restrictResidue_sum_prod_pow_mul_pow]; simp only [hg]
    have h1 := mem_nonUnitsIn_of_restrictResidue_mem hρ h _ (by rw [e]; exact hc')
    rwa [Subalgebra.coe_sub, coe_sum_prod_pow_mul_pow] at h1
  · let g : (Fin d → Fin p) → B := fun β => ⟨c β, hc β⟩
    have h1 : restrictResidue ρ h (∑ β, (∏ i, W i ^ (β i : ℕ)) * g β ^ p) ∈ nonUnitsIn (residueImage ρ B) := by
      apply restrictResidue_mem_nonUnitsIn hB hρ h
      rw [coe_sum_prod_pow_mul_pow]; exact hs
    rw [restrictResidue_sum_prod_pow_mul_pow] at h1
    have h2 := hres.2.2 (fun β => restrictResidue ρ h (g β)) (fun β => restrictResidue_mem_residueImage h _) h1 β
    exact mem_nonUnitsIn_of_restrictResidue_mem hρ h (g β) h2

theorem isResiduePBasisLift_residueImage (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {d : ℕ} (W : Fin d → B)
    (hres : IsResiduePBasisLift B (fun i => (W i : K))) : IsResiduePBasisLift (residueImage ρ B) (fun i => restrictResidue ρ h (W i)) := by
  rw [isResiduePBasisLift_iff_isResidueBasisWithExponent, Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', ← Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  exact isResidueBasisWithExponent_residueImage hB hρ h W hres

theorem isResiduePBasisLift_of_residueImage (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {d : ℕ} (W : Fin d → B)
    (hres : IsResiduePBasisLift (residueImage ρ B) (fun i => restrictResidue ρ h (W i))) : IsResiduePBasisLift B (fun i => (W i : K)) := by
  rw [isResiduePBasisLift_iff_isResidueBasisWithExponent, Desingularization.LogResolution.ringExpChar_eq_of_algebra k K, ← Desingularization.LogResolution.ringExpChar_eq_of_algebra k K']
  exact isResidueBasisWithExponent_of_residueImage hB hρ h W hres
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
