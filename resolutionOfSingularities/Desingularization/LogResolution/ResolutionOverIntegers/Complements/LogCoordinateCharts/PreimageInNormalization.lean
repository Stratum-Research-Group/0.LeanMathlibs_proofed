import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackBoundaryTorusCoord
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorResidueCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable {Λ : Type u} [CommRing Λ]

section
variable {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M] {η : Subalgebra Λ L} (ρ : η →ₐ[Λ] M)

def preimage (R : Subalgebra Λ M) : Subalgebra Λ L := (R.comap ρ).map η.val

theorem mem_preimage {R : Subalgebra Λ M} {z : L} : z ∈ preimage ρ R ↔ ∃ hz : z ∈ η, ρ ⟨z, hz⟩ ∈ R := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, h, rfl⟩

theorem preimage_le (R : Subalgebra Λ M) : preimage ρ R ≤ η := fun z hz => ((mem_preimage ρ).1 hz).1

theorem apply_inv {z : L} (hz : z ∈ η) (hz' : z⁻¹ ∈ η) (hne : z ≠ 0) : ρ ⟨z⁻¹, hz'⟩ = (ρ ⟨z, hz⟩)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  have h : (⟨z, hz⟩ : η) * ⟨z⁻¹, hz'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hne)
  rw [h, map_one]

variable (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
include hker

theorem isUnitIn_preimage {R : Subalgebra Λ M} {z : L} (hz : z ∈ η) (h : IsUnitIn R (ρ ⟨z, hz⟩)) : IsUnitIn (preimage ρ R) z := by
  have hzu : IsUnitIn η z := by
    by_contra hn
    exact h.2.1 ((hker _).2 hn)
  refine ⟨(mem_preimage ρ).2 ⟨hz, h.1⟩, hzu.2.1, (mem_preimage ρ).2 ⟨hzu.2.2, ?_⟩⟩
  rw [apply_inv ρ hz hzu.2.2 hzu.2.1]
  exact h.2.2

theorem isLocalSubalgebra_preimage {R : Subalgebra Λ M} (hR : IsLocalSubalgebra R) : IsLocalSubalgebra (preimage ρ R) := by
  intro z hz
  obtain ⟨hz1, hzR⟩ := (mem_preimage ρ).1 hz
  have h1 : (1 - z) ∈ η := η.sub_mem η.one_mem hz1
  have e : ρ ⟨1 - z, h1⟩ = 1 - ρ ⟨z, hz1⟩ := by
    rw [show (⟨1 - z, h1⟩ : η) = 1 - ⟨z, hz1⟩ from rfl, map_sub, map_one]
  rcases hR _ hzR with h | h
  · left
    exact isUnitIn_preimage ρ hker hz1 h
  · right
    rw [← e] at h
    exact isUnitIn_preimage ρ hker h1 h

end

theorem exists_mem_spec_lying_under [IsDomain Λ] [IsNoetherianRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field M]
    [Algebra Λ M] {η : Subalgebra Λ L} (ρ : η →ₐ[Λ] M) (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
    {A : Subalgebra Λ L} (hAη : A ≤ η) {R : Subalgebra Λ M} (hR : IsLocalSubalgebra R)
    (hAR : ∀ x : η, (x : L) ∈ A → ρ x ∈ R) :
    ∃ RA ∈ spec A, RA ≤ η ∧ ∀ x : η, (x : L) ∈ RA → ρ x ∈ R ∧ (IsUnitIn R (ρ x) → IsUnitIn RA (x : L)) := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  have hL := isLocalSubalgebra_preimage ρ hker hR
  have hAP : A ≤ preimage ρ R := fun z hz => (mem_preimage ρ).2 ⟨hAη hz, hAR ⟨z, hAη hz⟩ hz⟩
  obtain ⟨RA, ⟨hRA, hdom⟩, -⟩ := hb.centre hL hAP
  refine ⟨RA, hRA, hdom.1.trans (preimage_le ρ R), fun x hx => ⟨((mem_preimage ρ).1 (hdom.1 hx)).2, fun hu => ?_⟩⟩
  by_contra hn
  have h2 := hdom.2 ⟨hx, hn⟩
  exact h2.2 (isUnitIn_preimage ρ hker x.2 hu)

theorem isLocalSubalgebra_and_map_le_of_mem_spec_normalization [IsDomain Λ] [IsNoetherianRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M]
    [Algebra Λ M] [FaithfulSMul Λ M] {η : Subalgebra Λ L} (ρ : η →ₐ[Λ] M) {A : Subalgebra Λ L}
    {R : Subalgebra Λ M} (hR : R ∈ spec (normalization ((A.comap η.val).map ρ))) :
    IsLocalSubalgebra R ∧ ∀ x : η, (x : L) ∈ A → ρ x ∈ R := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨hL, hloc⟩ := hb.spec_iff.1 hR
  refine ⟨hL, fun x hx => hloc.1 ?_⟩
  apply Algebra.subset_adjoin
  show IsIntegral _ _
  exact isIntegral_algebraMap (R := (A.comap η.val).map ρ) (x := ⟨ρ x, x, hx, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
