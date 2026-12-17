import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DominatingUpperBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryConnectedness
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryConnectedAscends end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryConnectedAscends
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryConnectedAscends (Λ : Type u) [CommRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryConnectedAscends Λ := by
  intro K K' _ _ _ _ _ _ _ _ jj jj' F F' hon hT hπ hconn
  have hPsub : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR => ideal_subset_of_isCoherentIdeal F.var F.idl hR
  have hZiff : ∀ R' ∈ F'.X, ∀ R ∈ F.X, Dominates (comapBase R') R →
      ((1 : K') ∉ pullback F'.X F'.π R' ↔ (1 : K) ∉ pullback F.X F.π R) := by
    intro R' hR' R hR hd
    rw [hπ R' hR']
    constructor
    · intro h h1
      exact h (one_mem_pullToExtension hR hd h1)
    · intro h
      exact one_not_mem_pullToExtension F.var hR (isLocalSubalgebra_of_mem F'.var hR') hd (pullback_subset_nonUnitsIn hPsub h)
  intro A' B' hcov hdisj hA' hB'
  have notboth : ∀ R', R' ∈ A' → R' ∈ B' → False :=
    fun R' h1 h2 => Set.disjoint_left.1 hdisj h1 h2
  have same : ∀ {R1 R : Subalgebra Λ K} {R1' R' : Subalgebra Λ K'}, R1 ∈ F.X → R ∈ F.X → R1 ≤ R →
      (1 : K) ∉ pullback F.X F.π R → R1' ∈ F'.X → R' ∈ F'.X → Dominates (comapBase R1') R1 →
      Dominates (comapBase R') R → (1 : K') ∉ pullback F'.X F'.π R1' → (1 : K') ∉ pullback F'.X F'.π R' →
      (R1' ∈ A' ∧ R' ∈ A') ∨ (R1' ∈ B' ∧ R' ∈ B') := by
    intro R1 R R1' R' hR1 hR hle hRZ hR1' hR' hd1 hd hZ1 hZ
    obtain ⟨G, hG, hdG, h1G, hG'⟩ := exists_dominating_upper_bound_of_le F F' hT hR1 hR hle hR1' hR' hd1 hd
    have hGZ := (hZiff G hG R hR hdG).2 hRZ
    rcases hcov G hG hGZ with hGA | hGB
    · exact Or.inl ⟨hA' G hGA R1' hR1' hZ1 h1G, hA' G hGA R' hR' hZ hG'⟩
    · exact Or.inr ⟨hB' G hGB R1' hR1' hZ1 h1G, hB' G hGB R' hR' hZ hG'⟩
  let A : Set (Subalgebra Λ K) := {R | R ∈ F.X ∧ ∃ R' ∈ A', R' ∈ F'.X ∧
    (1 : K') ∉ pullback F'.X F'.π R' ∧ Dominates (comapBase R') R}
  let B : Set (Subalgebra Λ K) := {R | R ∈ F.X ∧ ∃ R' ∈ B', R' ∈ F'.X ∧
    (1 : K') ∉ pullback F'.X F'.π R' ∧ Dominates (comapBase R') R}
  have hres := hconn A B ?cov ?disj ?clA ?clB
  · rcases hres with h | h
    · left
      rw [Set.eq_empty_iff_forall_notMem]
      rintro R' ⟨hRA', hR', hZ'⟩
      obtain ⟨R, hR, hd⟩ := hon.1 R' hR'
      have hRZ := (hZiff R' hR' R hR hd).1 hZ'
      exact (Set.eq_empty_iff_forall_notMem.1 h) R ⟨⟨hR, R', hRA', hR', hZ', hd⟩, hR, hRZ⟩
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      rintro R' ⟨hRB', hR', hZ'⟩
      obtain ⟨R, hR, hd⟩ := hon.1 R' hR'
      have hRZ := (hZiff R' hR' R hR hd).1 hZ'
      exact (Set.eq_empty_iff_forall_notMem.1 h) R ⟨⟨hR, R', hRB', hR', hZ', hd⟩, hR, hRZ⟩
  case cov =>
    intro R hR hRZ
    obtain ⟨R', hR', hd⟩ := hon.2 R hR
    have hZ' := (hZiff R' hR' R hR hd).2 hRZ
    rcases hcov R' hR' hZ' with h | h
    · exact Or.inl ⟨hR, R', h, hR', hZ', hd⟩
    · exact Or.inr ⟨hR, R', h, hR', hZ', hd⟩
  case disj =>
    refine Set.disjoint_left.2 ?_
    rintro R ⟨hR, R1', h1A, hR1', hZ1, hd1⟩ ⟨-, R2', h2B, hR2', hZ2, hd2⟩
    have hRZ := (hZiff R1' hR1' R hR hd1).1 hZ1
    rcases same hR hR le_rfl hRZ hR1' hR2' hd1 hd2 hZ1 hZ2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact notboth R2' h h2B
    · exact notboth R1' h1A h
  case clA =>
    rintro R ⟨hR, R', hRA', hR', hZ', hd⟩ R1 hR1 hZ1 hle
    obtain ⟨R1', hR1', hd1⟩ := hon.2 R1 hR1
    have hZ1' := (hZiff R1' hR1' R1 hR1 hd1).2 hZ1
    have hRZ := (hZiff R' hR' R hR hd).1 hZ'
    rcases same hR1 hR hle hRZ hR1' hR' hd1 hd hZ1' hZ' with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨hR1, R1', h1, hR1', hZ1', hd1⟩
    · exact (notboth R' hRA' h2).elim
  case clB =>
    rintro R ⟨hR, R', hRB', hR', hZ', hd⟩ R1 hR1 hZ1 hle
    obtain ⟨R1', hR1', hd1⟩ := hon.2 R1 hR1
    have hZ1' := (hZiff R1' hR1' R1 hR1 hd1).2 hZ1
    have hRZ := (hZiff R' hR' R hR hd).1 hZ'
    rcases same hR1 hR hle hRZ hR1' hR' hd1 hd hZ1' hZ' with ⟨-, h1⟩ | ⟨h2, -⟩
    · exact (notboth R' h1 hRB').elim
    · exact ⟨hR1, R1', h2, hR1', hZ1', hd1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
