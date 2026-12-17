import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint

open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem isCenter_iff_isCenteredAt {P : UntiltPoint V k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) {R : Subalgebra k K} :
    IsCenter P R ↔ w.IsCentredAt R := by
  unfold IsCenter LocalSeminorm.IsCentredAt
  rw [h.1]
  simp only [h.2]

theorem untiltIdealNorm_eq_idealNorm {P : UntiltPoint V k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) (W : PointSpace k K) (J : IdealSheaf k K) :
    untiltIdealNorm W J P = idealNorm W J w := by
  unfold untiltIdealNorm idealNorm
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, isCenter_iff_isCenteredAt h, h.2]

theorem mem_untiltTube_of_mem_boundaryTube {j : ℕ} {F : EquivariantBoundaryVariety k K j} {A : PointSpace k K} {P : UntiltPoint V k K t} {w : LocalSeminorm k K}
    (h : P.LiesOver w) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F A) : P ∈ untiltTube (V := V) (t := t) F A := by
  obtain ⟨⟨h1, h2, R, hR, hc⟩, h3⟩ := hw
  exact ⟨h.1 ▸ h1, h.1 ▸ h2, ⟨R, hR, (isCenter_iff_isCenteredAt h).2 hc⟩, (untiltIdealNorm_eq_idealNorm h _ _).trans_lt h3⟩

theorem mem_boundaryTube_of_mem_untiltTube {j : ℕ} {F : EquivariantBoundaryVariety k K j} {A : PointSpace k K} {P : UntiltPoint V k K t} {w : LocalSeminorm k K}
    (h : P.LiesOver w) (hP : P ∈ untiltTube (V := V) (t := t) F A) : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F A := by
  obtain ⟨h1, h2, ⟨R, hR, hc⟩, h3⟩ := hP
  exact ⟨⟨h.1 ▸ h1, h.1 ▸ h2, R, hR, (isCenter_iff_isCenteredAt h).1 hc⟩, (untiltIdealNorm_eq_idealNorm h _ _).symm.trans_lt h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
