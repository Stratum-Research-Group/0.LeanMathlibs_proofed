import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearnessOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSeminorms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm
universe u

section
variable (k : Type u) [CommRing k]

theorem openMovesInOpenUnitBall_of_openMovesSameCenterMonomialNorm [IsLocalRing k] (hA : OpenMovesHaveSameCenterAndMonomialNorm k) (hG : ExistsBoundaryElementConstOnOpenMoves k) (hSch : SchwarzLemmaOnOpenMoves k)
    (hB : MemOpenUnitBallOfSncCenter k) : OpenMovesInOpenUnitBall k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hWB hAC hCy F₀ N? l X' hbase J U hJ hU hsnc P hPU hst Q hQ
  obtain ⟨hPR, h1, ⟨R, hRU, hc⟩, hlt⟩ := id hPU
  have hRn : R ∈ normalizedBlowup X'.F.X J := hU.1 hRU
  have hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X := ⟨hPR, h1, exists_isCenter_of_mem_normalizedBlowup hRn hc, hlt⟩
  have hA' := fun Q' hQ' => hA K K' p O V κ red eB mt sB t φB hWB hAC hCy F₀ N? l X' hbase X'.F.X J (Or.inl rfl) hJ P R hPX hRn
    hc hst Q' hQ'
  obtain ⟨h, hh, hhpos, -⟩ := hG K K' p O V κ red eB mt sB t φB hWB hAC hCy F₀ N? l X' hbase J P R hJ hPX hRn hc hst
  refine hB K K' p O V κ red eB mt sB t φB hWB hAC hCy F₀ N? l X' hbase J U hJ hU hsnc P Q R hPU hQ.2.1 hRU ⟨(hA' Q hQ).1,
    openMoveNearAtCenterOfSameGeomCenter k K K' p O V κ red eB mt sB t φB hWB hAC hCy F₀ N? l X' hbase J U hJ hU P Q R hPU hRU hc hQ (hA' Q hQ).1, ?_⟩
  intro m hm hPm hQm
  have hpos : 0 < P.seminorm m := by
    obtain ⟨hmR, -, hrad⟩ := hm
    obtain ⟨hhR, n, hn⟩ := hrad hh
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
    have e : (a : K') * m = h ^ n := by rw [← ha]; rfl
    have hv : P.seminorm a * P.seminorm m = P.seminorm h ^ n := by
      rw [← seminorm_mul hCy P (hc.1 a.2) (hc.1 hmR), e, seminorm_pow hCy P (seminorm_one_of_isCenter hc) (hc.1 hhR) n]
    have hpow : 0 < P.seminorm h ^ n := pow_pos hhpos n
    rcases (seminorm_nonneg P m).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hv; linarith
  exact hSch K K' p O V κ red eB mt sB t φB hWB hAC hCy F₀ N? l X' hbase J P R hJ hPX hRn hc hst m hm.1 hpos
    (fun Q' hQ' => (hA' Q' hQ').2 m hm) Q hQ hPm hQm

theorem openMovesSameCenterMonomialNorm_and_inOpenUnitBall_of_memOpenUnitBallOfSncCenter [IsLocalRing k] (hC : SameGeometricCenterOfOpenMove k) (hS : SupNormMulOnOpenMoves k) (hG : ExistsBoundaryElementConstOnOpenMoves k)
    (hPu : ExistsMoveInvariantIdealOfStableOpen k) (hSch : SchwarzLemmaOnOpenMoves k) (hB : MemOpenUnitBallOfSncCenter k) : OpenMovesHaveSameCenterAndMonomialNorm k ∧ OpenMovesInOpenUnitBall k :=
  ⟨openMovesSameCenterMonomialNorm_of_supNormMulOnOpenMoves k hC hS hG hPu, openMovesInOpenUnitBall_of_openMovesSameCenterMonomialNorm k (openMovesSameCenterMonomialNorm_of_supNormMulOnOpenMoves k hC hS hG hPu) hG hSch hB⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
