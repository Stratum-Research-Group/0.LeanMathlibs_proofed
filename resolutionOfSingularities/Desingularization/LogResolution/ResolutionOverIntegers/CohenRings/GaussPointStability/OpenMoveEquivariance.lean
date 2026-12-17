import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveIdealNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

namespace MoveSeminorm
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem v_eq_one_of_v_sub_one_lt_one {c : O} (h : V.v (c - 1) < 1) : V.v c = 1 := by
  have h1 : V.v (1 : O) = 1 := V.v.map_one
  have : c = (c - 1) + 1 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right V.v (by rw [h1]; exact h), h1]

theorem isMove_closed_of_isMove_open {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'} {P Q : UntiltPoint V k K' t}
    (h : IsMove (some N) X' P Q true) : IsMove (some N) X' P Q false := by
  obtain ⟨hP, hQ, hmid, hv⟩ := h
  refine ⟨hP, hQ, ?_, ?_⟩
  · obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := hmid
    refine ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    simp only [if_true] at h4
    exact le_of_lt h4
  · intro i
    obtain ⟨vb, c, h1, h2, h3⟩ := hv i
    refine ⟨vb, c, h1, h2, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    simp only [if_true] at h3
    exact v_eq_one_of_v_sub_one_lt_one h3

theorem untiltIdealNorm_nonneg (W : PointSpace k K') (J : IdealSheaf k K') (P : UntiltPoint V k K' t) : 0 ≤ untiltIdealNorm W J P := by
  unfold untiltIdealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  unfold UntiltPoint.seminorm; split_ifs <;> simp
end
end MoveSeminorm

section
variable (k : Type u) [CommRing k] [IsLocalRing k]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm

theorem isEquivariantOfStableOnEquivariantBlowup_of_openMoves (hA : OpenMovesHaveSameCenterAndMonomialNorm k) : IsEquivariantOfStableOnEquivariantBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy F₀ N? l X' hBo W₁ U₁ U J hW₁ hU₁ hInv₁ hEq hJ hU _ _
    hGood hSt
  refine ⟨hGood, fun P hP Q hQ => ?_⟩
  have hP' := hP
  obtain ⟨-, -, ⟨R, hR, hc⟩, -⟩ := hP'
  obtain ⟨h1, h2⟩ := hA K K' p O V κ red e mt s t φ hW hAC hCy F₀ N? l X' hBo U₁ J (Or.inr ⟨W₁, hW₁, hU₁, hInv₁, hEq⟩) hJ P R
    hQ.1 (hU.1 hR) hc (fun Q' hQ' => hSt.2.2.2 P hP Q' hQ') Q hQ
  exact ⟨R, hR, h1, h2⟩

theorem isEquivariantOfStableOnBlowup_of_openMoves (hA : OpenMovesHaveSameCenterAndMonomialNorm k) (hB : OpenMovesInOpenUnitBall k) : IsEquivariantOfStableOnBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy F₀ N? l X' hBo J U hJ hU _ _ hGood hSt
  refine ⟨⟨hGood, fun P hP Q hQ => ?_⟩, fun hsnc P hP Q hQ => ?_⟩
  · have hP' := hP
    obtain ⟨-, -, ⟨R, hR, hc⟩, -⟩ := hP'
    obtain ⟨h1, h2⟩ := hA K K' p O V κ red e mt s t φ hW hAC hCy F₀ N? l X' hBo X'.F.X J (Or.inl rfl) hJ P R
      hQ.1 (hU.1 hR) hc (fun Q' hQ' => hSt.2.2.2 P hP Q' hQ') Q hQ
    exact ⟨R, hR, h1, h2⟩
  · exact hB K K' p O V κ red e mt s t φ hW hAC hCy F₀ N? l X' hBo J U hJ hU hsnc P hP
      (fun Q' hQ' => hSt.2.2.2 P hP Q' hQ') Q hQ

theorem pulledIdealContainingBoundaryPowerStable_of_normPowLe (hQ0 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PullToExtensionIsAdmissible k) (hS : ClosedMoveIdealNormLe k) (hM : ClosedMoveSymm k) (hL : BoundaryNormPowLeIdealNorm k) :
    PulledIdealContainingBoundaryPowerStable k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy F₀ N? l X' hBo N J hN hJ hpow
  subst hN
  have key : ∀ P Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false →
      untiltIdealNorm X'.F.X (pullToExtension F₀.X J) Q ≤ untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P := by
    intro P Q hm
    have h1 := hS K K' p O V κ red e mt s t φ hW hAC hCy F₀ (some N) l X' hBo N J rfl hJ P Q hm
    have h3 := hL K K' p O V mt t hCy F₀.toEquivariantBoundaryVariety l X' N J hBo hJ hpow P hm.1
    have h0 := untiltIdealNorm_nonneg X'.F.X X'.F.π P
    have hlt : untiltIdealNorm X'.F.X X'.F.π P < 1 := hm.1.2.2.2
    have h4 : untiltIdealNorm X'.F.X X'.F.π P ^ N ≤ untiltIdealNorm X'.F.X X'.F.π P ^ (N - 1) :=
      pow_le_pow_of_le_one h0 hlt.le (Nat.sub_le N 1)
    exact h1.trans (max_le le_rfl (h4.trans h3))
  have closedEq : ∀ P Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false →
      untiltIdealNorm X'.F.X (pullToExtension F₀.X J) Q = untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P := fun P Q hm =>
    le_antisymm (key P Q hm) (key Q P (hM K K' p O V κ red e mt s t φ hW hAC hCy F₀ (some N) l X' hBo N rfl P Q hm))
  obtain ⟨hI, hV, hC⟩ := hQ0 K K' F₀.toEquivariantBoundaryVariety l X' N J hBo hJ hpow
  exact ⟨⟨hI, hV, hC, fun P _ Q hQ => closedEq P Q (isMove_closed_of_isMove_open hQ)⟩, closedEq⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
