import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveNearCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace NormalizedBlowupCenterSeminorm
section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_nonneg (P : UntiltPoint V k K' t) (x : K') : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_mul (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K' t) {x y : K'} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_one_of_isCenter {P : UntiltPoint V k K' t} {R : Subalgebra k K'} (h : IsCenter P R) : P.seminorm 1 = 1 := by
  have h1 := h.2 1 R.one_mem
  have hu : IsUnitIn R (1 : K') := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have : ¬ P.seminorm 1 < 1 := fun hlt => (h1.2.mp hlt) hu
  exact le_antisymm h1.1 (not_lt.mp this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_pow (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K' t) (h1 : P.seminorm 1 = 1) {x : K'} (hx : x ∈ P.R) (n : ℕ) :
    P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ n ih => rw [pow_succ, seminorm_mul hCy P (P.R.pow_mem hx n) hx, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.exists_isCenter_of_mem_normalizedBlowup {W : PointSpace k K'} {J : IdealSheaf k K'} {P : UntiltPoint V k K' t} {R : Subalgebra k K'} (hR : R ∈ normalizedBlowup W J)
    (hc : IsCenter P R) : ∃ R₀ ∈ W, IsCenter P R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR
  refine ⟨R₀, hR₀, le_trans hdom.1 hc.1, fun f hf => ⟨(hc.2 f (hdom.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact (hc.2 f (hdom.1 hf)).2.mp hlt ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩
  · intro hnu
    exact (hc.2 f (hdom.1 hf)).2.mpr (hdom.2 ⟨hf, hnu⟩).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_eq_sSup_of_seminorm_mul_const (hCy : UntiltFieldIsValued V) {S : Set (UntiltPoint V k K' t)} {P : UntiltPoint V k K' t} (hPS : P ∈ S)
    {R : Subalgebra k K'} (hcent : ∀ Q ∈ S, IsCenter Q R) {m r : K'} (hm : m ∈ R) (hr : r ∈ R) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ Q ∈ S, Q.seminorm (m * r) = c)
    (hsup : sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm (m * r)) '' S) =
      sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm m) '' S) * sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm r) '' S)) :
    ∀ Q ∈ S, Q.seminorm m = sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm m) '' S) := by
  have bdd : ∀ f ∈ R, BddAbove ((fun Q : UntiltPoint V k K' t => Q.seminorm f) '' S) := by
    intro f hf; refine ⟨1, ?_⟩
    rintro r' ⟨Q, hQ, rfl⟩; exact ((hcent Q hQ).2 f hf).1
  have hmr : sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm (m * r)) '' S) = c := by
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ ⟨P, hPS⟩)
      rintro r' ⟨Q, hQ, rfl⟩; exact le_of_eq (hc Q hQ)
    · rw [← hc P hPS]; exact le_csSup (bdd _ (R.mul_mem hm hr)) ⟨P, hPS, rfl⟩
  rw [hmr] at hsup
  intro Q hQ
  set sm := sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm m) '' S)
  set sr := sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm r) '' S)
  have hQm : Q.seminorm m ≤ sm := le_csSup (bdd m hm) ⟨Q, hQ, rfl⟩
  have hQr : Q.seminorm r ≤ sr := le_csSup (bdd r hr) ⟨Q, hQ, rfl⟩
  have hprod : Q.seminorm m * Q.seminorm r = c := by
    rw [← seminorm_mul hCy Q ((hcent Q hQ).1 hm) ((hcent Q hQ).1 hr)]; exact hc Q hQ
  have h0m := seminorm_nonneg Q m
  have h0r := seminorm_nonneg Q r
  by_contra hne
  have hlt : Q.seminorm m < sm := lt_of_le_of_ne hQm hne
  have hsr : 0 < sr := by
    by_contra hle; rw [not_lt] at hle
    have : sm * sr ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_trans h0m hQm) hle
    linarith
  have : Q.seminorm m * Q.seminorm r ≤ Q.seminorm m * sr := mul_le_mul_of_nonneg_left hQr h0m
  have : Q.seminorm m * sr < sm * sr := mul_lt_mul_of_pos_right hlt hsr
  linarith

end
end NormalizedBlowupCenterSeminorm

section
variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.openMovesSameCenterMonomialNorm_of_supNormMulOnOpenMoves [IsLocalRing k] (hC : SameGeometricCenterOfOpenMove k) (hS : SupNormMulOnOpenMoves k) (hG : ExistsBoundaryElementConstOnOpenMoves k) (hPu : ExistsMoveInvariantIdealOfStableOpen k) :
    OpenMovesHaveSameCenterAndMonomialNorm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hbase Y J hY hJ P R hP hR hc hst
  have hp : F₀.p = p := F₀.pe
  obtain ⟨J', hJ', hR', hst'⟩ : ∃ J' : IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J' ∧ R ∈ normalizedBlowup X'.F.X J' ∧
      ∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J' Q = untiltIdealNorm X'.F.X J' P := by
    rcases hY with rfl | ⟨W₁, hW₁, hYW, hInv, hEq⟩
    · exact ⟨J, hJ, hR, hst⟩
    · exact hPu K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hbase Y W₁ J hW₁ hYW hInv hEq hJ P R hP hR hc hst
  have hcen := hC K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hbase J' P R hJ' hP hR' hc hst'
  intro Q hQ
  refine ⟨hcen Q hQ, fun m hm => ?_⟩
  obtain ⟨hmR, -, hrad⟩ := hm
  obtain ⟨h, hh, hhpos, hhc⟩ := hG K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hbase J' P R hJ' hP hR' hc hst'
  obtain ⟨hhR, n, hn⟩ := hrad hh
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
  have e : m * (a : K') = h ^ n := by rw [mul_comm, ← ha]; rfl
  have hcent : ∀ Q ∈ pointAndOpenMoves N? X' P, IsCenter Q R := by
    rintro Q (rfl | hQ)
    · exact hc
    · exact (hcen Q hQ).2.1
  have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_eq_sSup_of_seminorm_mul_const hCy (S := pointAndOpenMoves N? X' P) (Or.inl rfl) hcent hmR a.2 (c := P.seminorm h ^ n)
    (pow_pos hhpos n) ?_ (hS K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hbase J' P R hJ' hP hR' hc hst' m hmR a a.2)
  · rw [key Q (Or.inr hQ), key P (Or.inl rfl)]
  · intro Q' hQ'
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_pow hCy Q' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupCenterSeminorm.seminorm_one_of_isCenter (hcent Q' hQ')) ((hcent Q' hQ').1 hhR) n]
    rcases hQ' with rfl | hQ'
    · rfl
    · rw [hhc Q' hQ']

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
