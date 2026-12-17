import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MoveInvariantIdealCondition
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMovesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.OpenMoveValuation
open scoped BigOperators
section
universe u

section
section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_nonneg (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (x : K') : 0 ≤ P.seminorm x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_mul (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {x y : K'} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_one_of_isCentreOf {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R : Subalgebra k K'} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) : P.seminorm 1 = 1 := by
  have h1 := h.2 1 R.one_mem
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 : K') := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have : ¬ P.seminorm 1 < 1 := fun hlt => (h1.2.mp hlt) hu
  exact le_antisymm h1.1 (not_lt.mp this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_pow (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (h1 : P.seminorm 1 = 1) {x : K'} (hx : x ∈ P.R) (n : ℕ) :
    P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ n ih => rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_mul hCy P (P.R.pow_mem hx n) hx, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.const_of_sSup_mul_eq (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {S : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K')} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} (hPS : P ∈ S)
    {R : Subalgebra k K'} (hcent : ∀ Q ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q R) {m r : K'} (hm : m ∈ R) (hr : r ∈ R) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ Q ∈ S, Q.seminorm (m * r) = c)
    (hsup : sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm (m * r)) '' S) =
      sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm m) '' S) * sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm r) '' S)) :
    ∀ Q ∈ S, Q.seminorm m = sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm m) '' S) := by
  have bdd : ∀ f ∈ R, BddAbove ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm f) '' S) := by
    intro f hf; refine ⟨1, ?_⟩
    rintro t ⟨Q, hQ, rfl⟩; exact ((hcent Q hQ).2 f hf).1
  have hmr : sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm (m * r)) '' S) = c := by
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ ⟨P, hPS⟩)
      rintro t ⟨Q, hQ, rfl⟩; exact le_of_eq (hc Q hQ)
    · rw [← hc P hPS]; exact le_csSup (bdd _ (R.mul_mem hm hr)) ⟨P, hPS, rfl⟩
  rw [hmr] at hsup
  intro Q hQ
  set sm := sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm m) '' S)
  set sr := sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm r) '' S)
  have hQm : Q.seminorm m ≤ sm := le_csSup (bdd m hm) ⟨Q, hQ, rfl⟩
  have hQr : Q.seminorm r ≤ sr := le_csSup (bdd r hr) ⟨Q, hQ, rfl⟩
  have hprod : Q.seminorm m * Q.seminorm r = c := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_mul hCy Q ((hcent Q hQ).1 hm) ((hcent Q hQ).1 hr)]; exact hc Q hQ
  have h0m := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_nonneg Q m
  have h0r := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_nonneg Q r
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
end

section
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.openMoveFixesCentreAndMonomials_of_axioms (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameGeometricCentreOfOpenMove k) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupNormMulOnOpenMoves k) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsBoundaryElementConstOnOpenMoves k) (hPu : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsMoveInvariantIdealOfStableOpen k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveFixesCenterAndMonomials k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N? l X' hp hbase Y J hY hJ P R hP hR hc hst
  obtain ⟨J', hJ', hR', hst'⟩ : ∃ J' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J' ∧ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J' ∧
      ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J' Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J' P := by
    rcases hY with rfl | ⟨W₁, hW₁, hYW, hInv, hEq⟩
    · exact ⟨J, hJ, hR, hst⟩
    · exact hPu hloc K K' p O V hAC hCy F₀ N? l X' hp hbase Y W₁ J hW₁ hYW hInv hEq hJ P R hP hR hc hst
  have hcen := hC hloc K K' p O V hAC hCy F₀ N? l X' hp hbase J' P R hJ' hP hR' hc hst'
  intro Q hQ
  refine ⟨hcen Q hQ, fun m hm => ?_⟩
  obtain ⟨hmR, -, hrad⟩ := hm
  obtain ⟨h, hh, hhpos, hhc⟩ := hG hloc K K' p O V hAC hCy F₀ N? l X' hp hbase J' P R hJ' hP hR' hc hst'
  obtain ⟨hhR, n, hn⟩ := hrad hh
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
  have e : m * (a : K') = h ^ n := by rw [mul_comm, ← ha]; rfl
  have hcent : ∀ Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves N? X' P, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q R := by
    rintro Q (rfl | hQ)
    · exact hc
    · exact (hcen Q hQ).2.1
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.const_of_sSup_mul_eq hCy (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves N? X' P) (Or.inl rfl) hcent hmR a.2 (c := P.seminorm h ^ n)
    (pow_pos hhpos n) ?_ (hS hloc K K' p O V hAC hCy F₀ N? l X' hp hbase J' P R hJ' hP hR' hc hst' m hmR a a.2)
  · rw [key Q (Or.inr hQ), key P (Or.inl rfl)]
  · intro Q' hQ'
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_pow hCy Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_one_of_isCentreOf (hcent Q' hQ')) ((hcent Q' hQ').1 hhR) n]
    rcases hQ' with rfl | hQ'
    · rfl
    · rw [hhc Q' hQ']

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.OpenMoveValuation
