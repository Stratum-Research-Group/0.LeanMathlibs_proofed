import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ExtendedIdeal
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal R) : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) where
  carrier := {x | ∃ M : ℕ, ∃ y ∈ Q, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M = (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
  add_mem' := by
    rintro x y ⟨a, x', hx', hxa⟩ ⟨b, y', hy', hyb⟩
    refine ⟨a + b, x' * ⟨_, R.pow_mem hs b⟩ + y' * ⟨_, R.pow_mem hs a⟩,
      Q.add_mem (Q.mul_mem_right _ hx') (Q.mul_mem_right _ hy'), ?_⟩
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, ← hxa, ← hyb]
    ring
  zero_mem' := ⟨0, 0, Q.zero_mem, by simp⟩
  smul_mem' := by
    rintro a x ⟨M, y, hy, hxy⟩
    obtain ⟨L, hL⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hs a.2
    refine ⟨L + M, ⟨_, hL⟩ * y, Q.mul_mem_left _ hy, ?_⟩
    simp only [smul_eq_mul, MulMemClass.coe_mul, ← hxy]
    ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mem_extendedIdeal (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal R) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) :
    x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal hc hs Q ↔ ∃ M : ℕ, ∃ y ∈ Q, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M = (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal_isPrime (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {Q : Ideal R} [hQ : Q.IsPrime]
    (hg : (⟨_, hs⟩ : R) ∉ Q) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal (D := D) hc hs Q).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal hc hs Q := by rw [htop]; exact Submodule.mem_top
    obtain ⟨M, y, hy, hyM⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mem_extendedIdeal hc hs Q 1).1 h1
    apply hg
    apply hQ.mem_of_pow_mem M
    have e : (⟨_, hs⟩ : R) ^ M = y := Subtype.ext (by rw [SubmonoidClass.coe_pow]; simpa using hyM)
    rw [e]; exact hy
  · obtain ⟨M, z, hz, hzM⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mem_extendedIdeal hc hs Q _).1 hxy
    obtain ⟨a, ha⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hs x.2
    obtain ⟨b, hb⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hs y.2
    have e : (⟨_, ha⟩ : R) * ⟨_, hb⟩ * (⟨_, hs⟩ : R) ^ M = z * (⟨_, hs⟩ : R) ^ (a + b) := Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rw [← hzM]; simp only [MulMemClass.coe_mul]; ring)
    have hm : (⟨_, ha⟩ : R) * ⟨_, hb⟩ * (⟨_, hs⟩ : R) ^ M ∈ Q := by rw [e]; exact Q.mul_mem_right _ hz
    rcases hQ.mem_or_mem hm with h1 | h1
    · rcases hQ.mem_or_mem h1 with h2 | h2
      · exact Or.inl ⟨a, _, h2, rfl⟩
      · exact Or.inr ⟨b, _, h2, rfl⟩
    · exact absurd (hQ.mem_of_pow_mem M h1) hg

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal_le (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)} [hP : P.IsPrime]
    (hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∉ P) {Q : Ideal R}
    (hQ : ∀ y ∈ Q, (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart y.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ P) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal hc hs Q ≤ P := by
  intro x hx
  obtain ⟨M, y, hy, hxy⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mem_extendedIdeal hc hs Q x).1 hx
  have e : x * (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ^ M = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart y.2⟩ := Subtype.ext (by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact hxy)
  have hm : x * (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ^ M ∈ P := by rw [e]; exact hQ y hy
  rcases hP.mem_or_mem hm with h | h
  · exact h
  · exact absurd (hP.mem_of_pow_mem M h) hgP

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.divisorIdeal_le_extendedIdeal {cπ : K} {nπ : Fin r → ℤ} {D' : Fin r} (hcπ : cπ ≠ 0) (hc : c ≠ 0)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) {Q : Ideal R}
    (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' R cπ nπ ≤ Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) (cπ * c) (nπ + n) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.extendedIdeal hc hs Q := by
  intro x hx
  obtain ⟨N, h, hh, he⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.memDivisorRadical_of_mem D' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hu) hx
  obtain ⟨Mx, hMx⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hs x.2
  obtain ⟨m, hm⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.exists_pow_mul_mem (mul_ne_zero hcπ hc) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_mem (D := D) hπ hs)
    (Subalgebra.mul_mem _ hh (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted x.2))
  obtain ⟨L, hL⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_mul_pow_mem_of_mem hc hs hm
  have hT : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (Mx + (m + L)) ∈ R := by
    rw [pow_add, ← mul_assoc]; exact R.mul_mem hMx (R.pow_mem hs _)
  have hle : Mx + (m + L) ≤ (Mx + (m + L)) * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  obtain ⟨K0, hK⟩ : ∃ K0, (Mx + (m + L)) * (N + 1) = (m + L) + K0 :=
    ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
  have hw : (single (nπ + n) (cπ * c) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * (h * x) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ L *
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ^ m * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ K0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted hL) (Subalgebra.pow_mem _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.monomialInverse_mem_piInverted _))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.le_piInverted (R.pow_mem hs _))
  have hpi1 : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ^ m = 1 := by
    rw [← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.pi_mul_monomialInverse hcπ, one_pow]
  have hx1 : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (N + 1) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ ((m + L) + K0) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' * h * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ L *
        (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ K0 := by
    rw [pow_succ, he]; ring
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mem_extendedIdeal hc hs Q x).2 ⟨Mx + (m + L), ⟨_, hT⟩, hQ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.mem_divisorIdeal_of D' ⟨N + 1, _, hw, ?_⟩), rfl⟩
  show ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (Mx + (m + L))) ^ (N + 1) = _
  rw [mul_pow, ← pow_mul, hK, hx1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_add_eq_mul, mul_pow]
  linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' * h * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ m * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ L *
    (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ K0)) * hpi1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ExtendedIdeal
