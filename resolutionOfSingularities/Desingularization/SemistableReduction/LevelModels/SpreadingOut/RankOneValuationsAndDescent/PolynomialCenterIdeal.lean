import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussNorm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.VertexValuationsFinite

open Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def evalMap (g : ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] {m : ℕ} (a : Fin m → K) : MvPolynomial (Fin m) kk →+* K :=
  (MvPolynomial.aeval (R := g.Eb) a).toRingHom.comp (MvPolynomial.map (algebraMap kk g.Eb))

theorem evalMap_apply {m : ℕ} (a : Fin m → K) (Q : MvPolynomial (Fin m) kk) :
    evalMap g a Q = MvPolynomial.aeval a (MvPolynomial.map (algebraMap kk g.Eb) Q) := rfl

theorem evalMap_X {m : ℕ} (a : Fin m → K) (j : Fin m) : evalMap g a (MvPolynomial.X j) = a j := by
  simp [evalMap_apply]

theorem evalMap_C {m : ℕ} (a : Fin m → K) (c : kk) : evalMap g a (MvPolynomial.C c) = algebraMap g.Eb K (algebraMap kk g.Eb c) := by
  simp [evalMap_apply]

theorem valuation_evalMap_le_one (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {m : ℕ} (a : Fin m → K)
    (ha : ∀ j, w (a j) ≤ 1) (Q : MvPolynomial (Fin m) kk) : w (evalMap g a Q) ≤ 1 := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [evalMap_C, hw]; exact g.valuation_algebraMap_le_one c
  | add p q hp hq => rw [map_add]; exact (w.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, evalMap_X]; exact mul_le_one' hp (ha j)

noncomputable def polynomialCenterIdeal (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {m : ℕ} (a : Fin m → K)
    (ha : ∀ j, w (a j) ≤ 1) : Ideal (MvPolynomial (Fin m) kk) where
  carrier := {Q | w (evalMap g a Q) < 1}
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq => by
    show w (evalMap g a (p + q)) < 1
    rw [map_add]; exact Valuation.map_add_lt w hp hq
  smul_mem' := fun c q hq => by
    show w (evalMap g a (c • q)) < 1
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_evalMap_le_one w hw a ha c)) hq

theorem mem_polynomialCenterIdeal (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {m : ℕ} (a : Fin m → K)
    (ha : ∀ j, w (a j) ≤ 1) (Q : MvPolynomial (Fin m) kk) : Q ∈ polynomialCenterIdeal w hw a ha ↔ w (evalMap g a Q) < 1 := Iff.rfl

theorem polynomialCenterIdeal_isPrime (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {m : ℕ} (a : Fin m → K)
    (ha : ∀ j, w (a j) ≤ 1) : (polynomialCenterIdeal w hw a ha).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 : (1 : MvPolynomial (Fin m) kk) ∈ polynomialCenterIdeal w hw a ha := by rw [h]; trivial
    rw [mem_polynomialCenterIdeal, map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [mem_polynomialCenterIdeal, map_mul, map_mul] at hpq
    by_contra hn
    rw [not_or, mem_polynomialCenterIdeal, mem_polynomialCenterIdeal, not_lt, not_lt] at hn
    have e1 := le_antisymm (valuation_evalMap_le_one w hw a ha p) hn.1
    have e2 := le_antisymm (valuation_evalMap_le_one w hw a ha q) hn.2
    rw [e1, e2, one_mul] at hpq
    exact lt_irrefl _ hpq

theorem Nearness.add {w : Valuation K ℝ≥0} {x y x' y' : K} (h : AreCloseModMaximalIdeal w x y) (h' : AreCloseModMaximalIdeal w x' y') : AreCloseModMaximalIdeal w (x + x') (y + y') := by
  refine ⟨(w.map_add _ _).trans (max_le h.1 h'.1), (w.map_add _ _).trans (max_le h.2.1 h'.2.1), ?_⟩
  have e : x + x' - (y + y') = (x - y) + (x' - y') := by ring
  rw [e]
  exact Valuation.map_add_lt w h.2.2 h'.2.2

theorem exists_areCloseModMaximalIdeal_evalMap (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {m : ℕ} (a : Fin m → K)
    (ha : ∀ j, w (a j) ≤ 1) (x : K) (hx : x ∈ Algebra.adjoin g.vE.integer (Set.range a)) :
    ∃ Q : MvPolynomial (Fin m) kk, AreCloseModMaximalIdeal w x (evalMap g a Q) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨MvPolynomial.X j, by rw [evalMap_X]; exact ⟨ha j, ha j, by simp⟩⟩
  | algebraMap c =>
    obtain ⟨c₀, hc₀⟩ := g.res c.1 c.2
    refine ⟨MvPolynomial.C c₀, ?_⟩
    rw [evalMap_C]
    have e : algebraMap g.vE.integer K c = algebraMap g.Eb K c.1 := rfl
    rw [e]
    refine ⟨by rw [hw]; exact c.2, by rw [hw]; exact g.valuation_algebraMap_le_one c₀, ?_⟩
    rw [← map_sub, hw]; exact hc₀
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by rw [map_add]; exact Nearness.add hp hq⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, by rw [map_mul]; exact hp.mul hq⟩

theorem evalMap_aeval {m n : ℕ} (a : Fin m → K) (Q : Fin n → MvPolynomial (Fin m) kk) (H : MvPolynomial (Fin n) kk) :
    evalMap g a (MvPolynomial.aeval Q H) = evalMap g (fun i => evalMap g a (Q i)) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [evalMap_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evalMap_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, evalMap_X]

theorem valuation_evalMap_eq_one_of_isResidueAlgIndependent (w : Valuation K ℝ≥0) {n : ℕ} (W : Fin n → K) (hW : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W) (H : MvPolynomial (Fin n) kk) (hH : H ≠ 0) :
    w (evalMap g W H) = 1 := by
  refine hW _ (fun d => by rw [MvPolynomial.coeff_map]; exact g.valuation_algebraMap_le_one _) ?_
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hH
  exact ⟨d, by rw [MvPolynomial.coeff_map]; exact g.triv _ hd⟩

end Desingularization.SemistableReduction.LevelSubrings.VertexValuationsFinite
