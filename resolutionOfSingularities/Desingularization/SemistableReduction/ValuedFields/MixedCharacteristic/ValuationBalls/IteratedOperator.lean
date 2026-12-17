import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.FractionLattice
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

theorem half_add {N : ℕ} {x y : tiltIntegers p w} {a b : Ω} (h1 : w ((pthRoot N x : Ω) - a) ≤ tiltToQuotient p w)
    (h2 : w ((pthRoot N y : Ω) - b) ≤ tiltToQuotient p w) : w ((pthRoot N (x + y) : Ω) - (a + b)) ≤ tiltToQuotient p w := by
  have : (pthRoot N (x + y) : Ω) - (a + b) = ((pthRoot N (x + y) : Ω) - ((pthRoot N x : Ω) + (pthRoot N y : Ω))) +
    (((pthRoot N x : Ω) - a) + ((pthRoot N y : Ω) - b)) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le ((root_add_le N x y).trans norm_p_le_sqrtNormP) ((w.map_add _ _).trans (max_le h1 h2)))

theorem half_mul {N : ℕ} {x y : tiltIntegers p w} {a b : Ω} (h1 : w ((pthRoot N x : Ω) - a) ≤ tiltToQuotient p w)
    (h2 : w ((pthRoot N y : Ω) - b) ≤ tiltToQuotient p w) : w ((pthRoot N (x * y) : Ω) - a * b) ≤ tiltToQuotient p w := by
  have : (pthRoot N (x * y) : Ω) - a * b = ((pthRoot N x : Ω) - a) * (pthRoot N y : Ω) + a * ((pthRoot N y : Ω) - b) := by
    rw [root_mul]; push_cast; ring
  rw [this]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (norm_root_le_one N y)).trans h1
  · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (valuation_le_one_of_half (norm_root_le_one N x) h1)).trans h2

theorem half_trans {x a b : Ω} (h1 : w (x - a) ≤ tiltToQuotient p w) (h2 : w (x - b) ≤ tiltToQuotient p w) : w (a - b) ≤ tiltToQuotient p w := by
  have : a - b = (x - b) - (x - a) := by ring
  rw [this]; exact (w.map_sub _ _).trans (max_le h2 h1)

structure IsGammaBounded (k : Type u) [Field k] [Algebra k Ω] (Es : ℕ → ℝ≥0) (γ : tiltIntegers p w) : Prop where
  const : ∀ N, ∃ c : k, (pthRoot N γ : Ω) = algebraMap k Ω c
  small : ∀ N, w (pthRoot N γ : Ω) * Es N ≤ 1

variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ : tiltIntegers p w}

noncomputable def iteratedOperator (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)) (i : Fin n) (γ : tiltIntegers p w) (N : ℕ)
    (a : level L τb N) : Ω := (pthRoot N γ : Ω) * ((d N i a : level L τb N) : Ω)

theorem operatorAt_mem (G : IsGammaBounded k Es γ) (i : Fin n) (N : ℕ) (a : level L τb N) : iteratedOperator d i γ N a ∈ level L τb N := by
  obtain ⟨c, hc⟩ := G.const N
  rw [iteratedOperator, hc]
  exact mul_mem ((level L τb N).algebraMap_mem c) (d N i a).2

theorem operatorAt_add (i : Fin n) (N : ℕ) (a b : level L τb N) :
    iteratedOperator d i γ N (a + b) = iteratedOperator d i γ N a + iteratedOperator d i γ N b := by
  simp only [iteratedOperator, map_add, IntermediateField.coe_add, mul_add]

theorem operatorAt_sub (i : Fin n) (N : ℕ) (a b : level L τb N) :
    iteratedOperator d i γ N (a - b) = iteratedOperator d i γ N a - iteratedOperator d i γ N b := by
  simp only [iteratedOperator, map_sub, AddSubgroupClass.coe_sub, mul_sub]

theorem operatorAt_mul (i : Fin n) (N : ℕ) (a b : level L τb N) :
    iteratedOperator d i γ N (a * b) = (a : Ω) * iteratedOperator d i γ N b + (b : Ω) * iteratedOperator d i γ N a := by
  simp only [iteratedOperator, Derivation.leibniz, IntermediateField.coe_add, smul_eq_mul, IntermediateField.coe_mul]
  ring

theorem Tower.one_le_ramificationIndex (T : Tower L τb E Es d) (N : ℕ) : 1 ≤ Es N := (T.frame N).one_le

theorem Tower.ramificationIndex_le (T : Tower L τb E Es d) (N : ℕ) : Es N ≤ E := by
  induction N with
  | zero => exact T.E0.le
  | succ N ih =>
    refine le_trans ?_ ih
    rw [← T.Esucc N]
    exact le_self_pow₀ (T.one_le_ramificationIndex _) (Fact.out : p.Prime).ne_zero

theorem Tower.ramificationIndex_pow (T : Tower L τb E Es d) (N : ℕ) : Es N ^ p ^ N = E := by
  induction N with
  | zero => simpa using T.E0
  | succ N ih => rw [pow_succ', pow_mul, T.Esucc, ih]

theorem Tower.operatorAt_le (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) (N : ℕ) (a : level L τb N) :
    w (iteratedOperator d i γ N a) ≤ w (a : Ω) := by
  rw [iteratedOperator, map_mul]
  calc w (pthRoot N γ : Ω) * w ((d N i a : level L τb N) : Ω) ≤ w (pthRoot N γ : Ω) * (Es N * w (a : Ω)) := by
        gcongr
        exact (T.frame N).bound i a
    _ = (w (pthRoot N γ : Ω) * Es N) * w (a : Ω) := by ring
    _ ≤ 1 * w (a : Ω) := by
        gcongr
        exact G.small N
    _ = w (a : Ω) := one_mul _

theorem Tower.operatorAt_congr (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) (N : ℕ) (a b : level L τb N) {t : ℝ≥0}
    (h : w ((a : Ω) - b) ≤ t) : w (iteratedOperator d i γ N a - iteratedOperator d i γ N b) ≤ t := by
  rw [← operatorAt_sub]
  exact (T.operatorAt_le G i N _).trans (by simpa using h)

theorem Tower.operatorAt_compat (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) (N : ℕ) (a₁ : level L τb (N + 1))
    (a : level L τb N) (h1 : w (a₁ : Ω) ≤ 1) (h : w ((a₁ : Ω) ^ p - a) ≤ tiltToQuotient p w) :
    w (iteratedOperator d i γ (N + 1) a₁ ^ p - iteratedOperator d i γ N a) ≤ tiltToQuotient p w := by
  obtain ⟨x, hx⟩ := (T.existsSemistableLocally N).1 a₁ a₁.2
  let y : level L τb N := ⟨yCoord (tauPow τb N) x, yCoord_mem (T.generatorAt_mem N) x⟩
  have e1 : w ((a₁ : Ω) ^ p - (y : Ω)) ≤ tiltToQuotient p w := by
    rw [hx]; exact (T.existsSemistableGlobally N).1 x (hx ▸ h1)
  have e2 : w ((y : Ω) - a) ≤ tiltToQuotient p w := half_trans e1 h
  have hy1 : w (y : Ω) ≤ 1 := valuation_le_one_of_half (by rw [map_pow]; exact pow_le_one₀ zero_le h1) e1
  have e3 := (T.denseGeneration N).2.2 i x a₁ y hx rfl
  have e4 : w (p : Ω) * Es N ^ constantSeq p n * w (y : Ω) ≤ tiltToQuotient p w := by
    calc w (p : Ω) * Es N ^ constantSeq p n * w (y : Ω) ≤ w (p : Ω) * E ^ constantSeq p n * 1 := by
          gcongr
          exact T.ramificationIndex_le N
      _ = tiltToQuotient p w * (E ^ constantSeq p n * tiltToQuotient p w) := by rw [← sqrtNormP_sq p w]; ring
      _ ≤ tiltToQuotient p w * 1 := by
          gcongr
          exact T.small.le
      _ = tiltToQuotient p w := mul_one _
  have e5 := T.operatorAt_congr G i N y a e2
  have : iteratedOperator d i γ (N + 1) a₁ ^ p - iteratedOperator d i γ N a =
      (pthRoot N γ : Ω) * (((d (N + 1) i a₁ : level L τb (N + 1)) : Ω) ^ p - ((d N i y : level L τb N) : Ω)) +
        (iteratedOperator d i γ N y - iteratedOperator d i γ N a) := by
    simp only [iteratedOperator]; rw [mul_pow, coe_root_succ_pow]; ring
  rw [this]
  refine (w.map_add _ _).trans (max_le ?_ e5)
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (norm_root_le_one N γ)).trans (e3.trans e4)

def IsDistinguished (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)) (i : Fin n) (γ z z' : tiltIntegers p w) : Prop :=
  z' ∈ valuationBound L τb ∧ ∀ N (a : level L τb N), w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w → w ((pthRoot N z' : Ω) - iteratedOperator d i γ N a) ≤ tiltToQuotient p w

theorem Tower.exists_derivation (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) :
    ∃ z', IsDistinguished d i γ z z' := by
  have hz' : ∀ N, ∃ a ∈ level L τb N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w := hz
  choose A hA hA' using hz'
  let B : ∀ N, level L τb N := fun N => ⟨A N, hA N⟩
  have h1 : ∀ N, w (A N) ≤ 1 := fun N => valuation_le_one_of_half (norm_root_le_one N z) (hA' N)
  have hc : ∀ N, w (A (N + 1) ^ p - A N) ≤ tiltToQuotient p w := fun N => by
    have e1 := norm_pow_sub_pow_le_sqrtNormP (h1 (N + 1)) (hA' (N + 1))
    rw [coe_root_succ_pow] at e1
    exact half_trans e1 (hA' N)
  obtain ⟨z', hz'⟩ := exists_of_seq_half (p := p) (fun N => iteratedOperator d i γ N (B N))
    (fun N => (T.operatorAt_le G i N _).trans (h1 N)) (fun N => T.operatorAt_compat G i N (B (N + 1)) (B N) (h1 _) (hc N))
  refine ⟨z', fun N => ⟨_, operatorAt_mem G i N (B N), hz' N⟩, fun N a ha => ?_⟩
  have e2 := T.operatorAt_congr G i N (B N) a (half_trans (hA' N) ha)
  have : (pthRoot N z' : Ω) - iteratedOperator d i γ N a = ((pthRoot N z' : Ω) - iteratedOperator d i γ N (B N)) + (iteratedOperator d i γ N (B N) - iteratedOperator d i γ N a) := by
    ring
  rw [this]
  exact (w.map_add _ _).trans (max_le (hz' N) e2)

open Classical in
noncomputable def degree (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)) (i : Fin n) (γ z : tiltIntegers p w) : tiltIntegers p w :=
  if h : ∃ z', IsDistinguished d i γ z z' then h.choose else 0

theorem Tower.isDerivation_derivation (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) :
    IsDistinguished d i γ z (degree d i γ z) := by
  rw [degree, dif_pos (T.exists_derivation G i hz)]
  exact (T.exists_derivation G i hz).choose_spec

theorem Tower.derivation_mem (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) :
    degree d i γ z ∈ valuationBound L τb := (T.isDerivation_derivation G i hz).1

theorem Tower.derivation_spec (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) (N : ℕ)
    (a : level L τb N) (h : w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w) : w ((pthRoot N (degree d i γ z) : Ω) - iteratedOperator d i γ N a) ≤ tiltToQuotient p w :=
  (T.isDerivation_derivation G i hz).2 N a h

theorem Tower.derivation_eq (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z z' : tiltIntegers p w} (hz : z ∈ valuationBound L τb)
    (h : ∀ N, ∃ a : level L τb N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w ∧ w ((pthRoot N z' : Ω) - iteratedOperator d i γ N a) ≤ tiltToQuotient p w) :
    degree d i γ z = z' := by
  refine eq_of_forall_half fun M => ⟨M, le_rfl, ?_⟩
  obtain ⟨a, h1, h2⟩ := h M
  have h3 := T.derivation_spec G i hz M a h1
  have : (pthRoot M (degree d i γ z) : Ω) - (pthRoot M z' : Ω) =
      ((pthRoot M (degree d i γ z) : Ω) - iteratedOperator d i γ M a) - ((pthRoot M z' : Ω) - iteratedOperator d i γ M a) := by ring
  rw [this]
  exact (w.map_sub _ _).trans (max_le h3 h2)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
