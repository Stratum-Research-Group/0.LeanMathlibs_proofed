import Desingularization.HenselianFunctions.MultivariateNewtonIteration
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties

open MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.MultivariateHensel

section
variable {Ω : Type u} [Field Ω] {n : ℕ}

def CoeffsMem (S : Subring Ω) {σ : Type*} (p : MvPolynomial σ Ω) : Prop := ∀ d, p.coeff d ∈ S

theorem exists_map_subtype_eq_of_coeffsMem {S : Subring Ω} {σ : Type*} {p : MvPolynomial σ Ω} (h : CoeffsMem S p) :
    ∃ p' : MvPolynomial σ S, map S.subtype p' = p := by
  obtain ⟨p', hp⟩ := (mem_range_map_iff_coeffs_subset (f := S.subtype) (x := p)).2 (by
    intro c hc
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, h d⟩, rfl⟩)
  exact ⟨p', hp⟩

theorem coeffsMem_map_subtype {S : Subring Ω} {σ : Type*} (p' : MvPolynomial σ S) : CoeffsMem S (map S.subtype p') :=
  fun d => by rw [coeff_map]; exact (p'.coeff d).2

theorem coeffsMem_pderiv {S : Subring Ω} {σ : Type*} {p : MvPolynomial σ Ω} (h : CoeffsMem S p) (j : σ) :
    CoeffsMem S (pderiv j p) := by
  obtain ⟨p', rfl⟩ := exists_map_subtype_eq_of_coeffsMem h
  rw [pderiv_map]
  exact coeffsMem_map_subtype _

theorem coe_eval_eq_eval_map_subtype {S : Subring Ω} {σ : Type*} (p' : MvPolynomial σ S) (y : σ → S) :
    ((eval y p' : S) : Ω) = eval (fun j => (y j : Ω)) (map S.subtype p') := by
  rw [eval_map]
  show S.subtype (eval₂ (RingHom.id S) y p') = _
  rw [eval₂_comp_left]
  rfl

theorem coe_aeval_eq_eval_map_subtype {S : Subring Ω} {σ : Type*} (p' : MvPolynomial σ S) (y : σ → S) :
    ((aeval y p' : S) : Ω) = eval (fun j => (y j : Ω)) (map S.subtype p') := by
  rw [← coe_eval_eq_eval_map_subtype]
  rfl

theorem eval_mem_of_coeffsMem {S : Subring Ω} {σ : Type*} {p : MvPolynomial σ Ω} (h : CoeffsMem S p) {y : σ → Ω}
    (hy : ∀ j, y j ∈ S) : eval y p ∈ S :=
  eval_mem (fun i _ => h i) hy

theorem det_mem_and_adjugate_mem {S : Subring Ω} (M : Matrix (Fin n) (Fin n) Ω) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S ∧ ∀ i j, M.adjugate i j ∈ S := by
  let M' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = S.subtype.mapMatrix M' := by ext; rfl
  rw [hM, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨(M'.det).2, fun i j => (M'.adjugate i j).2⟩

end

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

theorem mem_integer_iff {x : Ω} : x ∈ w.integer ↔ w x ≤ 1 := w.mem_integer_iff x

def valueLeIdeal (d : ℝ≥0) : Ideal w.integer where
  carrier := {x | w (x : Ω) ≤ d}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    push_cast
    exact (w.map_add _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    push_cast
    rw [map_mul]
    exact (mul_le_mul' ((mem_integer_iff w).1 c.2) hx).trans (by simp)

theorem mem_valueLeIdeal_iff {d : ℝ≥0} {x : w.integer} : x ∈ valueLeIdeal w d ↔ w (x : Ω) ≤ d := Iff.rfl

theorem valueLeIdeal_mul_le (d : ℝ≥0) : valueLeIdeal w d * valueLeIdeal w d ≤ valueLeIdeal w (d * d) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [mem_valueLeIdeal_iff] at *
  push_cast
  rw [map_mul]
  exact mul_le_mul' ha hb

def IsIntegralCoeffs {σ : Type*} (p : MvPolynomial σ Ω) : Prop := CoeffsMem w.integer p

theorem isIntegralCoeffs_iff {σ : Type*} {p : MvPolynomial σ Ω} : IsIntegralCoeffs w p ↔ ∀ d, w (p.coeff d) ≤ 1 :=
  forall_congr' fun _ => mem_integer_iff w

theorem eval_le_one_of_isIntegralCoeffs {σ : Type*} {p : MvPolynomial σ Ω} (h : IsIntegralCoeffs w p) {y : σ → Ω} (hy : ∀ j, w (y j) ≤ 1) :
    w (eval y p) ≤ 1 := (mem_integer_iff w).1 (eval_mem_of_coeffsMem h fun j => (mem_integer_iff w).2 (hy j))

theorem det_le_one_and_adjugate_le_one (M : Matrix (Fin n) (Fin n) Ω) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ ∀ i j, w (M.adjugate i j) ≤ 1 := by
  obtain ⟨h1, h2⟩ := det_mem_and_adjugate_mem (S := w.integer) M fun i j => (mem_integer_iff w).2 (h i j)
  exact ⟨(mem_integer_iff w).1 h1, fun i j => (mem_integer_iff w).1 (h2 i j)⟩

theorem eval_add_sub_linear_le_sq (G : MvPolynomial (Fin n) Ω) (hG : IsIntegralCoeffs w G) (y δ : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) (d : ℝ≥0) (hd : d ≤ 1) (hδ : ∀ j, w (δ j) ≤ d) :
    w (eval (y + δ) G - eval y G - ∑ j, eval y (pderiv j G) * δ j) ≤ d * d := by
  obtain ⟨G', rfl⟩ := exists_map_subtype_eq_of_coeffsMem hG
  let y' : Fin n → w.integer := fun j => ⟨y j, (mem_integer_iff w).2 (hy j)⟩
  let δ' : Fin n → w.integer := fun j => ⟨δ j, (mem_integer_iff w).2 ((hδ j).trans hd)⟩
  have h := valueLeIdeal_mul_le w d (Desingularization.HenselianFunctions.HenselLemma.aeval_add_sub_sum_pderiv_mul_mem_sq (valueLeIdeal w d) y' δ' (fun j => (mem_valueLeIdeal_iff w).2 (hδ j)) G')
  rw [mem_valueLeIdeal_iff] at h
  convert h using 2
  push_cast
  simp only [coe_aeval_eq_eval_map_subtype, pderiv_map]
  rfl

noncomputable def jacobian (G : Fin n → MvPolynomial (Fin n) Ω) (y : Fin n → Ω) : Matrix (Fin n) (Fin n) Ω :=
  Matrix.of fun i j => eval y (pderiv j (G i))

theorem det_jacobian_add_sub_le (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, IsIntegralCoeffs w (G i)) (y δ : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) (d : ℝ≥0) (hd : d ≤ 1) (hδ : ∀ j, w (δ j) ≤ d) :
    w ((jacobian G (y + δ)).det - (jacobian G y).det) ≤ d := by
  choose G' hG' using fun i => exists_map_subtype_eq_of_coeffsMem (hG i)
  let y' : Fin n → w.integer := fun j => ⟨y j, (mem_integer_iff w).2 (hy j)⟩
  let y2 : Fin n → w.integer := fun j => ⟨y j + δ j, (mem_integer_iff w).2 ((w.map_add _ _).trans
    (max_le (hy j) ((hδ j).trans hd)))⟩
  have h := Desingularization.HenselianFunctions.HenselLemma.det_jacobian_sub_mem (valueLeIdeal w d) G' y' y2
    (fun j => (mem_valueLeIdeal_iff w).2 (by simpa [y', y2] using hδ j))
  rw [mem_valueLeIdeal_iff] at h
  convert h using 2
  have e : ∀ z : Fin n → w.integer,
      jacobian G (fun j => (z j : Ω)) = w.integer.subtype.mapMatrix (Desingularization.HenselianFunctions.jacobian G' z) := by
    intro z
    ext i j
    simp only [jacobian, Desingularization.HenselianFunctions.jacobian, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Subring.coe_subtype, coe_aeval_eq_eval_map_subtype, ← pderiv_map, hG']
  show _ = w.integer.subtype (Desingularization.HenselianFunctions.jacobian G' y2).det - w.integer.subtype (Desingularization.HenselianFunctions.jacobian G' y').det
  rw [RingHom.map_det, RingHom.map_det, ← e, ← e]
  rfl

end Desingularization.SemistableReduction.ImmediateExtensions.MultivariateHensel
