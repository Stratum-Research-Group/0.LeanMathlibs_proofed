import Desingularization.SemistableReduction.ValuedFields.MultivariateHensel.NewtonIteration
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.MultivariateNewton

section
variable {Ω : Type u} [Field Ω] {n : ℕ}

def coefficient (S : Subring Ω) {σ : Type*} (p : MvPolynomial σ Ω) : Prop := ∀ d, p.coeff d ∈ S

theorem exists_lift {S : Subring Ω} {σ : Type*} {p : MvPolynomial σ Ω} (h : coefficient S p) :
    ∃ p' : MvPolynomial σ S, map S.subtype p' = p := by
  obtain ⟨p', hp⟩ := (mem_range_map_iff_coeffs_subset (f := S.subtype) (x := p)).2 (by
    intro c hc
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, h d⟩, rfl⟩)
  exact ⟨p', hp⟩

theorem coeff_map {S : Subring Ω} {σ : Type*} (p' : MvPolynomial σ S) : coefficient S (map S.subtype p') :=
  fun d => by rw [MvPolynomial.coeff_map]; exact (p'.coeff d).2

theorem coeff_pderiv {S : Subring Ω} {σ : Type*} {p : MvPolynomial σ Ω} (h : coefficient S p) (j : σ) :
    coefficient S (pderiv j p) := by
  obtain ⟨p', rfl⟩ := exists_lift h
  rw [pderiv_map]
  exact coeff_map _

theorem coe_eval {S : Subring Ω} {σ : Type*} (p' : MvPolynomial σ S) (y : σ → S) :
    ((eval y p' : S) : Ω) = eval (fun j => (y j : Ω)) (map S.subtype p') := by
  rw [eval_map]
  show S.subtype (eval₂ (RingHom.id S) y p') = _
  rw [eval₂_comp_left]
  rfl

theorem coe_aeval {S : Subring Ω} {σ : Type*} (p' : MvPolynomial σ S) (y : σ → S) :
    ((aeval y p' : S) : Ω) = eval (fun j => (y j : Ω)) (map S.subtype p') := by
  rw [← coe_eval]
  rfl

theorem eval_mem_valuationSubring {S : Subring Ω} {σ : Type*} {p : MvPolynomial σ Ω} (h : coefficient S p) {y : σ → Ω}
    (hy : ∀ j, y j ∈ S) : eval y p ∈ S :=
  eval_mem (fun i _ => h i) hy

theorem jacobian_entry_mem {S : Subring Ω} (M : Matrix (Fin n) (Fin n) Ω) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S ∧ ∀ i j, M.adjugate i j ∈ S := by
  let M' : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = S.subtype.mapMatrix M' := by ext; rfl
  rw [hM, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨(M'.det).2, fun i j => (M'.adjugate i j).2⟩

end

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

theorem mem_integers {x : Ω} : x ∈ w.integer ↔ w x ≤ 1 := w.mem_integer_iff x

def jacobianDeterminant (d : ℝ≥0) : Ideal w.integer where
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
    exact (mul_le_mul' ((mem_integers w).1 c.2) hx).trans (by simp)

theorem jacobianDet_mem {d : ℝ≥0} {x : w.integer} : x ∈ jacobianDeterminant w d ↔ w (x : Ω) ≤ d := Iff.rfl

theorem jacobianDet_mul (d : ℝ≥0) : jacobianDeterminant w d * jacobianDeterminant w d ≤ jacobianDeterminant w (d * d) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [jacobianDet_mem] at *
  push_cast
  rw [map_mul]
  exact mul_le_mul' ha hb

def closedUnitBall {σ : Type*} (p : MvPolynomial σ Ω) : Prop := coefficient w.integer p

theorem valuation_le_one_iff {σ : Type*} {p : MvPolynomial σ Ω} : closedUnitBall w p ↔ ∀ d, w (p.coeff d) ≤ 1 :=
  forall_congr' fun _ => mem_integers w

theorem valuation_eval_le {σ : Type*} {p : MvPolynomial σ Ω} (h : closedUnitBall w p) {y : σ → Ω} (hy : ∀ j, w (y j) ≤ 1) :
    w (eval y p) ≤ 1 := (mem_integers w).1 (eval_mem_valuationSubring h fun j => (mem_integers w).2 (hy j))

theorem jacobian_entry_le (M : Matrix (Fin n) (Fin n) Ω) (h : ∀ i j, w (M i j) ≤ 1) :
    w M.det ≤ 1 ∧ ∀ i j, w (M.adjugate i j) ≤ 1 := by
  obtain ⟨h1, h2⟩ := jacobian_entry_mem (S := w.integer) M fun i j => (mem_integers w).2 (h i j)
  exact ⟨(mem_integers w).1 h1, fun i j => (mem_integers w).1 (h2 i j)⟩

theorem taylor_remainder_le (G : MvPolynomial (Fin n) Ω) (hG : closedUnitBall w G) (y δ : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) (d : ℝ≥0) (hd : d ≤ 1) (hδ : ∀ j, w (δ j) ≤ d) :
    w (eval (y + δ) G - eval y G - ∑ j, eval y (pderiv j G) * δ j) ≤ d * d := by
  obtain ⟨G', rfl⟩ := exists_lift hG
  let y' : Fin n → w.integer := fun j => ⟨y j, (mem_integers w).2 (hy j)⟩
  let δ' : Fin n → w.integer := fun j => ⟨δ j, (mem_integers w).2 ((hδ j).trans hd)⟩
  have h := jacobianDet_mul w d (HenselSystems.MultivariateHensel.aeval_add_sub_taylor_linear_mem_sq (jacobianDeterminant w d) y' δ' (fun j => (jacobianDet_mem w).2 (hδ j)) G')
  rw [jacobianDet_mem] at h
  convert h using 2
  push_cast
  simp only [coe_aeval, pderiv_map]
  rfl

noncomputable def jacobianMatrix (G : Fin n → MvPolynomial (Fin n) Ω) (y : Fin n → Ω) : Matrix (Fin n) (Fin n) Ω :=
  Matrix.of fun i j => eval y (pderiv j (G i))

theorem jacobianDet_lipschitz (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, closedUnitBall w (G i)) (y δ : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) (d : ℝ≥0) (hd : d ≤ 1) (hδ : ∀ j, w (δ j) ≤ d) :
    w ((jacobianMatrix G (y + δ)).det - (jacobianMatrix G y).det) ≤ d := by
  choose G' hG' using fun i => exists_lift (hG i)
  let y' : Fin n → w.integer := fun j => ⟨y j, (mem_integers w).2 (hy j)⟩
  let y2 : Fin n → w.integer := fun j => ⟨y j + δ j, (mem_integers w).2 ((w.map_add _ _).trans
    (max_le (hy j) ((hδ j).trans hd)))⟩
  have h := HenselSystems.MultivariateHensel.det_jacobian_sub_det_jacobian_mem (jacobianDeterminant w d) G' y' y2
    (fun j => (jacobianDet_mem w).2 (by simpa [y', y2] using hδ j))
  rw [jacobianDet_mem] at h
  convert h using 2
  have e : ∀ z : Fin n → w.integer,
      jacobianMatrix G (fun j => (z j : Ω)) = w.integer.subtype.mapMatrix (HenselSystems.jacobian G' z) := by
    intro z
    ext i j
    simp only [jacobianMatrix, HenselSystems.jacobian, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Subring.coe_subtype, coe_aeval, ← pderiv_map, hG']
  show _ = w.integer.subtype (HenselSystems.jacobian G' y2).det - w.integer.subtype (HenselSystems.jacobian G' y').det
  rw [RingHom.map_det, RingHom.map_det, ← e, ← e]
  rfl

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.MultivariateNewton
