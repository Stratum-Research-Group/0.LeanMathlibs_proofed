import Foliation.AllRanks.Local.Splitting.ConnectionLatticeStatements
import Foliation.AllRanks.Local.LieAndTame.SylvesterOperatorAndDeterminant

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Statement Matrix

section

section Norm
variable {Ω : Type u} [NormedField Ω]

theorem lt_nu_iff (a : Ω) (c : ℝ) : ((c : ℝ) : EReal) < addVal a ↔ ‖a‖ < Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp [addVal, Real.exp_pos]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    simp only [addVal, ha, if_false]
    rw [EReal.coe_lt_coe_iff, ← Real.log_lt_iff_lt_exp hpos]
    constructor <;> intro h <;> linarith

theorem le_nu_iff (a : Ω) (c : ℝ) : ((c : ℝ) : EReal) ≤ addVal a ↔ ‖a‖ ≤ Real.exp (-c) := by
  by_cases ha : a = 0
  · subst ha; simp [addVal, (Real.exp_pos _).le]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
    simp only [addVal, ha, if_false]
    rw [EReal.coe_le_coe_iff, ← Real.log_le_iff_le_exp hpos]
    constructor <;> intro h <;> linarith

def EntrywiseNormLT {m n : Type} (A : Matrix m n Ω) (ε : ℝ) : Prop := ∀ i j, ‖A i j‖ < ε

def EntrywiseNormLE {m n : Type} (A : Matrix m n Ω) (ε : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ ε

theorem entriesValueGt_iff_entrywiseNormLT {m n : Type} (A : Matrix m n Ω) (c : ℝ) : EntriesValueGt A ((c : ℝ) : EReal) ↔ EntrywiseNormLT A (Real.exp (-c)) := by
  simp only [EntriesValueGt, EntrywiseNormLT, lt_nu_iff]

theorem entriesValueGe_iff_entrywiseNormLE {m n : Type} (A : Matrix m n Ω) (c : ℝ) : EntriesValueGe A ((c : ℝ) : EReal) ↔ EntrywiseNormLE A (Real.exp (-c)) := by
  simp only [EntriesValueGe, EntrywiseNormLE, le_nu_iff]

end Norm

section Ultra
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i ∈ s, ‖f i‖ < ε) : ‖∑ i ∈ s, f i‖ < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i ∈ s, ‖f i‖ ≤ ε) : ‖∑ i ∈ s, f i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {m n p : Type} [Fintype n]

theorem entrywiseNormLT_isIntegralMatrix_mul {U : Matrix m n Ω} {A : Matrix n p Ω} {ε : ℝ} (hε : 0 < ε) (hU : IsIntegralMatrix U) (hA : EntrywiseNormLT A ε) :
    EntrywiseNormLT (U * A) ε := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_lt_of_forall_lt _ _ hε fun l _ => ?_
  rw [norm_mul]
  calc ‖U i l‖ * ‖A l j‖ ≤ 1 * ‖A l j‖ := mul_le_mul_of_nonneg_right (hU i l) (norm_nonneg _)
    _ < ε := by rw [_root_.one_mul]; exact hA l j

theorem entrywiseNormLT_mul_isIntegralMatrix {A : Matrix m n Ω} {W : Matrix n p Ω} {ε : ℝ} (hε : 0 < ε) (hA : EntrywiseNormLT A ε) (hW : IsIntegralMatrix W) :
    EntrywiseNormLT (A * W) ε := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_lt_of_forall_lt _ _ hε fun l _ => ?_
  rw [norm_mul]
  calc ‖A i l‖ * ‖W l j‖ ≤ ‖A i l‖ * 1 := mul_le_mul_of_nonneg_left (hW l j) (norm_nonneg _)
    _ < ε := by rw [_root_.mul_one]; exact hA i l

theorem entrywiseNormLE_isIntegralMatrix_mul {U : Matrix m n Ω} {A : Matrix n p Ω} {ε : ℝ} (hε : 0 ≤ ε) (hU : IsIntegralMatrix U) (hA : EntrywiseNormLE A ε) :
    EntrywiseNormLE (U * A) ε := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le _ _ hε fun l _ => ?_
  rw [norm_mul]
  calc ‖U i l‖ * ‖A l j‖ ≤ 1 * ‖A l j‖ := mul_le_mul_of_nonneg_right (hU i l) (norm_nonneg _)
    _ ≤ ε := by rw [_root_.one_mul]; exact hA l j

theorem entrywiseNormLE_mul_isIntegralMatrix {A : Matrix m n Ω} {W : Matrix n p Ω} {ε : ℝ} (hε : 0 ≤ ε) (hA : EntrywiseNormLE A ε) (hW : IsIntegralMatrix W) :
    EntrywiseNormLE (A * W) ε := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le _ _ hε fun l _ => ?_
  rw [norm_mul]
  calc ‖A i l‖ * ‖W l j‖ ≤ ‖A i l‖ * 1 := mul_le_mul_of_nonneg_left (hW l j) (norm_nonneg _)
    _ ≤ ε := by rw [_root_.mul_one]; exact hA i l

omit [Fintype n] in
theorem entrywiseNormLT_add {A B : Matrix m n Ω} {ε : ℝ} (hA : EntrywiseNormLT A ε) (hB : EntrywiseNormLT B ε) : EntrywiseNormLT (A + B) ε := fun i j =>
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hA i j) (hB i j))

omit [Fintype n] in
theorem entrywiseNormLE_add {A B : Matrix m n Ω} {ε : ℝ} (hA : EntrywiseNormLE A ε) (hB : EntrywiseNormLE B ε) : EntrywiseNormLE (A + B) ε := fun i j =>
  le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hA i j) (hB i j))

end Ultra

section Der
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem entrywiseDeriv_mul_leibniz {m n p : Type} [Fintype n] (D : Derivation k Ω Ω) (X : Matrix m n Ω) (Y : Matrix n p Ω) :
    entrywiseDeriv D (X * Y) = entrywiseDeriv D X * Y + X * entrywiseDeriv D Y := by
  ext i j
  simp only [entrywiseDeriv, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem gauge_factor {m n : Type} [Fintype n] [DecidableEq n] (D : Derivation k Ω Ω) (B P : Matrix n n Ω)
    (hP : IsUnit P.det) (C : Matrix m n Ω) :
    (entrywiseDeriv D (C * P) + C * P * B) * P⁻¹ = entrywiseDeriv D C + C * Statement.gaugeTransform D B P := by
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  rw [entrywiseDeriv_mul_leibniz, Statement.gaugeTransform]
  calc (entrywiseDeriv D C * P + C * entrywiseDeriv D P + C * P * B) * P⁻¹
      = entrywiseDeriv D C * (P * P⁻¹) + C * ((entrywiseDeriv D P + P * B) * P⁻¹) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = entrywiseDeriv D C + C * Statement.gaugeTransform D B P := by rw [h1, Matrix.mul_one, Statement.gaugeTransform]

theorem vecMul_injective_of_linearIndependent' {d q : ℕ} {E : Matrix (Fin d) (Fin q) Ω} (hE : LinearIndependent Ω E) {c c' : Fin d → Ω}
    (h : c ᵥ* E = c' ᵥ* E) : c = c' := by
  have h0 : ∑ i, (c - c') i • E i = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← Matrix.vecMul_eq_sum, h, sub_self]
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hE _ h0 i)

theorem mul_right_cancel_of_linearIndependent_rows {d q : ℕ} {E : Matrix (Fin d) (Fin q) Ω} (hE : LinearIndependent Ω E)
    {X Y : Matrix (Fin d) (Fin d) Ω} (h : X * E = Y * E) : X = Y := by
  funext i
  exact vecMul_injective_of_linearIndependent' hE (congrFun h i)

end Der

end

open Splitting

section L7a
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

variable (k Ω) in

theorem traceChangeOfBasis : TraceChangeOfBasis k Ω := by
  intro D q d B E E' A A' T hE hT hE' hA hA'
  have hdet : T.det ≠ 0 := hT.ne_zero
  have key : entrywiseDeriv D T + T * A = A' * T := by
    apply mul_right_cancel_of_linearIndependent_rows hE
    calc (entrywiseDeriv D T + T * A) * E = entrywiseDeriv D E' + E' * B := by
          rw [hE', entrywiseDeriv_mul_leibniz, Matrix.add_mul, Matrix.mul_assoc, ← hA]
          simp only [Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = A' * T * E := by rw [hA', hE', Matrix.mul_assoc]
  have hTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  have hA'eq : A' = entrywiseDeriv D T * T⁻¹ + T * A * T⁻¹ := by
    rw [← Matrix.add_mul, key, Matrix.mul_assoc, hTinv, Matrix.mul_one]
  have hmap : entrywiseDeriv D T = T.map D := rfl
  have hEL := LieAndTame.trace_map_derivation_mul_inv_eq_div_det k Ω D (Fin d) T hdet
  rw [hA'eq, Matrix.trace_add, hmap, hEL, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul T hT, Matrix.mul_one, add_comm]

end L7a

section

section Small
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem norm_apply_lt_of_nu_gt (D : Derivation k Ω Ω) (s' : ℝ)
    (hD : ∀ h : Ω, h ≠ 0 → addVal h + ((s' : ℝ) : EReal) < addVal (D h)) :
    ∀ u : Ω, ‖u‖ ≤ 1 → ‖D u‖ < Real.exp (-s') := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0; simp [Real.exp_pos]
  · rw [← lt_nu_iff]
    have h1 := hD u h0
    have hpos : 0 < ‖u‖ := norm_pos_iff.2 h0
    have hlog : Real.log ‖u‖ ≤ 0 := Real.log_nonpos hpos.le hu
    have hnu : addVal u = ((-Real.log ‖u‖ : ℝ) : EReal) := by simp only [addVal, h0, if_false]
    rw [hnu, ← EReal.coe_add] at h1
    refine lt_of_le_of_lt ?_ h1
    exact EReal.coe_le_coe_iff.2 (by linarith)

theorem norm_apply_le_of_nu_ge (D : Derivation k Ω Ω) (s' : ℝ)
    (hD : ∀ h : Ω, h ≠ 0 → addVal h + ((s' : ℝ) : EReal) ≤ addVal (D h)) :
    ∀ u : Ω, ‖u‖ ≤ 1 → ‖D u‖ ≤ Real.exp (-s') := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0; simp [(Real.exp_pos _).le]
  · rw [← le_nu_iff]
    have h1 := hD u h0
    have hpos : 0 < ‖u‖ := norm_pos_iff.2 h0
    have hlog : Real.log ‖u‖ ≤ 0 := Real.log_nonpos hpos.le hu
    have hnu : addVal u = ((-Real.log ‖u‖ : ℝ) : EReal) := by simp only [addVal, h0, if_false]
    rw [hnu, ← EReal.coe_add] at h1
    refine le_trans ?_ h1
    exact EReal.coe_le_coe_iff.2 (by linarith)

variable [IsUltrametricDist Ω]

theorem entrywiseDeriv_entrywiseNormLT (D : Derivation k Ω Ω) {ε : ℝ} (hD : ∀ u : Ω, ‖u‖ ≤ 1 → ‖D u‖ < ε)
    {m n : Type} {C : Matrix m n Ω} (hC : IsIntegralMatrix C) : EntrywiseNormLT (entrywiseDeriv D C) ε := fun i j => hD _ (hC i j)

theorem entrywiseDeriv_entrywiseNormLE (D : Derivation k Ω Ω) {ε : ℝ} (hD : ∀ u : Ω, ‖u‖ ≤ 1 → ‖D u‖ ≤ ε)
    {m n : Type} {C : Matrix m n Ω} (hC : IsIntegralMatrix C) : EntrywiseNormLE (entrywiseDeriv D C) ε := fun i j => hD _ (hC i j)

theorem latBasis_coord_bound {q d : ℕ} {P : Matrix (Fin q) (Fin q) Ω} (hP : IsUnit P.det)
    {M' : Submodule Ω (Fin q → Ω)} {E : Matrix (Fin d) (Fin q) Ω} (hE : IsLatticeInterBasis P M' E) (c : Fin d → Ω) :
    c = 0 ∨ ∃ j, ∀ l, ‖c l‖ ≤ ‖((c ᵥ* E) ᵥ* P⁻¹) j‖ := by
  classical
  obtain ⟨hmem, hli, _, hbas⟩ := hE
  have hwM : c ᵥ* E ∈ M' := by
    rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  by_cases hy0 : (c ᵥ* E) ᵥ* P⁻¹ = 0
  · left
    have hw0 : c ᵥ* E = 0 := by
      have h1 : ((c ᵥ* E) ᵥ* P⁻¹) ᵥ* P = c ᵥ* E := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P hP, Matrix.vecMul_one]
      rw [← h1, hy0, Matrix.zero_vecMul]
    have h2 : c ᵥ* E = (0 : Fin d → Ω) ᵥ* E := by rw [Matrix.zero_vecMul]; exact hw0
    exact vecMul_injective_of_linearIndependent' hli h2
  · right
    have hne : Nonempty (Fin q) := by
      by_contra h
      exact hy0 (funext fun j => (h ⟨j⟩).elim)
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ
      (fun j => ‖((c ᵥ* E) ᵥ* P⁻¹) j‖) Finset.univ_nonempty
    refine ⟨j0, ?_⟩
    have ha : ((c ᵥ* E) ᵥ* P⁻¹) j0 ≠ 0 := by
      intro h0; apply hy0; funext j
      have := hj0 j (Finset.mem_univ j)
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    have hM2 : (((c ᵥ* E) ᵥ* P⁻¹) j0)⁻¹ • (c ᵥ* E) ∈ M' := Submodule.smul_mem _ _ hwM
    have hL2 : MemRowLattice P ((((c ᵥ* E) ᵥ* P⁻¹) j0)⁻¹ • (c ᵥ* E)) := by
      intro j
      rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.2 ha), _root_.mul_one]
      exact hj0 j (Finset.mem_univ j)
    obtain ⟨c', hc', hc'eq⟩ := hbas _ hM2 hL2
    have hcc : c = ((c ᵥ* E) ᵥ* P⁻¹) j0 • c' := by
      apply vecMul_injective_of_linearIndependent' hli
      rw [Matrix.smul_vecMul, ← hc'eq, smul_smul, mul_inv_cancel₀ ha, one_smul]
    intro l
    rw [congrFun hcc l, Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖((c ᵥ* E) ᵥ* P⁻¹) j0‖ * ‖c' l‖ ≤ ‖((c ᵥ* E) ᵥ* P⁻¹) j0‖ * 1 :=
          mul_le_mul_of_nonneg_left (hc' l) (norm_nonneg _)
      _ = ‖((c ᵥ* E) ᵥ* P⁻¹) j0‖ := _root_.mul_one _

theorem latBasis_coord_lt {q d : ℕ} {P : Matrix (Fin q) (Fin q) Ω} (hP : IsUnit P.det)
    {M' : Submodule Ω (Fin q → Ω)} {E : Matrix (Fin d) (Fin q) Ω} (hE : IsLatticeInterBasis P M' E) {ε : ℝ} (hε : 0 < ε)
    (c : Fin d → Ω) (h : ∀ j, ‖((c ᵥ* E) ᵥ* P⁻¹) j‖ < ε) : ∀ l, ‖c l‖ < ε := by
  rcases latBasis_coord_bound hP hE c with h0 | ⟨j, hj⟩
  · intro l; rw [h0]; simpa using hε
  · exact fun l => lt_of_le_of_lt (hj l) (h j)

theorem latBasis_coord_le {q d : ℕ} {P : Matrix (Fin q) (Fin q) Ω} (hP : IsUnit P.det)
    {M' : Submodule Ω (Fin q → Ω)} {E : Matrix (Fin d) (Fin q) Ω} (hE : IsLatticeInterBasis P M' E) {ε : ℝ} (hε : 0 ≤ ε)
    (c : Fin d → Ω) (h : ∀ j, ‖((c ᵥ* E) ᵥ* P⁻¹) j‖ ≤ ε) : ∀ l, ‖c l‖ ≤ ε := by
  rcases latBasis_coord_bound hP hE c with h0 | ⟨j, hj⟩
  · intro l; rw [h0]; simpa using hε
  · exact fun l => le_trans (hj l) (h j)

theorem gauge_change {q : ℕ} (D : Derivation k Ω Ω) (B P Q : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det) :
    Statement.gaugeTransform D B Q = (entrywiseDeriv D (Q * P⁻¹) + (Q * P⁻¹) * Statement.gaugeTransform D B P) * (P * Q⁻¹) := by
  have hUP : Q * P⁻¹ * P = Q := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  calc Statement.gaugeTransform D B Q = (entrywiseDeriv D (Q * P⁻¹ * P) + Q * P⁻¹ * P * B) * Q⁻¹ := by rw [hUP, Statement.gaugeTransform]
    _ = (entrywiseDeriv D (Q * P⁻¹ * P) + Q * P⁻¹ * P * B) * P⁻¹ * (P * Q⁻¹) := by
        rw [Matrix.mul_assoc _ P⁻¹ (P * Q⁻¹), ← Matrix.mul_assoc P⁻¹ P Q⁻¹, Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
    _ = _ := by rw [gauge_factor D B P hP]

theorem stableSubspace_conn_mul_inv {q d : ℕ} (D : Derivation k Ω Ω) (B P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det)
    (E : Matrix (Fin d) (Fin q) Ω) (A : Matrix (Fin d) (Fin d) Ω) (hA : entrywiseDeriv D E + E * B = A * E) :
    A * (E * P⁻¹) = entrywiseDeriv D (E * P⁻¹) + (E * P⁻¹) * Statement.gaugeTransform D B P := by
  have hCP : E * P⁻¹ * P = E := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  rw [← gauge_factor D B P hP (E * P⁻¹), hCP, hA, Matrix.mul_assoc]

end Small
end

open Splitting

section L7b
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

variable (k Ω) in

theorem connMatrixValueGtOfLattice : ConnMatrixValueGtOfLattice k Ω := by
  intro hU D s' hD q B P hP hG
  have hε : 0 < Real.exp (-s') := Real.exp_pos _
  have hDs := norm_apply_lt_of_nu_gt D s' hD
  rw [entriesValueGt_iff_entrywiseNormLT] at hG
  refine ⟨fun Q _ hU1 hW => ?_, fun M' d E A hE hA => ?_⟩
  · rw [entriesValueGt_iff_entrywiseNormLT, gauge_change D B P Q hP]
    exact entrywiseNormLT_mul_isIntegralMatrix hε (entrywiseNormLT_add (entrywiseDeriv_entrywiseNormLT D hDs hU1) (entrywiseNormLT_isIntegralMatrix_mul hε hU1 hG)) hW
  · rw [entriesValueGt_iff_entrywiseNormLT]
    have hCint : IsIntegralMatrix (E * P⁻¹) := fun i j => hE.2.2.1 i j
    have h2 : EntrywiseNormLT (A * (E * P⁻¹)) (Real.exp (-s')) := by
      rw [stableSubspace_conn_mul_inv D B P hP E A hA]
      exact entrywiseNormLT_add (entrywiseDeriv_entrywiseNormLT D hDs hCint) (entrywiseNormLT_isIntegralMatrix_mul hε hCint hG)
    intro i l
    refine latBasis_coord_lt hP hE hε (A i) (fun j => ?_) l
    have h3 := h2 i j
    rw [Matrix.vecMul_vecMul]
    exact h3

variable (k Ω) in

theorem connMatrixValueGeOfLattice : ConnMatrixValueGeOfLattice k Ω := by
  intro hU D s' hD q B P hP hG
  have hε : 0 ≤ Real.exp (-s') := (Real.exp_pos _).le
  have hDs := norm_apply_le_of_nu_ge D s' hD
  rw [entriesValueGe_iff_entrywiseNormLE] at hG
  refine ⟨fun Q _ hU1 hW => ?_, fun M' d E A hE hA => ?_⟩
  · rw [entriesValueGe_iff_entrywiseNormLE, gauge_change D B P Q hP]
    exact entrywiseNormLE_mul_isIntegralMatrix hε (entrywiseNormLE_add (entrywiseDeriv_entrywiseNormLE D hDs hU1) (entrywiseNormLE_isIntegralMatrix_mul hε hU1 hG)) hW
  · rw [entriesValueGe_iff_entrywiseNormLE]
    have hCint : IsIntegralMatrix (E * P⁻¹) := fun i j => hE.2.2.1 i j
    have h2 : EntrywiseNormLE (A * (E * P⁻¹)) (Real.exp (-s')) := by
      rw [stableSubspace_conn_mul_inv D B P hP E A hA]
      exact entrywiseNormLE_add (entrywiseDeriv_entrywiseNormLE D hDs hCint) (entrywiseNormLE_isIntegralMatrix_mul hε hCint hG)
    intro i l
    refine latBasis_coord_le hP hE hε (A i) (fun j => ?_) l
    have h3 := h2 i j
    rw [Matrix.vecMul_vecMul]
    exact h3

end L7b

end Foliation.AllRanks.Local.Splitting
