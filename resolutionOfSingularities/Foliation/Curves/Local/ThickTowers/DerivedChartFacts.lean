import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset Polynomial

universe u

namespace Foliation.Curves.Local.ThickTowers
section

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem foldl_comp_eq_comp_foldl_comp_id {α : Type*} (g : α → α) (L : List (α → α)) :
    L.foldl (· ∘ ·) g = g ∘ L.foldl (· ∘ ·) id := by
  induction L generalizing g with
  | nil => rfl
  | cons f L ih =>
    simp only [List.foldl_cons]
    rw [ih (g ∘ f), ih (id ∘ f)]
    rfl

theorem foldl_comp_map_range_succ_eq_comp {α : Type*} (f : ℕ → α → α) (j n : ℕ) :
    ((List.range (n + 1)).map fun i => f (j + i)).foldl (· ∘ ·) id =
      f j ∘ ((List.range n).map fun i => f (j + 1 + i)).foldl (· ∘ ·) id := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons, foldl_comp_eq_comp_foldl_comp_id]
  have : ((fun i => f (j + i)) ∘ Nat.succ) = fun i => f (j + 1 + i) := by
    funext i; simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; omega
  rw [this, Nat.add_zero]
  rfl

variable [IsUltrametricDist Ω] {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem evalAlong_self_eq_id (d : T.Index → Ω × ℝ) (C : ℝ) (j : ℕ) : evalAlong F T d C j j = id := by
  unfold evalAlong; simp

theorem evalAlong_eq_blockEvalScaled_comp_evalAlong_succ (d : T.Index → Ω × ℝ) (C : ℝ) {j l : ℕ} (h : j < l) :
    evalAlong F T d C j l = blockEvalScaled F T d C j ∘ evalAlong F T d C (j + 1) l := by
  unfold evalAlong
  rw [show l - j = (l - (j + 1)) + 1 by omega, foldl_comp_map_range_succ_eq_comp]

theorem evalAlong_congr_of_eq_above (d d' : T.Index → Ω × ℝ) (C : ℝ) (j l : ℕ)
    (hd : ∀ p : T.Index, j ≤ p.1.val → d' p = d p) : evalAlong F T d' C j l = evalAlong F T d C j l := by
  unfold evalAlong
  congr 1
  apply List.map_congr_left
  intro i _
  funext h
  unfold blockEvalScaled
  by_cases hb : j + i < T.numBlocks
  · rw [dif_pos hb, dif_pos hb]
    have : blockData T d' ⟨j + i, hb⟩ = blockData T d ⟨j + i, hb⟩ := by
      unfold blockData
      have h1 : ∀ t, d' ⟨⟨j + i, hb⟩, t⟩ = d ⟨⟨j + i, hb⟩, t⟩ := fun t => hd _ (by simp)
      simp only [h1]
    rw [this]
  · rw [dif_neg hb, dif_neg hb]

theorem evalFrom_eq_evalLevel_comp_evalFrom_succ (c : TowerChart F T) {j : ℕ} (h : j < T.numBlocks) :
    c.evalFrom j = c.evalLevel j ∘ c.evalFrom (j + 1) := by
  unfold TowerChart.evalFrom
  rw [show T.numBlocks - j = (T.numBlocks - (j + 1)) + 1 by omega, foldl_comp_map_range_succ_eq_comp]

theorem evalFrom_eq_id_of_J_le (c : TowerChart F T) {j : ℕ} (h : T.numBlocks ≤ j) : c.evalFrom j = id := by
  unfold TowerChart.evalFrom
  rw [show T.numBlocks - j = 0 by omega]; simp

theorem set_subset_henselizationIn (C : Set Ω) : C ⊆ (henselizationIn k C : Set Ω) := by
  intro x hx
  unfold henselizationIn
  exact Algebra.mem_sInf.mpr fun H hH => hH.1 hx

theorem R_le_R_succ (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  rw [TowerChart.stageRing]
  split_ifs
  · exact set_subset_henselizationIn _ (Or.inl hx)
  · exact hx

theorem R_monotone (c : TowerChart F T) : Monotone c.stageRing := monotone_nat_of_le_succ (R_le_R_succ c)

theorem xpow_neg_mul_xpow_mul_cancel (hF : F.IsMonomialFrame) {C : ℝ} (hC : C ∈ divisibleValueGroup K) (z : Ω) :
    F.valuePow (-C) * (F.valuePow C * z) = z := by
  rw [xpow_neg hF hC, ← mul_assoc, inv_mul_cancel₀ (hF.valuePow_ne_zero C hC), one_mul]

theorem evalAlong_dat_eq_evalFrom_of_xpow_mul_mem_R (hF : F.IsMonomialFrame) (hL9 : ChartEvaluationProperties K F) (hT : T.IsBlockTower F) (c : TowerChart F T)
    (hc : c.IsTowerChart) {l : ℕ} (hl : l ≤ T.numBlocks) {h : Ω} {C : ℝ} (hC : C ∈ c.lattice) {j : ℕ} (hjl : j ≤ l)
    (H : ∀ j', j ≤ j' → j' ≤ l → F.valuePow C * evalAlong F T c.dataPairs C j' l h ∈ c.stageRing j') :
    evalAlong F T c.dataPairs C j l h = c.evalFrom j h := by
  obtain ⟨hL9i, -⟩ := hL9
  obtain ⟨hev, -⟩ := hL9i T hT c hc
  have hCG : C ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' c hc hC
  have hl' : F.valuePow C * h ∈ c.stageRing l := by
    have := H l hjl le_rfl
    rwa [evalAlong_self_eq_id] at this

  have htop : ∀ n i, T.numBlocks - i = n → l ≤ i → c.evalFrom i h = h := by
    intro n
    induction n with
    | zero => intro i hi _; rw [evalFrom_eq_id_of_J_le c (by omega)]; rfl
    | succ n ih =>
      intro i hi hli
      have hiJ : i < T.numBlocks := by omega
      rw [evalFrom_eq_evalLevel_comp_evalFrom_succ c hiJ, Function.comp_apply, ih (i + 1) (by omega) (by omega)]
      obtain ⟨hE, -, h3, -⟩ := hev ⟨i, hiJ⟩
      have hRi : F.valuePow C * h ∈ c.stageRing i := R_monotone c hli hl'
      have hRi1 : F.valuePow C * h ∈ c.stageRing (i + 1) := R_le_R_succ c i hRi
      rw [h3 h C hC hRi1, hE.2.1 _ hRi hRi1, xpow_neg_mul_xpow_mul_cancel hF hCG]
  have hdown : ∀ m, m ≤ l - j → evalAlong F T c.dataPairs C (l - m) l h = c.evalFrom (l - m) h := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, evalAlong_self_eq_id, htop _ l rfl le_rfl]; rfl
    | succ m ih =>
      intro hm
      have hi : l - (m + 1) < l := by omega
      have hiJ : l - (m + 1) < T.numBlocks := by omega
      have hi1 : l - (m + 1) + 1 = l - m := by omega
      rw [evalAlong_eq_blockEvalScaled_comp_evalAlong_succ _ _ hi, evalFrom_eq_evalLevel_comp_evalFrom_succ c hiJ, Function.comp_apply, Function.comp_apply, hi1,
        ih (by omega)]
      set z := c.evalFrom (l - m) h
      have hz : F.valuePow C * z ∈ c.stageRing (l - (m + 1) + 1) := by
        rw [hi1]; have := H (l - m) (by omega) (by omega); rwa [ih (by omega)] at this
      obtain ⟨-, h2, h3, -⟩ := hev ⟨l - (m + 1), hiJ⟩
      rw [h3 z C hC hz, h2 _ hz]
      unfold blockEvalScaled
      rw [dif_pos hiJ]
      rfl
  have := hdown (l - j) le_rfl
  rwa [show l - (l - j) = j by omega] at this

theorem isBaseField_L_of_isTower (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) (b : ℕ) : IsBaseField F (T.stageField F b) := by
  refine ⟨?_, T.L_mono F (Nat.zero_le b), T.L_le_Ka hF hT b⟩
  induction b with
  | zero => exact relAlgClosure_relAlgClosure _
  | succ b ih =>
    by_cases hb : b < T.numBlocks
    · rw [T.L_succ_of_lt F hb]; exact relAlgClosure_relAlgClosure _
    · rw [T.L_succ_of_not_lt F hb]; exact ih

theorem exists_fine_evalAlong_mem_Ad_and_normLeOneIn (hF : F.IsMonomialFrame) (hL9 : ChartEvaluationProperties K F) (hT : T.IsBlockTower F) {l : ℕ}
    (h : Ω) {C : ℝ} (hC : C ∈ divisibleValueGroup K) (hC0 : 0 ≤ C) (b : Fin T.numBlocks) (hbl : b.val < l)
    (d : T.Index → Ω × ℝ) (hOL : F.valuePow C * evalAlong F T d C (b.val + 1) l h ∈ normLeOneIn (T.stageField F (b.val + 1))) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ ρ₀ : ℝ, ∀ d' : T.Index → Ω × ℝ,
      (∀ p : T.Index, b.val < p.1.val → d' p = d p) →
      IsBlockData K (T.stageField F b) (T.generator b) (blockData T d' b) → IsFineForThresholds (T.stageField F b) (T.generator b) (blockData T d' b) g₀ ρ₀ →
      F.valuePow C * evalAlong F T d' C (b.val + 1) l h ∈ blockHenselization F (T.stageField F b) (T.generator b) (blockData T d' b) ∧
      F.valuePow C * evalAlong F T d' C b l h ∈ normLeOneIn (T.stageField F b) := by
  set h' := evalAlong F T d C (b.val + 1) l h with hh'
  have hx0 : F.valuePow C ≠ 0 := hF.valuePow_ne_zero C hC
  have hxL : ∀ m, F.valuePow C ∈ T.stageField F m := fun m =>
    T.L_mono F (Nat.zero_le m) (xpow_mem_frameFieldAlgClosure hF hC)
  have hnx : ‖F.valuePow C‖ = Real.exp (-C) := norm_xpow hF hC
  have hh'L : h' ∈ relAlgClosureAdjoin (T.stageField F b) (Set.range (T.generator b)) := by
    have hmem : h' ∈ T.stageField F (b.val + 1) := by
      have : h' = (F.valuePow C)⁻¹ * (F.valuePow C * h') := by field_simp
      rw [this]; exact mul_mem (inv_mem (hxL _)) hOL.1
    rwa [T.L_succ_of_lt F b.2] at hmem
  have hv : h' ≠ 0 → -addValReal h' ≤ C := by
    intro hne
    have h1 : ‖F.valuePow C * h'‖ ≤ 1 := hOL.2
    rw [norm_mul, hnx] at h1
    have hpos : 0 < ‖h'‖ := norm_pos_iff.mpr hne
    have h2 : ‖h'‖ ≤ Real.exp C := by
      have := Real.exp_pos C
      have h3 : Real.exp (-C) * Real.exp C = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-C)]
    unfold addValReal
    have := (Real.log_le_iff_le_exp hpos).mpr h2
    linarith
  obtain ⟨g0, hg0, rho0, H⟩ := hL9.2 (T.stageField F b) (isBaseField_L_of_isTower hF hT b) (T.generator b) (hT b) h' hh'L C hC hC0 hv
  refine ⟨g0, hg0, rho0, fun d' hdd' hdb hfine => ?_⟩
  have heq : evalAlong F T d' C (b.val + 1) l h = h' :=
    congrFun (evalAlong_congr_of_eq_above (F := F) d d' C (b.val + 1) l (fun p hp => hdd' p (by omega))) h
  obtain ⟨h1, h2, h3, -⟩ := H (blockData T d' b) hdb hfine
  refine ⟨by rw [heq]; exact h1, ?_⟩
  rw [evalAlong_eq_blockEvalScaled_comp_evalAlong_succ _ _ hbl, Function.comp_apply, heq]
  have hev : blockEvalScaled F T d' C b.val h' =
      F.valuePow (-C) * blockEvaluation F (T.stageField F b) (T.generator b) (blockData T d' b) (F.valuePow C * h') := by
    unfold blockEvalScaled; rw [dif_pos b.2]
  rw [hev]
  set z := F.valuePow (-C) * blockEvaluation F (T.stageField F b) (T.generator b) (blockData T d' b) (F.valuePow C * h')
  refine ⟨mul_mem (hxL _) h2, ?_⟩
  have hz : ‖z‖ ≤ Real.exp C := by
    have := (coe_le_nu_iff' z (-C)).mp (by simpa using h3)
    simpa using this
  rw [norm_mul, hnx]
  calc Real.exp (-C) * ‖z‖ ≤ Real.exp (-C) * Real.exp C :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem exists_derivation_eval_map_eq_mem_add_derivative_mul {A : Type*} [CommRing A] [Algebra k A] {E : Type*} [CommRing E]
    (φ : E →+* A) (D : Derivation k A A) (B : Subalgebra k A) (hφ : ∀ c, D (φ c) ∈ B)
    {x : A} (hx : x ∈ B) (P : E[X]) :
    ∃ s ∈ B, D ((P.map φ).eval x) = s + (P.map φ).derivative.eval x * D x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s, hs, e1⟩ := hp
    obtain ⟨s', hs', e2⟩ := hq
    refine ⟨s + s', add_mem hs hs', ?_⟩
    rw [Polynomial.map_add, eval_add, _root_.map_add, e1, e2, derivative_add, eval_add]; ring
  | monomial n c =>
    refine ⟨x ^ n * D (φ c), mul_mem (pow_mem hx n) (hφ c), ?_⟩
    rw [Polynomial.map_monomial, eval_monomial, derivative_monomial, eval_monomial, D.leibniz,
      D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem derivation_eval_map_eq_derivative_mul_of_kills_coeffs {A : Type*} [CommRing A] [Algebra k A] {E : Type*} [CommRing E]
    (φ : E →+* A) (D : Derivation k A A) (hφ : ∀ c, D (φ c) = 0) (x : A) (P : E[X]) :
    D ((P.map φ).eval x) = (P.map φ).derivative.eval x * D x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, eval_add, _root_.map_add, hp, hq, derivative_add, eval_add]; ring
  | monomial n c =>
    rw [Polynomial.map_monomial, eval_monomial, derivative_monomial, eval_monomial, D.leibniz,
      D.leibniz_pow, hφ c]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

section DerL
variable {L : IntermediateField k Ω}

theorem derivation_mem_of_mem_adjoin_of_gens_mem (θ : Derivation k L L) (S : Set Ω) (B : IntermediateField k Ω)
    (hBL : B ≤ L) (hSB : S ⊆ B) (hS : ∀ z : L, (z : Ω) ∈ S → ((θ z : L) : Ω) ∈ B) :
    ∀ z : L, (z : Ω) ∈ IntermediateField.adjoin k S → ((θ z : L) : Ω) ∈ B := by
  let M : IntermediateField k Ω :=
    { carrier := {z | z ∈ B ∧ ∀ hz : z ∈ L, ((θ ⟨z, hz⟩ : L) : Ω) ∈ B}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun hz => by
        have : (⟨a * b, hz⟩ : L) = ⟨a, hBL ha.1⟩ * ⟨b, hBL hb.1⟩ := rfl
        rw [this, θ.leibniz]
        simp only [smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
        exact add_mem (mul_mem ha.1 (hb.2 _)) (mul_mem hb.1 (ha.2 _))⟩
      one_mem' := ⟨one_mem B, fun hz => by
        have : (⟨1, hz⟩ : L) = 1 := rfl
        rw [this, θ.map_one_eq_zero]; exact zero_mem B⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun hz => by
        have : (⟨a + b, hz⟩ : L) = ⟨a, hBL ha.1⟩ + ⟨b, hBL hb.1⟩ := rfl
        rw [this, _root_.map_add]; exact add_mem (ha.2 _) (hb.2 _)⟩
      zero_mem' := ⟨zero_mem B, fun hz => by
        have : (⟨0, hz⟩ : L) = 0 := rfl
        rw [this, _root_.map_zero]; exact zero_mem B⟩
      algebraMap_mem' := fun c => ⟨B.algebraMap_mem c, fun hz => by
        have : (⟨algebraMap k Ω c, hz⟩ : L) = algebraMap k L c := rfl
        rw [this, θ.map_algebraMap]; exact zero_mem B⟩
      inv_mem' := fun a ha => ⟨inv_mem ha.1, fun hz => by
        have : (⟨a⁻¹, hz⟩ : L) = (⟨a, hBL ha.1⟩ : L)⁻¹ := rfl
        rw [this, θ.leibniz_inv]
        push_cast [smul_eq_mul]
        rw [neg_mul]
        exact neg_mem (mul_mem (pow_mem (inv_mem ha.1) 2) (ha.2 _))⟩ }
  have hle : IntermediateField.adjoin k S ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => ⟨hSB hs, fun hz => hS ⟨s, hz⟩ hs⟩
  exact fun z hz => (hle hz).2 z.2

theorem derivation_eq_zero_of_mem_adjoin_of_gens_killed (θ : Derivation k L L) (S : Set Ω) (hSL : S ⊆ L)
    (hS : ∀ z : L, (z : Ω) ∈ S → θ z = 0) :
    ∀ z : L, (z : Ω) ∈ IntermediateField.adjoin k S → θ z = 0 := by
  let M : IntermediateField k Ω :=
    { carrier := {z | z ∈ L ∧ ∀ hz : z ∈ L, θ ⟨z, hz⟩ = 0}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun hz => by
        have : (⟨a * b, hz⟩ : L) = ⟨a, ha.1⟩ * ⟨b, hb.1⟩ := rfl
        rw [this, θ.leibniz, ha.2, hb.2, smul_zero, smul_zero, add_zero]⟩
      one_mem' := ⟨one_mem L, fun hz => by
        have : (⟨1, hz⟩ : L) = 1 := rfl
        rw [this, θ.map_one_eq_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun hz => by
        have : (⟨a + b, hz⟩ : L) = ⟨a, ha.1⟩ + ⟨b, hb.1⟩ := rfl
        rw [this, _root_.map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨zero_mem L, fun hz => by
        have : (⟨0, hz⟩ : L) = 0 := rfl
        rw [this, _root_.map_zero]⟩
      algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, fun hz => by
        have : (⟨algebraMap k Ω c, hz⟩ : L) = algebraMap k L c := rfl
        rw [this, θ.map_algebraMap]⟩
      inv_mem' := fun a ha => ⟨inv_mem ha.1, fun hz => by
        have : (⟨a⁻¹, hz⟩ : L) = (⟨a, ha.1⟩ : L)⁻¹ := rfl
        rw [this, θ.leibniz_inv, ha.2, smul_zero]⟩ }
  have hle : IntermediateField.adjoin k S ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => ⟨hSL hs, fun hz => hS ⟨s, hz⟩ hs⟩
  exact fun z hz => (hle hz).2 z.2

theorem coe_eval_map_inclusion_eq_aeval {E : IntermediateField k Ω} (hEL : E ≤ L) (s : L) (Q : E[X]) :
    (((Q.map (IntermediateField.inclusion hEL).toRingHom).eval s : L) : Ω) = aeval (s : Ω) Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, eval_add, _root_.map_add, ← hp, ← hq]; rfl
  | monomial n c =>
    rw [Polynomial.map_monomial, eval_monomial, aeval_monomial]
    push_cast
    rfl

variable [CharZero Ω]

theorem derivation_mem_of_isAlgebraic_of_maps_base_into (θ : Derivation k L L) (E B : IntermediateField k Ω) (hEB : E ≤ B)
    (hBL : B ≤ L) (hθE : ∀ z : L, (z : Ω) ∈ E → ((θ z : L) : Ω) ∈ B) (s : L) (hsB : (s : Ω) ∈ B)
    (halg : IsAlgebraic E (s : Ω)) : ((θ s : L) : Ω) ∈ B := by
  have : CharZero E := (algebraMap E Ω).charZero
  have hEL : E ≤ L := hEB.trans hBL
  set φ : E →+* L := (IntermediateField.inclusion hEL).toRingHom with hφdef
  let Bs : Subalgebra k L := B.toSubalgebra.comap L.val
  have hφ : ∀ c, θ (φ c) ∈ Bs := fun c => hθE (φ c) (hEB.trans le_rfl c.2 |> fun h => by
    have : ((φ c : L) : Ω) = c := rfl
    rw [this]; exact c.2)
  obtain ⟨s0, hs0, heq⟩ := exists_derivation_eval_map_eq_mem_add_derivative_mul φ θ Bs hφ (x := s) hsB (minpoly E (s : Ω))
  have hint : IsIntegral E (s : Ω) := halg.isIntegral
  have hzero : (((minpoly E (s : Ω)).map φ).eval s) = 0 := by
    apply Subtype.ext
    rw [hφdef, coe_eval_map_inclusion_eq_aeval hEL s, minpoly.aeval]; rfl
  rw [hzero, _root_.map_zero] at heq
  have hsep : (minpoly E (s : Ω)).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hne : aeval (s : Ω) (derivative (minpoly E (s : Ω))) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval E (s : Ω))
  have hd : ((((minpoly E (s : Ω)).map φ).derivative.eval s : L) : Ω) =
      aeval (s : Ω) (derivative (minpoly E (s : Ω))) := by
    rw [Polynomial.derivative_map, hφdef, coe_eval_map_inclusion_eq_aeval hEL s]
  have heqΩ := congrArg (fun z : L => (z : Ω)) heq
  simp only [IntermediateField.coe_zero, IntermediateField.coe_add, IntermediateField.coe_mul,
    hd] at heqΩ
  have hθs : ((θ s : L) : Ω) = -(s0 : Ω) / aeval (s : Ω) (derivative (minpoly E (s : Ω))) := by
    rw [eq_div_iff hne]; linear_combination -heqΩ
  rw [hθs]
  exact div_mem (neg_mem hs0) (aeval_mem_of_le hEB hsB _)

theorem derivation_eq_zero_of_isAlgebraic_of_kills_base (θ : Derivation k L L) (E : IntermediateField k Ω) (hEL : E ≤ L)
    (hθE : ∀ z : L, (z : Ω) ∈ E → θ z = 0) (s : L) (halg : IsAlgebraic E (s : Ω)) : θ s = 0 := by
  have : CharZero E := (algebraMap E Ω).charZero
  set φ : E →+* L := (IntermediateField.inclusion hEL).toRingHom with hφdef
  have hφ : ∀ c, θ (φ c) = 0 := fun c => hθE (φ c) c.2
  have heq := derivation_eval_map_eq_derivative_mul_of_kills_coeffs φ θ hφ s (minpoly E (s : Ω))
  have hint : IsIntegral E (s : Ω) := halg.isIntegral
  have hzero : (((minpoly E (s : Ω)).map φ).eval s) = 0 := by
    apply Subtype.ext
    rw [hφdef, coe_eval_map_inclusion_eq_aeval hEL s, minpoly.aeval]; rfl
  rw [hzero, _root_.map_zero] at heq
  have hsep : (minpoly E (s : Ω)).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hne : aeval (s : Ω) (derivative (minpoly E (s : Ω))) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval E (s : Ω))
  have hd : ((((minpoly E (s : Ω)).map φ).derivative.eval s : L) : Ω) =
      aeval (s : Ω) (derivative (minpoly E (s : Ω))) := by
    rw [Polynomial.derivative_map, hφdef, coe_eval_map_inclusion_eq_aeval hEL s]
  have hne' : ((minpoly E (s : Ω)).map φ).derivative.eval s ≠ 0 := by
    intro h0; apply hne; rw [← hd, h0]; rfl
  exact (mul_eq_zero.mp heq.symm).resolve_left hne'

end DerL

theorem isBasisDerivation_basisDerivation_of_isChart (hL10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex : ∃ θ, c.IsBasisDerivation e θ := ((hL10 T hT c hc).1 e).exists
  unfold TowerChart.basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem basisDerivation_mem_L_R_of_basisIndexAtLevel_and_eq_zero_of_not_basisIndexAtLevel [CharZero Ω] (hF : F.IsMonomialFrame) (hB : TowerFieldsBasicFacts K F) (hL7 : ChartRingsRegularHenselisation K F)
    (hL9 : ChartEvaluationProperties K F) (hL10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    {l : ℕ} (hl : l ≤ T.numBlocks) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (s : T.stageField F T.numBlocks) :
    (BasisIndexAtLevel F T l e → ((s : Ω) ∈ T.stageField F l → ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ T.stageField F l) ∧
        ((s : Ω) ∈ c.stageRing l → ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing l)) ∧
      (¬ BasisIndexAtLevel F T l e → (s : Ω) ∈ T.stageField F l → c.basisDerivation e s = 0) := by
  have hbas := isBasisDerivation_basisDerivation_of_isChart hL10 hT c hc e
  have hLlJ : T.stageField F l ≤ T.stageField F T.numBlocks := T.L_mono F hl
  have hSL : c.coord '' {e' | BasisIndexAtLevel F T l e'} ⊆ T.stageField F l := by
    rintro _ ⟨e', he', rfl⟩; exact coord_mem_L hB hT c hc he'
  have hEL : levelCoordField c l ≤ T.stageField F l := IntermediateField.adjoin_le_iff.mpr hSL
  have halg : ∀ z : T.stageField F T.numBlocks, (z : Ω) ∈ T.stageField F l → IsAlgebraic (levelCoordField c l) (z : Ω) :=
    fun z hz => isAlgebraic_levelCoordField hF hB hT c hc hl hz
  refine ⟨fun he => ?_, fun hne hs => ?_⟩
  · have hθE : ∀ z : T.stageField F T.numBlocks, (z : Ω) ∈ levelCoordField c l → ((c.basisDerivation e z : T.stageField F T.numBlocks) : Ω) ∈ T.stageField F l := by
      refine derivation_mem_of_mem_adjoin_of_gens_mem (c.basisDerivation e) _ (T.stageField F l) hLlJ hSL ?_
      rintro z ⟨e', he', hze⟩
      rw [hbas e' z hze.symm]
      split_ifs
      · exact coord_mem_L hB hT c hc he
      · exact one_mem _
      · exact zero_mem _
    have hLpart : (s : Ω) ∈ T.stageField F l → ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ T.stageField F l := fun hs =>
      derivation_mem_of_isAlgebraic_of_maps_base_into (c.basisDerivation e) (levelCoordField c l) (T.stageField F l) hEL hLlJ hθE s hs (halg s hs)
    refine ⟨hLpart, fun hsR => ?_⟩
    have hRJL := (hL9.1 T hT c hc).2 l hl
    have hsL : (s : Ω) ∈ T.stageField F l := (((hL7 T hT c hc).2 l hl).1 hsR).1
    have hsJ : (s : Ω) ∈ c.stageRing T.numBlocks := R_monotone c hl hsR
    have hθJ : ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks := ((hL10 T hT c hc).2.1 e).1 s hsJ
    have : ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F l := ⟨hθJ, hLpart hsL⟩
    rw [hRJL] at this
    exact this
  · have hkill : ∀ z : T.stageField F T.numBlocks, (z : Ω) ∈ levelCoordField c l → c.basisDerivation e z = 0 := by
      refine derivation_eq_zero_of_mem_adjoin_of_gens_killed (c.basisDerivation e) _ (hSL.trans hLlJ) ?_
      rintro z ⟨e', he', hze⟩
      apply Subtype.ext
      rw [hbas e' z hze.symm, if_neg (by rintro rfl; exact hne he')]
      rfl
    exact derivation_eq_zero_of_isAlgebraic_of_kills_base (c.basisDerivation e) (levelCoordField c l) (hEL.trans hLlJ) hkill s (halg s hs)

set_option synthInstance.maxHeartbeats 400000 in
open IsLocalRing in
theorem coeff_mem_normLtOneInSubalgebra_of_sum_mem_msq (hL7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    {j : ℕ} (hj : j ≤ T.numBlocks) (g : Fin F.valueRank ⊕ T.Index → Ω) (hg : ∀ e, g e ∈ c.stageRing j)
    (hsum : (∑ i, g (.inl i) * c.monomial i +
        ∑ p ∈ univ.filter (fun p : T.Index => p.1.val < j), g (.inr p) * c.normalizedCoord p) ∈ idealSpanNormLtOneSq (c.stageRing j)) :
    (∀ i, g (.inl i) ∈ normLtOneInSubalgebra (c.stageRing j)) ∧ ∀ p : T.Index, p.1.val < j → g (.inr p) ∈ normLtOneInSubalgebra (c.stageRing j) := by
  obtain ⟨-, H⟩ := hL7 T hT c hc
  obtain ⟨-, hHens, hHsn, -, -, hReg, -, hspan, hdim, -⟩ := H j hj
  have := hReg
  have hdom := hHens.1

  have hmax : ∀ a : c.stageRing j, a ∈ maximalIdeal (c.stageRing j) ↔ ‖(a : Ω)‖ < 1 := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      by_contra hlt
      have h1 : ‖(a : Ω)‖ = 1 := le_antisymm (hdom.1 _ a.2) (not_lt.mp hlt)
      have ha0 : (a : Ω) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      exact hnu (isUnit_iff_exists_inv.mpr ⟨⟨(a : Ω)⁻¹, hdom.2 _ a.2 h1⟩,
        Subtype.ext (mul_inv_cancel₀ ha0)⟩)
    · intro hlt hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have h1 : ‖(a : Ω)‖ * ‖(b : Ω)‖ = 1 := by
        rw [← norm_mul]
        have := congrArg (fun z : c.stageRing j => (z : Ω)) hb
        simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
        rw [this, norm_one]
      have := hdom.1 _ b.2
      nlinarith [norm_nonneg (a : Ω), norm_nonneg (b : Ω)]
  have hxA : ∀ i, c.monomial i ∈ c.stageRing j := fun i =>
    hHsn.1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have huA : ∀ p : T.Index, p.1.val < j → c.normalizedCoord p ∈ c.stageRing j := fun p hp =>
    hHsn.1 (Algebra.subset_adjoin (Or.inr ⟨p, hp, rfl⟩))
  let ι := Fin F.valueRank ⊕ {p : T.Index // p.1.val < j}
  let fam : ι → c.stageRing j := Sum.elim (fun i => ⟨c.monomial i, hxA i⟩) (fun p => ⟨c.normalizedCoord p.1, huA p.1 p.2⟩)
  have hset : {s' : c.stageRing j | (∃ i, (s' : Ω) = c.monomial i) ∨ ∃ p : T.Index, p.1.val < j ∧ (s' : Ω) = c.normalizedCoord p} =
      Set.range fam := by
    ext s'
    constructor
    · rintro (⟨i, hi⟩ | ⟨p, hp, hpe⟩)
      · exact ⟨.inl i, Subtype.ext hi.symm⟩
      · exact ⟨.inr ⟨p, hp⟩, Subtype.ext hpe.symm⟩
    · rintro ⟨i | p, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨p.1, p.2, rfl⟩
  have hmax2 : ∀ a : c.stageRing j, a ∈ maximalIdeal (c.stageRing j) ↔ a ∈ Ideal.span (Set.range fam) := by
    intro a; rw [hmax, hspan, hset]
  have hfam_max : ∀ i, fam i ∈ maximalIdeal (c.stageRing j) := fun i =>
    (hmax2 _).mpr (Ideal.subset_span ⟨i, rfl⟩)
  let v : ι → CotangentSpace (c.stageRing j) := fun i => (maximalIdeal (c.stageRing j)).toCotangent ⟨fam i, hfam_max i⟩
  have hcot : ∀ (a : ι → c.stageRing j) (h : ∑ i, a i * fam i ∈ maximalIdeal (c.stageRing j)),
      (maximalIdeal (c.stageRing j)).toCotangent ⟨∑ i, a i * fam i, h⟩ = ∑ i, residue (c.stageRing j) (a i) • v i := by
    intro a h
    have : (⟨∑ i, a i * fam i, h⟩ : maximalIdeal (c.stageRing j)) =
        ∑ i, a i • (⟨fam i, hfam_max i⟩ : maximalIdeal (c.stageRing j)) := by
      apply Subtype.ext; simp [smul_eq_mul]
    rw [this, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  have hspanv : ⊤ ≤ Submodule.span (ResidueField (c.stageRing j)) (Set.range v) := by
    rintro w -
    obtain ⟨⟨m, hm⟩, rfl⟩ := (maximalIdeal (c.stageRing j)).toCotangent_surjective w
    have hm' := (hmax2 m).mp hm
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (c.stageRing j)).mp hm'
    have ha' : ∑ i, a i * fam i = m := by simpa [smul_eq_mul] using ha
    have hm2 : ∑ i, a i * fam i ∈ maximalIdeal (c.stageRing j) := ha' ▸ hm
    have : (⟨m, hm⟩ : maximalIdeal (c.stageRing j)) = ⟨∑ i, a i * fam i, hm2⟩ := Subtype.ext ha'.symm
    rw [this, hcot]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : Fintype.card ι = Module.finrank (ResidueField (c.stageRing j)) (CotangentSpace (c.stageRing j)) := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace (c.stageRing j)).mp hReg
    rw [hdim] at h1
    have h2 : Module.finrank (ResidueField (c.stageRing j)) (CotangentSpace (c.stageRing j)) =
        F.valueRank + Fintype.card {p : T.Index // p.1.val < j} := by exact_mod_cast h1
    rw [h2]
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
  have hli : LinearIndependent (ResidueField (c.stageRing j)) v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanv hfin
  obtain ⟨a0, ha0eq, ha0sq⟩ := hsum
  have hmI : idealSpanNormLtOne (c.stageRing j) = maximalIdeal (c.stageRing j) := by
    unfold idealSpanNormLtOne
    have : {a : c.stageRing j | ‖(a : Ω)‖ < 1} = (maximalIdeal (c.stageRing j) : Set (c.stageRing j)) := by
      ext a; exact (hmax a).symm
    rw [this, Ideal.span_eq]
  rw [hmI] at ha0sq
  let gA : ι → c.stageRing j := Sum.elim (fun i => ⟨g (.inl i), hg _⟩) (fun p => ⟨g (.inr p.1), hg _⟩)
  have hsumA : a0 = ∑ i, gA i * fam i := by
    apply Subtype.ext
    rw [ha0eq]
    have e1 : (∑ p ∈ univ.filter (fun p : T.Index => p.1.val < j), g (.inr p) * c.normalizedCoord p) =
        ∑ p : {p : T.Index // p.1.val < j}, g (.inr p.1) * c.normalizedCoord p.1 :=
      Finset.sum_subtype _ (fun p => by simp) _
    rw [e1]
    push_cast
    rw [Fintype.sum_sum_type]
    rfl
  have hm0 : ∑ i, gA i * fam i ∈ maximalIdeal (c.stageRing j) :=
    hsumA ▸ (Ideal.pow_le_self two_ne_zero ha0sq)
  have hz : (maximalIdeal (c.stageRing j)).toCotangent ⟨∑ i, gA i * fam i, hm0⟩ = 0 := by
    rw [Ideal.toCotangent_eq_zero]
    show ∑ i, gA i * fam i ∈ maximalIdeal (c.stageRing j) ^ 2
    rw [← hsumA]; exact ha0sq
  rw [hcot] at hz
  have hres := Fintype.linearIndependent_iff.mp hli _ hz
  have hgm : ∀ i, ‖(gA i : Ω)‖ < 1 := fun i =>
    (hmax _).mp ((IsLocalRing.residue_eq_zero_iff _).mp (hres i))
  exact ⟨fun i => ⟨hg _, hgm (.inl i)⟩, fun p hp => ⟨hg _, hgm (.inr ⟨p, hp⟩)⟩⟩

end

open ThickTowers in

theorem chartDerivedFacts_of_std_chartFacts {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K) : ChartDerivedFactsHold K F := by
  intro hS H
  have hF : F.IsMonomialFrame := hS.2
  have : CharZero k := hS.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hB := towerFieldsBasicFacts K F hS
  exact ⟨fun T hT c hc j hj g hg hsum => coeff_mem_normLtOneInSubalgebra_of_sum_mem_msq H.truncations_regularLocal hT c hc hj g hg hsum,
    fun T hT c hc l hl e s => basisDerivation_mem_L_R_of_basisIndexAtLevel_and_eq_zero_of_not_basisIndexAtLevel hF hB H.truncations_regularLocal H.eval_dynamic H.logDerivations_free hT c hc hl e s,
    fun T hT l _ h _ C hC hC0 _ b hb d _ hOL => exists_fine_evalAlong_mem_Ad_and_normLeOneIn hF H.eval_dynamic hT h hC hC0 b hb d hOL,
    fun T hT c hc l hl h _ C hC _ _ j hjl H' => evalAlong_dat_eq_evalFrom_of_xpow_mul_mem_R hF H.eval_dynamic hT c hc hl hC hjl H'⟩

end Foliation.Curves.Local.ThickTowers
