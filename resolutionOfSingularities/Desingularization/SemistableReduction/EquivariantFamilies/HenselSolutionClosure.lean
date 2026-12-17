import Desingularization.SemistableReduction.EquivariantFamilies.HenselianValues
import Desingularization.HenselianFunctions.UnitBallHenselSolution
open MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
universe u

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

def normLeIdeal (S : Subring F) (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) : Ideal S where
  carrier := {x | ‖(x : F)‖ ≤ t}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simpa using ht
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) (hS _ c.2)).trans hx

theorem mem_normLeIdeal {S : Subring F} {hS : ∀ x ∈ S, ‖x‖ ≤ 1} {t : ℝ} {ht : 0 ≤ t} {x : S} :
    x ∈ normLeIdeal S hS t ht ↔ ‖(x : F)‖ ≤ t := Iff.rfl

theorem normLeIdeal_pow_le (S : Subring F) (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    normLeIdeal S hS t ht ^ n ≤ normLeIdeal S hS (t ^ n) (pow_nonneg ht n) := by
  induction n with
  | zero => intro x _; show ‖(x : F)‖ ≤ t ^ 0; simpa using hS _ x.2
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have h1 := ih hx
    have h2 : ‖(y : F)‖ ≤ t := hy
    change ‖((x * y : S) : F)‖ ≤ t ^ (n + 1)
    rw [Subring.coe_mul, norm_mul, pow_succ]
    exact mul_le_mul (mem_normLeIdeal.1 h1) h2 (norm_nonneg _) (pow_nonneg ht n)

theorem coe_aeval_subring {A : Type*} [CommRing A] (S : Subring F) [Algebra A S] (π : A →+* F)
    (h : ∀ a, ((algebraMap A S a : S) : F) = π a) {m : ℕ} (y : Fin m → S)
    (P : MvPolynomial (Fin m) A) : ((aeval y P : S) : F) = eval₂ π (fun i => (y i : F)) P := by
  have e : π = (S.subtype).comp (algebraMap A S) := RingHom.ext fun a => (h a).symm
  rw [e, aeval_def]
  exact eval₂_comp_left S.subtype _ _ _

end

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]
  [CompleteSpace F] {I : Ideal A}

theorem exists_isHenselSolution_mem_of_isClosed (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (S : Subring F)
    (hSc : IsClosed (S : Set F)) (hπS : ∀ a, π a ∈ S) :
    ∃ y : Fin p.m → F, p.IsHenselSolution π y ∧ ∀ i, y i ∈ S := by
  classical
  let S' : Subring F := S ⊓ Desingularization.HenselianFunctions.IsHenselianFunction.unitBall F
  have hS'1 : ∀ x ∈ S', ‖x‖ ≤ 1 := fun x hx => hx.2
  have hS'c : IsClosed (S' : Set F) := by
    have : (S' : Set F) = (S : Set F) ∩ {x | ‖x‖ ≤ 1} := rfl
    rw [this]; exact hSc.inter (isClosed_le continuous_norm continuous_const)
  let π' : A →+* S' := π.codRestrict S' fun a => ⟨hπS a, hπ.1 a⟩
  let _ : Algebra A S' := π'.toAlgebra
  have hal : ∀ a, ((algebraMap A S' a : S') : F) = π a := fun _ => rfl
  let y₀ : Fin p.m → S' := fun i => algebraMap A S' (p.y₀ i)
  have hmap : ∀ P : MvPolynomial (Fin p.m) A, aeval y₀ P = algebraMap A S' (aeval p.y₀ P) :=
    fun P => aeval_algebraMap_apply S' p.y₀ P
  let r : NNReal := Finset.univ.sup fun i => ‖π (aeval p.y₀ (p.G i))‖₊
  have hr1 : (r : ℝ) < 1 := by
    have : r < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => by
      rw [← NNReal.coe_lt_coe]; simpa using hπ.2 _ (p.hG i)
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hGr : ∀ i, ‖π (aeval p.y₀ (p.G i))‖ ≤ r := fun i => by
    have := Finset.le_sup (f := fun i => ‖π (aeval p.y₀ (p.G i))‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  have hdet : (Desingularization.HenselianFunctions.jacobian p.G y₀).det = algebraMap A S' (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det := by
    rw [RingHom.map_det]; congr 1; ext i j
    simp only [Desingularization.HenselianFunctions.jacobian, RingHom.mapMatrix_apply, Matrix.map_apply, hmap]
  have hu₀ : IsUnit (Desingularization.HenselianFunctions.jacobian p.G y₀).det := by
    obtain ⟨u, hu⟩ := p.hJ
    have h1 : ‖π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det - 1‖ < 1 := by simpa using hπ.2 _ hu
    have hx1 : ‖π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one h1
    have hxS : (π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det)⁻¹ ∈ S :=
      Desingularization.AbsorbingWords.ContinuousExtensionToClosure.inv_mem_of_isClosed_of_norm_one_sub_lt hSc (S.mul_mem (hπS u) (hπS _)) (by rwa [norm_sub_rev])
    have hx0 : π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det ≠ 0 := by
      intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    have hmem : π u * (π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det)⁻¹ ∈ S' := ⟨S.mul_mem (hπS u) hxS, by
      show ‖π u * (π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det)⁻¹‖ ≤ 1
      rw [norm_mul, norm_inv, hx1, inv_one, mul_one]; exact hπ.1 u⟩
    rw [hdet]
    refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
    show π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det * (π u * (π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det)⁻¹) = 1
    rw [← mul_assoc, mul_comm (π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det), mul_inv_cancel₀ hx0]
  obtain ⟨y, hy⟩ := Desingularization.HenselianFunctions.HenselLemma.exists_newton_sequence (normLeIdeal S' hS'1 r hr0) p.G _ hu₀ y₀
    (by rw [sub_self]; exact Ideal.zero_mem _)
    (fun i => by rw [mem_normLeIdeal, hmap, hal]; exact hGr i)
  have hP : ∀ n (x : S'), x ∈ normLeIdeal S' hS'1 r hr0 ^ n → ‖(x : F)‖ ≤ (r : ℝ) ^ n :=
    fun n x hx => normLeIdeal_pow_le S' hS'1 r hr0 n hx
  have hle : ∀ n, (r : ℝ) ^ (n + 1) ≤ (r : ℝ) ^ n := fun n =>
    pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ n)
  have hC : ∀ i, CauchySeq fun n => (y n i : F) := fun i =>
    cauchySeq_of_le_geometric (r : ℝ) 1 hr1 fun n => by
      rw [dist_eq_norm, one_mul, norm_sub_rev]
      have := hP _ _ ((hy n).2.2 i)
      push_cast at this
      exact this.trans (hle n)
  choose L hL using fun i => cauchySeq_tendsto_of_complete (hC i)
  refine ⟨L, ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · have hLL : Filter.Tendsto (fun n => fun j => (y n j : F)) Filter.atTop (nhds L) :=
      tendsto_pi_nhds.2 hL
    have hc := ((MvPolynomial.continuous_eval (map π (p.G i))).tendsto L).comp hLL
    have ht : Filter.Tendsto (fun n => eval₂ π (fun j => (y n j : F)) (p.G i)) Filter.atTop
        (nhds (eval₂ π L (p.G i))) := by
      simpa [Function.comp_def, MvPolynomial.eval_map] using hc
    have h0 : Filter.Tendsto (fun n => eval₂ π (fun j => (y n j : F)) (p.G i)) Filter.atTop
        (nhds 0) := by
      refine squeeze_zero_norm (a := fun n => (r : ℝ) ^ n) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
      rw [← coe_aeval_subring S' π hal]
      exact (hP _ _ ((hy n).1 i)).trans (hle n)
    exact tendsto_nhds_unique ht h0
  · have hb : ∀ n, ‖(y n i : F) - π (p.y₀ i)‖ ≤ r := fun n => by
      have := (hy n).2.1 i
      rw [mem_normLeIdeal] at this
      push_cast at this
      exact this
    exact lt_of_le_of_lt (le_of_tendsto ((hL i).sub tendsto_const_nhds).norm
      (Filter.Eventually.of_forall hb)) hr1
  · exact (hS'c.mem_of_tendsto (hL i) (Filter.Eventually.of_forall fun n => (y n i).2)).1

theorem isHenselSolution_mem_of_isClosed (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (S : Subring F)
    (hSc : IsClosed (S : Set F)) (hπS : ∀ a, π a ∈ S) (y : Fin p.m → F) (hy : p.IsHenselSolution π y)
    (i : Fin p.m) : y i ∈ S := by
  obtain ⟨y', hy', hS⟩ := exists_isHenselSolution_mem_of_isClosed p π hπ S hSc hπS
  rw [(Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ).unique hy hy']
  exact hS i

end

section
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure
open scoped NNReal
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {N : ℕ} {U₁ : MvPolynomial (Fin N) v'.integer}
  {U : MvPolynomial (Fin N) K}

theorem eval₂_restrictPoint_eq_evalAtPoint (hU : U = map v'.integer.subtype U₁) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    eval₂ (FormalFlows.restrictPoint Q v'.integer) c U₁ = evalAtPoint Q c U := by
  subst hU; rw [evalAtPoint_apply, eval₂_map]; rfl

theorem pointWithInverseDenominator_X_none (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    pointWithInverseDenominator v' U₁ Q c (X none) = (eval₂ (FormalFlows.restrictPoint Q v'.integer) c U₁)⁻¹ := by simp [pointWithInverseDenominator]

theorem pointWithInverseDenominator_X_some (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (i : Fin N) :
    pointWithInverseDenominator v' U₁ Q c (X (some i)) = c i := by simp [pointWithInverseDenominator]

theorem pointWithInverseDenominator_C (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (r : v'.integer) :
    pointWithInverseDenominator v' U₁ Q c (C r) = Q r := by simp [pointWithInverseDenominator, FormalFlows.restrictPoint]

theorem pointWithInverseDenominator_rename_some (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    pointWithInverseDenominator v' U₁ Q c (rename some U₁) = eval₂ (FormalFlows.restrictPoint Q v'.integer) c U₁ := by
  simp only [pointWithInverseDenominator, coe_eval₂Hom, eval₂_rename]; rfl

theorem isAdmissible_pointWithInverseDenominator (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v U Q c) :
    Desingularization.HenselianFunctions.IsAdmissible (idealMaxAndInverseDenominator v' U₁) (pointWithInverseDenominator v' U₁ Q c) := by
  have hE : eval₂ (FormalFlows.restrictPoint Q v'.integer) c U₁ = evalAtPoint Q c U := eval₂_restrictPoint_eq_evalAtPoint hU Q c
  have hb : ∀ a, ‖pointWithInverseDenominator v' U₁ Q c a‖ ≤ 1 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [pointWithInverseDenominator_C, h.norm_Q, hv]; exact r.2
    | add p q hp hq =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
    | mul_X p o hp =>
      rw [map_mul, norm_mul]
      refine mul_le_one₀ hp (norm_nonneg _) ?_
      cases o with
      | none => rw [pointWithInverseDenominator_X_none, hE, norm_inv, h.norm_U, inv_one]
      | some i => rw [pointWithInverseDenominator_X_some]; exact h.norm_c i
  refine ⟨hb, fun a ha => ?_⟩
  let J : Ideal (MvPolynomial (Option (Fin N)) v'.integer) :=
    { carrier := {a | ‖pointWithInverseDenominator v' U₁ Q c a‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c' x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb c')) hx }
  have hJ : idealMaxAndInverseDenominator v' U₁ ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show ‖pointWithInverseDenominator v' U₁ Q c (C r)‖ < 1
      rw [pointWithInverseDenominator_C, h.norm_Q, hv]; exact hr
    · show ‖pointWithInverseDenominator v' U₁ Q c (X none * rename some U₁ - 1)‖ < 1
      have h0 : eval₂ (FormalFlows.restrictPoint Q v'.integer) c U₁ ≠ 0 := by rw [hE]; exact h.evalAtPoint_ne_zero
      rw [map_sub, map_mul, pointWithInverseDenominator_X_none, pointWithInverseDenominator_rename_some, inv_mul_cancel₀ h0, map_one, sub_self,
        norm_zero]
      exact one_pos
  exact hJ ha

variable {P₀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem pointWithInverseDenominator_mem_rangeClosure (hU : U = map v'.integer.subtype U₁) (h₀ : IsAdmissible v U P₀ c₀) (a) :
    pointWithInverseDenominator v' U₁ P₀ c₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero) := by
  induction a using MvPolynomial.induction_on with
  | C r => rw [pointWithInverseDenominator_C]; exact apply_mem_rangeClosure h₀ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]; refine mul_mem hp ?_
    cases o with
    | none =>
      rw [pointWithInverseDenominator_X_none, eval₂_restrictPoint_eq_evalAtPoint hU]
      exact mem_rangeClosure_of_mul_pow_eq P₀ c₀ h₀.evalAtPoint_ne_zero 1 1 (by rw [pow_one, inv_mul_cancel₀ h₀.evalAtPoint_ne_zero, map_one])
    | some i => rw [pointWithInverseDenominator_X_some]; exact parameter_mem_rangeClosure h₀ i

noncomputable def basePointToClosure (hU : U = map v'.integer.subtype U₁) (h₀ : IsAdmissible v U P₀ c₀) :
    MvPolynomial (Option (Fin N)) v'.integer →+* Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero) :=
  (pointWithInverseDenominator v' U₁ P₀ c₀).codRestrict _ (pointWithInverseDenominator_mem_rangeClosure hU h₀)

theorem evalOnClosure_comp_basePointToClosure (hU : U = map v'.integer.subtype U₁) (h₀ : IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀)
    (h : IsAdmissible v U Q c) : (evalOnClosure h₀ g₀ h).comp (basePointToClosure hU h₀) = pointWithInverseDenominator v' U₁ Q c := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · have e : basePointToClosure hU h₀ (C r) = ⟨P₀ r, apply_mem_rangeClosure h₀ r⟩ := Subtype.ext (pointWithInverseDenominator_C P₀ c₀ r)
    rw [RingHom.comp_apply, e, evalOnClosure_algHom, pointWithInverseDenominator_C]
  · cases o with
    | some i =>
      have e : basePointToClosure hU h₀ (X (some i)) = ⟨c₀ i, parameter_mem_rangeClosure h₀ i⟩ := Subtype.ext (pointWithInverseDenominator_X_some P₀ c₀ i)
      rw [RingHom.comp_apply, e, evalOnClosure_coord, pointWithInverseDenominator_X_some]
    | none =>
      set x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero) := ⟨evalAtPoint P₀ c₀ U, evalAtPoint_mem_rangeClosure P₀ c₀ h₀.evalAtPoint_ne_zero U⟩
      have hx : evalOnClosure h₀ g₀ h x = evalAtPoint Q c U := by
        have := evalOnClosure_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) U)
        simp only [awayLift_algebraMap] at this
        exact this
      have e1 : basePointToClosure hU h₀ (X none) * x = 1 := Subtype.ext (by
        change pointWithInverseDenominator v' U₁ P₀ c₀ (X none) * evalAtPoint P₀ c₀ U = 1
        rw [pointWithInverseDenominator_X_none, eval₂_restrictPoint_eq_evalAtPoint hU, inv_mul_cancel₀ h₀.evalAtPoint_ne_zero])
      have e2 := congrArg (evalOnClosure h₀ g₀ h) e1
      rw [map_mul, map_one, hx] at e2
      rw [RingHom.comp_apply, eq_inv_of_mul_eq_one_left e2, pointWithInverseDenominator_X_none, eval₂_restrictPoint_eq_evalAtPoint hU]

theorem exists_evalOnClosure_eq_isHenselianFunction (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {g} (hg : Desingularization.HenselianFunctions.IsHenselianFunction (idealMaxAndInverseDenominator v' U₁) g) :
    ∃ x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero), (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = g (pointWithInverseDenominator v' U₁ P₀ c₀) ∧
      ∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : IsAdmissible v U Q c),
        evalOnClosure h₀ g₀ h x = g (pointWithInverseDenominator v' U₁ Q c) := by
  obtain ⟨a₀, p, z, -, hz⟩ := hg
  have hπ₀ := isAdmissible_pointWithInverseDenominator hv hU h₀
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p (pointWithInverseDenominator v' U₁ P₀ c₀) hπ₀
  have hyT := isHenselSolution_mem_of_isClosed p _ hπ₀ _ (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (pointWithInverseDenominator_mem_rangeClosure hU h₀) y hy
  let y' : Fin p.m → Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero) := fun i => ⟨y i, hyT i⟩
  have hsub : (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero)).subtype.comp (basePointToClosure hU h₀) = pointWithInverseDenominator v' U₁ P₀ c₀ :=
    RingHom.ext fun _ => rfl
  have key : ∀ w, eval₂ (pointWithInverseDenominator v' U₁ P₀ c₀) y w = ((eval₂ (basePointToClosure hU h₀) y' w : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ) := fun w => by
    have := eval₂_comp_left (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero)).subtype (basePointToClosure hU h₀) y' w
    rw [hsub] at this
    exact this.symm
  refine ⟨eval₂ (basePointToClosure hU h₀) y' z, by rw [hz _ hπ₀ y hy, key], fun Q c h => ?_⟩
  set E := evalOnClosure h₀ g₀ h
  have hE := evalOnClosure_comp_basePointToClosure hU h₀ g₀ h
  have keyE : ∀ w, E (eval₂ (basePointToClosure hU h₀) y' w) = eval₂ (pointWithInverseDenominator v' U₁ Q c) (fun i => E (y' i)) w :=
    fun w => by rw [eval₂_comp_left, hE]; rfl
  have hsol : p.IsHenselSolution (pointWithInverseDenominator v' U₁ Q c) (fun i => E (y' i)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← keyE]
      have : eval₂ (basePointToClosure hU h₀) y' (p.G i) = 0 := Subtype.ext (by rw [← key]; exact hy.1 i)
      rw [this, map_zero]
    · have e : pointWithInverseDenominator v' U₁ Q c (p.y₀ i) = E (basePointToClosure hU h₀ (p.y₀ i)) := by
        rw [← hE]; rfl
      rw [e, ← map_sub]
      exact lt_of_le_of_lt (norm_evalOnClosure_le h₀ g₀ h _) (hy.2 i)
  rw [hz _ (isAdmissible_pointWithInverseDenominator hv hU h) _ hsol, keyE]

theorem isHenselianFunction_apply_mem_rangeClosure (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {g} (hg : Desingularization.HenselianFunctions.IsHenselianFunction (idealMaxAndInverseDenominator v' U₁) g) :
    g (pointWithInverseDenominator v' U₁ P₀ c₀) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero) := by
  obtain ⟨x, hx, -⟩ := exists_evalOnClosure_eq_isHenselianFunction hv hU h₀ g₀ hg
  rw [← hx]; exact x.2

theorem evalOnClosure_isHenselianFunction_apply (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {g} (hg : Desingularization.HenselianFunctions.IsHenselianFunction (idealMaxAndInverseDenominator v' U₁) g)
    (hx : g (pointWithInverseDenominator v' U₁ P₀ c₀) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAtPoint_ne_zero)) (h : IsAdmissible v U Q c) :
    evalOnClosure h₀ g₀ h ⟨_, hx⟩ = g (pointWithInverseDenominator v' U₁ Q c) := by
  obtain ⟨x, hx', hE⟩ := exists_evalOnClosure_eq_isHenselianFunction hv hU h₀ g₀ hg
  have : x = ⟨_, hx⟩ := Subtype.ext hx'
  rw [← this, hE]

end

end Desingularization.SemistableReduction.EquivariantActions.TransportedPoint
