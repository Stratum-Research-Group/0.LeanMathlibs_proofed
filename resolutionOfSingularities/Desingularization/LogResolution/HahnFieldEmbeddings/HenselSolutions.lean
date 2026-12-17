import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianValues
import Desingularization.HenselianFunctions.UnitBallHenselSolution
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
open MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.ClosureEvaluation
universe u

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

def normLEIdeal (S : Subring F) (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) : Ideal S where
  carrier := {x | ‖(x : F)‖ ≤ t}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simpa using ht
  smul_mem' := fun c x hx => by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) (hS _ c.2)).trans hx

theorem mem_normLEIdeal {S : Subring F} {hS : ∀ x ∈ S, ‖x‖ ≤ 1} {t : ℝ} {ht : 0 ≤ t} {x : S} :
    x ∈ normLEIdeal S hS t ht ↔ ‖(x : F)‖ ≤ t := Iff.rfl

theorem normLEIdeal_pow_le (S : Subring F) (hS : ∀ x ∈ S, ‖x‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    normLEIdeal S hS t ht ^ n ≤ normLEIdeal S hS (t ^ n) (pow_nonneg ht n) := by
  induction n with
  | zero => intro x _; show ‖(x : F)‖ ≤ t ^ 0; simpa using hS _ x.2
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have h1 := ih hx
    have h2 : ‖(y : F)‖ ≤ t := hy
    change ‖((x * y : S) : F)‖ ≤ t ^ (n + 1)
    rw [Subring.coe_mul, norm_mul, pow_succ]
    exact mul_le_mul (mem_normLEIdeal.1 h1) h2 (norm_nonneg _) (pow_nonneg ht n)

theorem coe_aeval_eq_eval₂ {A : Type*} [CommRing A] (S : Subring F) [Algebra A S] (π : A →+* F)
    (h : ∀ a, ((algebraMap A S a : S) : F) = π a) {m : ℕ} (y : Fin m → S)
    (P : MvPolynomial (Fin m) A) : ((aeval y P : S) : F) = eval₂ π (fun i => (y i : F)) P := by
  have e : π = (S.subtype).comp (algebraMap A S) := RingHom.ext fun a => (h a).symm
  rw [e, aeval_def]
  exact eval₂_comp_left S.subtype _ _ _

end

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]
  [CompleteSpace F] {I : Ideal A}

theorem exists_isHenselSolution_forall_mem_of_isClosed (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (S : Subring F)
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
  obtain ⟨y, hy⟩ := Desingularization.HenselianFunctions.HenselLemma.exists_newton_sequence (normLEIdeal S' hS'1 r hr0) p.G _ hu₀ y₀
    (by rw [sub_self]; exact Ideal.zero_mem _)
    (fun i => by rw [mem_normLEIdeal, hmap, hal]; exact hGr i)
  have hP : ∀ n (x : S'), x ∈ normLEIdeal S' hS'1 r hr0 ^ n → ‖(x : F)‖ ≤ (r : ℝ) ^ n :=
    fun n x hx => normLEIdeal_pow_le S' hS'1 r hr0 n hx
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
      rw [← coe_aeval_eq_eval₂ S' π hal]
      exact (hP _ _ ((hy n).1 i)).trans (hle n)
    exact tendsto_nhds_unique ht h0
  · have hb : ∀ n, ‖(y n i : F) - π (p.y₀ i)‖ ≤ r := fun n => by
      have := (hy n).2.1 i
      rw [mem_normLEIdeal] at this
      push_cast at this
      exact this
    exact lt_of_le_of_lt (le_of_tendsto ((hL i).sub tendsto_const_nhds).norm
      (Filter.Eventually.of_forall hb)) hr1
  · exact (hS'c.mem_of_tendsto (hL i) (Filter.Eventually.of_forall fun n => (y n i).2)).1

theorem mem_of_isHenselSolution (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (S : Subring F)
    (hSc : IsClosed (S : Set F)) (hπS : ∀ a, π a ∈ S) (y : Fin p.m → F) (hy : p.IsHenselSolution π y)
    (i : Fin p.m) : y i ∈ S := by
  obtain ⟨y', hy', hS⟩ := exists_isHenselSolution_forall_mem_of_isClosed p π hπ S hSc hπS
  rw [(Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ).unique hy hy']
  exact hS i

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem tsum_mem_of_isClosed {ι : Type*} {S : Subring F} (hS : IsClosed (S : Set F)) {f : ι → F}
    (hf : ∀ i, f i ∈ S) : ∑' i, f i ∈ S := by
  by_cases h : Summable f
  · exact hS.mem_of_tendsto h.hasSum (Filter.Eventually.of_forall fun s => S.sum_mem fun i _ => hf i)
  · rw [tsum_eq_zero_of_not_summable h]; exact S.zero_mem

theorem eval₂_mem {σ A : Type*} [CommRing A] {S : Subring F} (π : A →+* F) (hπ : ∀ a, π a ∈ S) (w : σ → F)
    (hw : ∀ i, w i ∈ S) (p : MvPolynomial σ A) : eval₂ π w p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact hπ a
  | add p q hp hq => rw [eval₂_add]; exact S.add_mem hp hq
  | mul_X p i hp => rw [eval₂_mul, eval₂_X]; exact S.mul_mem hp (hw i)

theorem map_tsum_of_norm_le {ι : Type*} {S : Subring F} (E : S →+* F) (hE : ∀ x, ‖E x‖ ≤ ‖(x : F)‖) (f : ι → S)
    (hf : Summable fun i => (f i : F)) (hm : ∑' i, (f i : F) ∈ S) :
    E ⟨∑' i, (f i : F), hm⟩ = ∑' i, E (f i) := by
  have hS' : HasSum f ⟨_, hm⟩ :=
    (Topology.IsInducing.subtypeVal.hasSum_iff (g := S.subtype) f ⟨_, hm⟩).1 hf.hasSum
  have hc : Continuous E := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact hE _
  exact ((hS'.map E hc).tsum_eq).symm

theorem summable_mul_prod_pow_of_norm_lt_one {n : ℕ} (a : (Fin n →₀ ℕ) → F) (ha : ∀ d, ‖a d‖ ≤ 1) (w : Fin n → F)
    (hw : ∀ i, ‖w i‖ < 1) : Summable fun d => a d * ∏ i, w i ^ d i := by
  classical
  let R : NNReal := Finset.univ.sup fun i => ‖w i‖₊
  have hR1 : (R : ℝ) < 1 := by
    have : R < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => by
      rw [← NNReal.coe_lt_coe]; simpa using hw i
    exact_mod_cast this
  have hR : ∀ i, ‖w i‖ ≤ R := fun i => by
    have := Finset.le_sup (f := fun i => ‖w i‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have h1 : Filter.Tendsto (fun d : Fin n →₀ ℕ => (R : ℝ) ^ (∑ b, d b)) Filter.cofinite (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one R.2 hR1).comp (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.tendsto_sum_degree_cofinite_atTop n)
  refine squeeze_zero_norm (fun d => ?_) h1
  have := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (ha d) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.norm_monomialValue_le w R hR d) zero_le_one
  rw [one_mul] at this; exact this

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall in
lemma exists_common_zero_mem_of_isClosed {m : ℕ} {c : Fin m → F} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (H : Fin m → (Fin m → F) → F) (vh : Fin m → F)
    (hg : ∀ j, IsGoodOnBall c R (H j) (vh j) (fun a => if j = a then 1 else 0)) (hv : ∀ j, ‖vh j‖ ≤ R)
    (Z : Set (Fin m → F)) (hZ : IsClosed Z) (hcZ : c ∈ Z)
    (hTZ : ∀ w ∈ Z, (fun j => w j - H j w) ∈ Z) :
    ∃ y ∈ Z, ‖y - c‖ ≤ R ∧ ∀ j, H j y = 0 := by
  let S := Metric.closedBall c R ∩ Z
  have hS : ∀ w : Fin m → F, w ∈ S ↔ ‖w - c‖ ≤ R ∧ w ∈ Z := fun w => by
    simp [S, dist_eq_norm]
  let T : (Fin m → F) → (Fin m → F) := fun w j => w j - H j w
  have hT : ∀ w, ‖w - c‖ ≤ R → ‖T w - c‖ ≤ R := fun w hw => by
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun j => ?_
    have e := (hg j).2.2.2 w c hw (by simpa using hR0)
    simp [Finset.sum_ite_eq] at e
    have hc : ‖H j c‖ ≤ R := by
      have := (hg j).2.2.1 c (by simpa using hR0)
      have h' : H j c = (H j c - vh j) + vh j := by ring
      rw [h']; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le this (hv j)
    have : T w j - c j = -(H j w - H j c - (w j - c j)) - H j c := by simp only [T]; ring
    rw [Pi.sub_apply, this]
    refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sub_le_of_le ?_ hc
    rw [norm_neg]; exact e.trans (by nlinarith [norm_nonneg (w - c)])
  have hL : ∀ w w', ‖w - c‖ ≤ R → ‖w' - c‖ ≤ R → ‖T w - T w'‖ ≤ R * ‖w - w'‖ := fun w w' hw hw' => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR0 (norm_nonneg _))).2 fun j => ?_
    have e := (hg j).2.2.2 w w' hw hw'
    simp [Finset.sum_ite_eq] at e
    have : T w j - T w' j = -(H j w - H j w' - (w j - w' j)) := by simp only [T]; ring
    rw [Pi.sub_apply, this, norm_neg]; exact e
  have : CompleteSpace S := (Metric.isClosed_closedBall.inter hZ).completeSpace_coe
  let T' : S → S := fun w => ⟨T w, (hS _).2 ⟨hT w ((hS _).1 w.2).1, hTZ w ((hS _).1 w.2).2⟩⟩
  have hK : ContractingWith ⟨R, hR0⟩ T' := by
    refine ⟨by exact_mod_cast hR1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, dist_eq_norm, T']
    exact hL x y ((hS _).1 x.2).1 ((hS _).1 y.2).1
  obtain ⟨y, hy, -⟩ := hK.exists_fixedPoint (⟨c, (hS c).2 ⟨by simpa using hR0, hcZ⟩⟩ : S) (edist_ne_top _ _)
  refine ⟨y, ((hS _).1 y.2).2, ((hS _).1 y.2).1, fun j => ?_⟩
  have := congrArg (fun z : S => (z : Fin m → F) j) hy
  simp only [T', T] at this
  linear_combination -this

end

section
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem seriesValue_mem_of_isClosed (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) {S : Subring F} (hS : IsClosed (S : Set F))
    (hπS : ∀ a, π a ∈ S) (w : Fin P.m → F) (hw : ∀ i, w i ∈ S) (l : Fin P.r) : P.seriesValue π w l ∈ S :=
  tsum_mem_of_isClosed hS fun d => S.mul_mem (hπS _) (S.prod_mem fun i _ => S.pow_mem (hw _) _)

theorem mem_of_isSolutionAt (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) (hπ : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible I π) (S : Subring F)
    (hSc : IsClosed (S : Set F)) (hπS : ∀ a, π a ∈ S) (y : Fin P.m → F) (hy : P.IsSolutionAt π y) (i : Fin P.m) :
    y i ∈ S := by
  classical
  set c : Fin P.m → F := fun a => π (P.y₀ a) with hc
  let M : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun j a => residualDerivative P a (P.G j)
  let J₀ : Matrix (Fin P.m) (Fin P.m) F := π.mapMatrix M
  obtain ⟨u, hu⟩ := P.hJ
  have hu' : u * M.det - 1 ∈ I := hu
  have hdet : J₀.det = π M.det := (RingHom.map_det π M).symm
  have hdet1 : 1 ≤ ‖J₀.det‖ := by
    have h1 := one_le_norm_of_norm_sub_one_lt_one (x := π u * π M.det) (by
      have := hπ.2 _ hu'; simpa using this)
    rw [norm_mul] at h1
    rw [hdet]; nlinarith [hπ.1 u, norm_nonneg (π M.det)]
  have hdet0 : J₀.det ≠ 0 := fun h => by rw [h, norm_zero] at hdet1; linarith
  have hunit : IsUnit J₀.det := isUnit_iff_ne_zero.2 hdet0
  set N := J₀⁻¹ with hN
  have hJ₀ : ∀ i j, ‖J₀ i j‖ ≤ 1 := fun i j => hπ.1 _
  have hNb : ∀ i j, ‖N i j‖ ≤ 1 := fun i j => by
    rw [hN, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv,
      Matrix.adjugate_apply]
    have h2 : ‖(J₀.updateRow j (Pi.single i 1)).det‖ ≤ 1 := norm_det_le_one _ fun a b => by
      rw [Matrix.updateRow_apply]; split_ifs
      · rw [Pi.single_apply]; split_ifs <;> simp
      · exact hJ₀ a b
    calc ‖J₀.det‖⁻¹ * ‖(J₀.updateRow j (Pi.single i 1)).det‖ ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ hdet1) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hdetS : ∀ Mx : Matrix (Fin P.m) (Fin P.m) F, (∀ a b, Mx a b ∈ S) → Mx.det ∈ S := fun Mx hMx => by
    rw [Matrix.det_apply]
    exact S.sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (S.prod_mem fun a _ => hMx _ _) _
  have hinvS : J₀.det⁻¹ ∈ S := by
    have h1 : ‖π u * π M.det - 1‖ < 1 := by simpa using hπ.2 _ hu'
    have hxS : (π u * π M.det)⁻¹ ∈ S :=
      Desingularization.AbsorbingWords.ContinuousExtensionToClosure.inv_mem_of_isClosed_of_norm_one_sub_lt hSc (S.mul_mem (hπS u) (hπS _)) (by rwa [norm_sub_rev])
    have hx0 : π u * π M.det ≠ 0 := by rw [← hdet]; exact mul_ne_zero (fun h0 => by
      rw [h0, zero_mul, zero_sub, norm_neg, norm_one] at h1; exact lt_irrefl _ h1) hdet0
    have e : J₀.det⁻¹ = π u * (π u * π M.det)⁻¹ := by
      rw [hdet, mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hx0), one_mul]
    rw [e]; exact S.mul_mem (hπS u) hxS
  have hNS : ∀ i j, N i j ∈ S := fun i j => by
    rw [hN, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
    refine S.mul_mem hinvS (hdetS _ fun a b => ?_)
    rw [Matrix.updateRow_apply]; split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hπS _
  let Hk : Fin P.m → (Fin P.m → F) → F := fun k w => eval₂ π (Sum.elim w (P.seriesValue π w)) (P.G k)
  let Hh : Fin P.m → (Fin P.m → F) → F := fun j w => ∑ k, N j k * Hk k w
  let vh : Fin P.m → F := fun j => ∑ k, N j k * π (aeval (residuePoint P) (P.G k))
  have key : ∀ R : ℝ, 0 < R → R < 1 → (∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R) →
      (∀ k, ‖π (aeval (residuePoint P) (P.G k))‖ ≤ R) →
      (∀ j, IsGoodOnBall c R (Hh j) (vh j) (fun a => if j = a then 1 else 0)) ∧ ∀ j, ‖vh j‖ ≤ R := by
    intro R hR0 hR1 harg hval
    refine ⟨fun j => ?_, fun j => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sum_le_of_le _ _ hR0.le fun k _ => by simpa using Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (hNb j k) (hval k) zero_le_one⟩
    have h := isGoodOnBall_sum hR0.le Finset.univ (fun k w => N j k * Hk k w) (fun k => N j k * π (aeval (residuePoint P) (P.G k)))
      (fun k a => N j k * π (residualDerivative P a (P.G k)) + π (aeval (residuePoint P) (P.G k)) * 0) fun k _ =>
        isGoodOnBall_mul hR0.le hR1.le (isGoodOnBall_const hR0.le (N j k) (hNb j k)) (isGoodOnBall_eval₂_seriesValue P π hπ hR0 hR1 harg (P.G k))
    convert h using 1
    funext a
    have := congrFun (congrFun (Matrix.nonsing_inv_mul J₀ hunit) j) a
    rw [← hN, Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    simp [J₀, M]
  have hzero : ∀ y, (∀ j, Hh j y = 0) ↔ ∀ k, Hk k y = 0 := fun y => by
    constructor
    · intro h
      have e : (fun k => Hk k y) = J₀.mulVec (N.mulVec fun k => Hk k y) := by
        rw [Matrix.mulVec_mulVec, hN, Matrix.mul_nonsing_inv J₀ hunit, Matrix.one_mulVec]
      have e2 : N.mulVec (fun k => Hk k y) = 0 := funext fun j => h j
      intro k
      have := congrFun e k
      rw [e2, Matrix.mulVec_zero] at this
      exact this
    · intro h j; simp [Hh, h]
  obtain ⟨R₀, hR₀a, hR₀b, hR₀c⟩ := exists_half_le_lt_one_forall_le
    (fun s : (Σ l : Fin P.r, Fin (P.n l)) ⊕ Fin P.m => Sum.elim (fun li : (Σ l : Fin P.r, Fin (P.n l)) =>
      ‖π (P.y₀ (P.arg li.1 li.2))‖) (fun k => ‖π (aeval (residuePoint P) (P.G k))‖) s)
    (fun s => by
      rcases s with ⟨l, i⟩ | k
      · exact hπ.2 _ (P.harg l i)
      · exact hπ.2 _ (P.hG k))
  have hpos : 0 < R₀ := by linarith
  obtain ⟨hg0, hv0⟩ := key R₀ hpos hR₀b (fun l i => hR₀c (Sum.inl ⟨l, i⟩)) (fun k => hR₀c (Sum.inr k))
  let Z : Set (Fin P.m → F) := {w | ∀ i, w i ∈ S}
  have hZ : IsClosed Z := by
    have : Z = ⋂ i, (fun w : Fin P.m → F => w i) ⁻¹' (S : Set F) := by ext w; simp [Z]
    rw [this]; exact isClosed_iInter fun i => hSc.preimage (continuous_apply i)
  have hTZ : ∀ w ∈ Z, (fun j => w j - Hh j w) ∈ Z := fun w hw j =>
    S.sub_mem (hw j) (S.sum_mem fun k _ => S.mul_mem (hNS j k)
      (eval₂_mem π hπS _ (fun x => by
        rcases x with a | l
        · exact hw a
        · exact seriesValue_mem_of_isClosed P π hSc hπS w hw l) _))
  obtain ⟨y', hy'Z, hy', hy'0⟩ := exists_common_zero_mem_of_isClosed hpos.le hR₀b Hh vh hg0 hv0 Z hZ (fun a => hπS _) hTZ
  have hsol' : P.IsSolutionAt π y' := ⟨(hzero y').1 hy'0, fun a => by
    have := (norm_apply_le (y' - c) a).trans_lt (lt_of_le_of_lt hy' hR₀b); simpa [hc] using this⟩
  rw [(existsUnique_isSolutionAt_of_isAdmissible P π hπ).unique hy hsol']
  exact hy'Z i

end

section
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure
open scoped NNReal
variable {k K κ : Type u} [Field k] [Field K] {γg : Subfield K} [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {N : ℕ} {U₁ : MvPolynomial (Fin N) v'.integer}
  {U : MvPolynomial (Fin N) K}

theorem eval₂_restrictPoint_eq_evalAt (hU : U = map v'.integer.subtype U₁) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    eval₂ (PushedBall.restrictPoint Q v'.integer) c U₁ = evalAt Q c U := by
  subst hU; rw [evalAt_eq_eval₂, eval₂_map]; rfl

theorem pointAway_X_none (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    pointAway v' U₁ Q c (X none) = (eval₂ (PushedBall.restrictPoint Q v'.integer) c U₁)⁻¹ := by simp [pointAway]

theorem pointAway_X_some (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (i : Fin N) :
    pointAway v' U₁ Q c (X (some i)) = c i := by simp [pointAway]

theorem pointAway_C (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (r : v'.integer) :
    pointAway v' U₁ Q c (C r) = Q r := by simp [pointAway, PushedBall.restrictPoint]

theorem pointAway_rename_some (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    pointAway v' U₁ Q c (rename some U₁) = eval₂ (PushedBall.restrictPoint Q v'.integer) c U₁ := by
  simp only [pointAway, coe_eval₂Hom, eval₂_rename]; rfl

theorem isAdmissible_pointAway (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U Q c) :
    Desingularization.HenselianFunctions.IsAdmissible (residueIdealAway v' U₁) (pointAway v' U₁ Q c) := by
  have hE : eval₂ (PushedBall.restrictPoint Q v'.integer) c U₁ = evalAt Q c U := eval₂_restrictPoint_eq_evalAt hU Q c
  have hb : ∀ a, ‖pointAway v' U₁ Q c a‖ ≤ 1 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [pointAway_C, h.norm_Q, hv]; exact r.2
    | add p q hp hq =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
    | mul_X p o hp =>
      rw [map_mul, norm_mul]
      refine mul_le_one₀ hp (norm_nonneg _) ?_
      cases o with
      | none => rw [pointAway_X_none, hE, norm_inv, h.norm_U, inv_one]
      | some i => rw [pointAway_X_some]; exact h.norm_c i
  refine ⟨hb, fun a ha => ?_⟩
  let J : Ideal (MvPolynomial (Option (Fin N)) v'.integer) :=
    { carrier := {a | ‖pointAway v' U₁ Q c a‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c' x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb c')) hx }
  have hJ : residueIdealAway v' U₁ ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show ‖pointAway v' U₁ Q c (C r)‖ < 1
      rw [pointAway_C, h.norm_Q, hv]; exact hr
    · show ‖pointAway v' U₁ Q c (X none * rename some U₁ - 1)‖ < 1
      have h0 : eval₂ (PushedBall.restrictPoint Q v'.integer) c U₁ ≠ 0 := by rw [hE]; exact h.evalAt_ne_zero
      rw [map_sub, map_mul, pointAway_X_none, pointAway_rename_some, inv_mul_cancel₀ h0, map_one, sub_self,
        norm_zero]
      exact one_pos
  exact hJ ha

variable {P₀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem pointAway_mem_rangeClosure (hU : U = map v'.integer.subtype U₁) (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) (a) :
    pointAway v' U₁ P₀ c₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) := by
  induction a using MvPolynomial.induction_on with
  | C r => rw [pointAway_C]; exact apply_mem_rangeClosure h₀ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]; refine mul_mem hp ?_
    cases o with
    | none =>
      rw [pointAway_X_none, eval₂_restrictPoint_eq_evalAt hU]
      exact mem_rangeClosure_of_mul_pow_eq P₀ c₀ h₀.evalAt_ne_zero 1 1 (by rw [pow_one, inv_mul_cancel₀ h₀.evalAt_ne_zero, map_one])
    | some i => rw [pointAway_X_some]; exact param_mem_rangeClosure h₀ i

noncomputable def gaussPointCodRestrict (hU : U = map v'.integer.subtype U₁) (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) :
    MvPolynomial (Option (Fin N)) v'.integer →+* Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) :=
  (pointAway v' U₁ P₀ c₀).codRestrict _ (pointAway_mem_rangeClosure hU h₀)

theorem closureEval_comp_gaussPointCodRestrict (hU : U = map v'.integer.subtype U₁) (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀)
    (h : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U Q c) : (closureEval h₀ g₀ h).comp (gaussPointCodRestrict hU h₀) = pointAway v' U₁ Q c := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · have e : gaussPointCodRestrict hU h₀ (C r) = ⟨P₀ r, apply_mem_rangeClosure h₀ r⟩ := Subtype.ext (pointAway_C P₀ c₀ r)
    rw [RingHom.comp_apply, e, closureEval_algHom_apply, pointAway_C]
  · cases o with
    | some i =>
      have e : gaussPointCodRestrict hU h₀ (X (some i)) = ⟨c₀ i, param_mem_rangeClosure h₀ i⟩ := Subtype.ext (pointAway_X_some P₀ c₀ i)
      rw [RingHom.comp_apply, e, closureEval_param_apply, pointAway_X_some]
    | none =>
      set x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) := ⟨evalAt P₀ c₀ U, evalAt_mem_rangeClosure P₀ c₀ h₀.evalAt_ne_zero U⟩
      have hx : closureEval h₀ g₀ h x = evalAt Q c U := by
        have := closureEval_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) U)
        simp only [awayLift_algebraMap] at this
        exact this
      have e1 : gaussPointCodRestrict hU h₀ (X none) * x = 1 := Subtype.ext (by
        change pointAway v' U₁ P₀ c₀ (X none) * evalAt P₀ c₀ U = 1
        rw [pointAway_X_none, eval₂_restrictPoint_eq_evalAt hU, inv_mul_cancel₀ h₀.evalAt_ne_zero])
      have e2 := congrArg (closureEval h₀ g₀ h) e1
      rw [map_mul, map_one, hx] at e2
      rw [RingHom.comp_apply, eq_inv_of_mul_eq_one_left e2, pointAway_X_none, eval₂_restrictPoint_eq_evalAt hU]

theorem exists_closureEval_eq_of_isPresentedFunctionWithResidue (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {gr : Subring (MvPolynomial (Option (Fin N)) v'.integer)}
    (hOK : PushedBall.IsGround gr) {g} {a₀}
    (hg : (letI : Field gr := hOK.1.toField; Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue gr (residueIdealAway v' U₁) g a₀)) :
    ∃ x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero), (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = g (pointAway v' U₁ P₀ c₀) ∧
      ∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U Q c),
        closureEval h₀ g₀ h x = g (pointAway v' U₁ Q c) := by
  letI : Field gr := hOK.1.toField
  obtain ⟨p, z, -, hz⟩ := hg
  have hπ₀ := isAdmissible_pointAway hv hU h₀
  have hπ₀' : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible (residueIdealAway v' U₁) (pointAway v' U₁ P₀ c₀) := ⟨hπ₀.1, hπ₀.2⟩
  obtain ⟨y, hy, -⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible p _ hπ₀'
  have hyT := mem_of_isSolutionAt p _ hπ₀' _ (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (pointAway_mem_rangeClosure hU h₀) y hy
  have hφT := seriesValue_mem_of_isClosed p _ (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (pointAway_mem_rangeClosure hU h₀) y hyT
  let X : Fin p.m ⊕ Fin p.r → Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) :=
    Sum.elim (fun i => ⟨y i, hyT i⟩) (fun l => ⟨p.seriesValue (pointAway v' U₁ P₀ c₀) y l, hφT l⟩)
  have hX : (fun o => ((X o : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ)) =
      Sum.elim y (p.seriesValue (pointAway v' U₁ P₀ c₀) y) := by
    funext o; rcases o with i | l <;> rfl
  have hsub : (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)).subtype.comp (gaussPointCodRestrict hU h₀) = pointAway v' U₁ P₀ c₀ :=
    RingHom.ext fun _ => rfl
  have key : ∀ w, eval₂ (pointAway v' U₁ P₀ c₀) (Sum.elim y (p.seriesValue (pointAway v' U₁ P₀ c₀) y)) w =
      ((eval₂ (gaussPointCodRestrict hU h₀) X w : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ) := fun w => by
    have := eval₂_comp_left (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)).subtype (gaussPointCodRestrict hU h₀) X w
    rw [hsub] at this
    rw [← hX]
    exact this.symm
  refine ⟨eval₂ (gaussPointCodRestrict hU h₀) X z, by rw [hz _ hπ₀' y hy, key], fun Q c h => ?_⟩
  set E := closureEval h₀ g₀ h
  have hE := closureEval_comp_gaussPointCodRestrict hU h₀ g₀ h
  have hEx : ∀ a, E (gaussPointCodRestrict hU h₀ a) = pointAway v' U₁ Q c a := fun a => by rw [← hE]; rfl
  let y' : Fin p.m → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => E ⟨y i, hyT i⟩
  have hy1 : ∀ l i, ‖y (p.arg l i)‖ < 1 := fun l i => by
    have h1 := hy.2 (p.arg l i)
    have h2 := hπ₀.2 _ (p.harg l i)
    have e : y (p.arg l i) = (y (p.arg l i) - pointAway v' U₁ P₀ c₀ (p.y₀ (p.arg l i))) +
        pointAway v' U₁ P₀ c₀ (p.y₀ (p.arg l i)) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have hφE : ∀ l, E ⟨p.seriesValue (pointAway v' U₁ P₀ c₀) y l, hφT l⟩ = p.seriesValue (pointAway v' U₁ Q c) y' l := by
    intro l
    let f : (Fin (p.n l) →₀ ℕ) → Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) := fun d =>
      gaussPointCodRestrict hU h₀ (algebraMap gr _ (p.φ l d)) * ∏ i, (⟨y (p.arg l i), hyT _⟩ : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) ^ d i
    have hf : Summable fun d => ((f d : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ) := by
      have := summable_mul_prod_pow_of_norm_lt_one (fun d => pointAway v' U₁ P₀ c₀ (algebraMap gr _ (p.φ l d)))
        (fun d => hπ₀.1 _) (fun i => y (p.arg l i)) (hy1 l)
      refine this.congr fun d => ?_
      simp [f, gaussPointCodRestrict]
    have e1 : p.seriesValue (pointAway v' U₁ P₀ c₀) y l = ∑' d, ((f d : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ) := by
      unfold Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ImplicitPresentation.seriesValue
      refine tsum_congr fun d => ?_
      simp [f, gaussPointCodRestrict]
    have e2 : (⟨p.seriesValue (pointAway v' U₁ P₀ c₀) y l, hφT l⟩ : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) =
        ⟨∑' d, ((f d : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ), e1 ▸ hφT l⟩ := Subtype.ext e1
    rw [e2, map_tsum_of_norm_le E (norm_closureEval_le h₀ g₀ h) f hf]
    unfold Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ImplicitPresentation.seriesValue
    refine tsum_congr fun d => ?_
    simp only [f, map_mul, map_prod, map_pow, hEx, y']
  have hXE : (fun o => E (X o)) = Sum.elim y' (p.seriesValue (pointAway v' U₁ Q c) y') := by
    funext o; rcases o with i | l
    · rfl
    · exact hφE l
  have keyE : ∀ w, E (eval₂ (gaussPointCodRestrict hU h₀) X w) = eval₂ (pointAway v' U₁ Q c) (Sum.elim y' (p.seriesValue (pointAway v' U₁ Q c) y')) w :=
    fun w => by rw [eval₂_comp_left, hE, ← hXE]; rfl
  have hsol : p.IsSolutionAt (pointAway v' U₁ Q c) y' := by
    refine ⟨fun j => ?_, fun i => ?_⟩
    · rw [← keyE]
      have : eval₂ (gaussPointCodRestrict hU h₀) X (p.G j) = 0 := Subtype.ext (by rw [← key]; exact hy.1 j)
      rw [this, map_zero]
    · have e : pointAway v' U₁ Q c (p.y₀ i) = E (gaussPointCodRestrict hU h₀ (p.y₀ i)) := (hEx _).symm
      rw [e, ← map_sub]
      exact lt_of_le_of_lt (norm_closureEval_le h₀ g₀ h _) (hy.2 i)
  have hπ : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible (residueIdealAway v' U₁) (pointAway v' U₁ Q c) := ⟨(isAdmissible_pointAway hv hU h).1, (isAdmissible_pointAway hv hU h).2⟩
  rw [hz _ hπ _ hsol, keyE]

theorem exists_closureEval_eq_of_isPresentedFunction (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {g} (hg : PushedBall.IsPresentedFunction ((PushedBall.groundIn γg v'.integer).map MvPolynomial.C) (residueIdealAway v' U₁) g) :
    ∃ x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero), (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = g (pointAway v' U₁ P₀ c₀) ∧
      ∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U Q c),
        closureEval h₀ g₀ h x = g (pointAway v' U₁ Q c) := by
  obtain ⟨a₀, hg⟩ := hg
  by_cases hOK : PushedBall.IsGround ((PushedBall.groundIn γg v'.integer).map
      (MvPolynomial.C : v'.integer →+* MvPolynomial (Option (Fin N)) v'.integer))
  · exact exists_closureEval_eq_of_isPresentedFunctionWithResidue hv hU h₀ g₀ hOK ((PushedBall.IsPresentedFunction.iff_overGroundField_of_isGround hOK).1 hg)
  obtain ⟨p, z, -, hz⟩ := (PushedBall.IsPresentedFunction.iff_isHenselianFunctionWithResidue_of_not_isGround hOK).1 hg
  have hπ₀ := isAdmissible_pointAway hv hU h₀
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p (pointAway v' U₁ P₀ c₀) hπ₀
  have hyT := mem_of_isHenselSolution p _ hπ₀ _ (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (pointAway_mem_rangeClosure hU h₀) y hy
  let y' : Fin p.m → Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) := fun i => ⟨y i, hyT i⟩
  have hsub : (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)).subtype.comp (gaussPointCodRestrict hU h₀) = pointAway v' U₁ P₀ c₀ :=
    RingHom.ext fun _ => rfl
  have key : ∀ w, eval₂ (pointAway v' U₁ P₀ c₀) y w = ((eval₂ (gaussPointCodRestrict hU h₀) y' w : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) : Desingularization.AbsorbingWords.RealHahnSeries κ) := fun w => by
    have := eval₂_comp_left (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)).subtype (gaussPointCodRestrict hU h₀) y' w
    rw [hsub] at this
    exact this.symm
  refine ⟨eval₂ (gaussPointCodRestrict hU h₀) y' z, by rw [hz _ hπ₀ y hy, key], fun Q c h => ?_⟩
  set E := closureEval h₀ g₀ h
  have hE := closureEval_comp_gaussPointCodRestrict hU h₀ g₀ h
  have keyE : ∀ w, E (eval₂ (gaussPointCodRestrict hU h₀) y' w) = eval₂ (pointAway v' U₁ Q c) (fun i => E (y' i)) w :=
    fun w => by rw [eval₂_comp_left, hE]; rfl
  have hsol : p.IsHenselSolution (pointAway v' U₁ Q c) (fun i => E (y' i)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← keyE]
      have : eval₂ (gaussPointCodRestrict hU h₀) y' (p.G i) = 0 := Subtype.ext (by rw [← key]; exact hy.1 i)
      rw [this, map_zero]
    · have e : pointAway v' U₁ Q c (p.y₀ i) = E (gaussPointCodRestrict hU h₀ (p.y₀ i)) := by
        rw [← hE]; rfl
      rw [e, ← map_sub]
      exact lt_of_le_of_lt (norm_closureEval_le h₀ g₀ h _) (hy.2 i)
  rw [hz _ (isAdmissible_pointAway hv hU h) _ hsol, keyE]

theorem apply_pointAway_mem_rangeClosure (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {g} (hg : PushedBall.IsPresentedFunction ((PushedBall.groundIn γg v'.integer).map MvPolynomial.C) (residueIdealAway v' U₁) g) :
    g (pointAway v' U₁ P₀ c₀) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero) := by
  obtain ⟨x, hx, -⟩ := exists_closureEval_eq_of_isPresentedFunction hv hU h₀ g₀ hg
  rw [← hx]; exact x.2

theorem closureEval_apply_eq_of_isPresentedFunction (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U P₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀) {g} (hg : PushedBall.IsPresentedFunction ((PushedBall.groundIn γg v'.integer).map MvPolynomial.C) (residueIdealAway v' U₁) g)
    (hx : g (pointAway v' U₁ P₀ c₀) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h₀.evalAt_ne_zero)) (h : Desingularization.LogResolution.AdditiveWords.LetterSetup.IsAdmissible v U Q c) :
    closureEval h₀ g₀ h ⟨_, hx⟩ = g (pointAway v' U₁ Q c) := by
  obtain ⟨x, hx', hE⟩ := exists_closureEval_eq_of_isPresentedFunction hv hU h₀ g₀ hg
  have : x = ⟨_, hx⟩ := Subtype.ext hx'
  rw [← this, hE]

end

end Desingularization.LogResolution.AdditiveWords.ClosureEvaluation
