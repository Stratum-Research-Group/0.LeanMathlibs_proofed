import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselLemmaSystems
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsHenselianFunction

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

def unitBall (F : Type u) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem mem_unitBall_iff {z : F} : z ∈ unitBall F ↔ ‖z‖ ≤ 1 := Iff.rfl

theorem isUnit_of_norm_eq_one (x : unitBall F) (h : ‖(x : F)‖ = 1) : IsUnit x := by
  have hx : (x : F) ≠ 0 := fun e => by simp [e] at h
  have hi : (x : F)⁻¹ ∈ unitBall F := by rw [mem_unitBall_iff, norm_inv, h]; simp
  exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ hx))

theorem norm_eq_one_of_norm_sub_one_lt_one {a : F} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have h1 : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : (1 : ℝ) ≤ ‖a‖ := by
    by_contra hc
    push Not at hc
    have := IsUltrametricDist.norm_add_le_max a (-(a - 1))
    have e : a + (-(a - 1)) = 1 := by ring
    rw [e, norm_neg, norm_one] at this
    rcases le_max_iff.1 this with h3 | h3 <;> linarith
  exact le_antisymm h1 h2

theorem mem_jacobson_bot_of_norm_lt_one (x : unitBall F) (h : ‖(x : F)‖ < 1) : x ∈ Ideal.jacobson (⊥ : Ideal (unitBall F)) := by
  refine Ideal.mem_jacobson_bot.2 fun y => isUnit_of_norm_eq_one _ (norm_eq_one_of_norm_sub_one_lt_one ?_)
  have : (((x * y + 1 : unitBall F)) : F) - 1 = x * y := by simp
  rw [this, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) y.2) h

theorem mem_span_pow_iff_norm_le (ϖ : unitBall F) (h0 : ϖ ≠ 0) (x : unitBall F) (n : ℕ) :
    x ∈ Ideal.span {ϖ} ^ n ↔ ‖(x : F)‖ ≤ ‖(ϖ : F)‖ ^ n := by
  have h0' : (ϖ : F) ≠ 0 := fun e => h0 (Subtype.ext e)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) c.2
  · intro h
    have hp : (0 : ℝ) < ‖(ϖ : F)‖ ^ n := pow_pos (norm_pos_iff.2 h0') n
    have hc : (x : F) / (ϖ : F) ^ n ∈ unitBall F := by
      rw [mem_unitBall_iff, norm_div, norm_pow]
      exact (div_le_one hp).2 h
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow]
    field_simp

theorem isAdicComplete_unitBall [CompleteSpace F] (ϖ : unitBall F) (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : F)‖ < 1) :
    IsAdicComplete (Ideal.span {ϖ}) (unitBall F) := by
  have hpow : Filter.Tendsto (fun n : ℕ => ‖(ϖ : F)‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1
  have key : ∀ (x y : unitBall F) n, x ≡ y [SMOD (Ideal.span {ϖ} ^ n • ⊤ : Submodule (unitBall F) (unitBall F))] ↔
      ‖(x : F) - y‖ ≤ ‖(ϖ : F)‖ ^ n := fun x y n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow_iff_norm_le ϖ h0]
    simp
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' hpow fun n => ?_))
    simpa using (key x 0 n).1 (hx n)
  · have hf' : ∀ {a b : ℕ}, a ≤ b → ‖(f a : F) - f b‖ ≤ ‖(ϖ : F)‖ ^ a := fun hab => (key _ _ _).1 (hf hab)
    have hC : CauchySeq fun n => (f n : F) := by
      refine cauchySeq_of_le_geometric (‖(ϖ : F)‖) 1 h1 fun n => ?_
      rw [dist_eq_norm, one_mul]
      exact hf' (Nat.le_succ n)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
    have hb : ∀ a, ‖(f a : F) - L‖ ≤ ‖(ϖ : F)‖ ^ a := fun a => by
      have ht : Filter.Tendsto (fun n => ‖(f a : F) - f n‖) Filter.atTop (nhds ‖(f a : F) - L‖) :=
        (tendsto_const_nhds.sub hL).norm
      exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨a, fun b hb => hf' hb⟩)
    have hLb : L ∈ unitBall F := by
      have h3 := IsUltrametricDist.norm_add_le_max ((f 0 : F)) (L - f 0)
      simp only [add_sub_cancel] at h3
      refine h3.trans (max_le (f 0).2 ?_)
      rw [norm_sub_rev]
      simpa using hb 0
    exact ⟨⟨L, hLb⟩, fun n => (key _ _ _).2 (hb n)⟩

variable {A : Type u} [CommRing A]

theorem coe_aeval_unitBall [Algebra A (unitBall F)] (π : A →+* F)
    (h : ∀ a, ((algebraMap A (unitBall F) a : unitBall F) : F) = π a) {m : ℕ} (y : Fin m → unitBall F)
    (P : MvPolynomial (Fin m) A) : ((aeval y P : unitBall F) : F) = eval₂ π (fun i => (y i : F)) P := by
  have e : π = ((unitBall F).subtype).comp (algebraMap A (unitBall F)) := RingHom.ext fun a => (h a).symm
  rw [e, aeval_def]
  exact eval₂_comp_left (unitBall F).subtype _ _ _

def codRestrictUnitBall (π : A →+* F) (h : ∀ a, ‖π a‖ ≤ 1) : A →+* unitBall F := π.codRestrict (unitBall F) h

theorem existsUnique_isHenselSolution [CompleteSpace F] {I : Ideal A} (p : HenselSystem A I) (π : A →+* F) (hπ : IsAdmissiblePoint I π) :
    ∃! y, p.IsHenselSolution π y := by
  let _ : Algebra A (unitBall F) := (codRestrictUnitBall π hπ.1).toAlgebra
  have hal : ∀ a, ((algebraMap A (unitBall F) a : unitBall F) : F) = π a := fun _ => rfl
  let y₀ : Fin p.m → unitBall F := fun i => algebraMap A _ (p.y₀ i)
  have hmap : ∀ P : MvPolynomial (Fin p.m) A, aeval y₀ P = algebraMap A (unitBall F) (aeval p.y₀ P) :=
    fun P => aeval_algebraMap_apply (unitBall F) p.y₀ P
  have hdet : (jacobian p.G y₀).det = algebraMap A (unitBall F) (jacobian p.G p.y₀).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [jacobian, RingHom.mapMatrix_apply, Matrix.map_apply, hmap]
  have hu₀ : IsUnit (jacobian p.G y₀).det := by
    obtain ⟨u, hu⟩ := p.hJ
    have h1 := hπ.2 _ hu
    have h2 : ‖π u * π (jacobian p.G p.y₀).det‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (by simpa using h1)
    refine isUnit_of_norm_eq_one _ ?_
    rw [hdet, hal]
    rw [norm_mul] at h2
    refine le_antisymm (hπ.1 _) ?_
    calc (1 : ℝ) = ‖π u‖ * ‖π (jacobian p.G p.y₀).det‖ := h2.symm
      _ ≤ 1 * ‖π (jacobian p.G p.y₀).det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
      _ = _ := one_mul _
  have hG0 : ∀ i, ‖((aeval y₀ (p.G i) : unitBall F) : F)‖ < 1 := fun i => by
    rw [hmap, hal]
    exact hπ.2 _ (p.hG i)
  have toB : ∀ y, p.IsHenselSolution π y → ∃ y' : Fin p.m → unitBall F, (∀ i, (y' i : F) = y i) ∧
      (∀ i, aeval y' (p.G i) = 0) ∧ ∀ i, ‖((y' i - y₀ i : unitBall F) : F)‖ < 1 := by
    intro y hy
    have hb : ∀ i, y i ∈ unitBall F := fun i => by
      have h3 := IsUltrametricDist.norm_add_le_max (y i - π (p.y₀ i)) (π (p.y₀ i))
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le (hy.2 i).le (hπ.1 _))
    refine ⟨fun i => ⟨y i, hb i⟩, fun _ => rfl, fun i => Subtype.ext ?_, fun i => hy.2 i⟩
    rw [coe_aeval_unitBall π hal]
    exact hy.1 i
  have uniq : ∀ y y', p.IsHenselSolution π y → p.IsHenselSolution π y' → y = y' := by
    intro y y' hy hy'
    obtain ⟨a, ha, ha0, ha1⟩ := toB y hy
    obtain ⟨b, hb, hb0, hb1⟩ := toB y' hy'
    have hsa : IsSimpleSolution p.G a := ⟨ha0, MultivariateHensel.isUnit_of_sub_mem_of_le_jacobson le_rfl hu₀
      (MultivariateHensel.det_jacobian_sub_det_mem _ _ _ _ fun i => mem_jacobson_bot_of_norm_lt_one _ (ha1 i))⟩
    have hd : ∀ i, b i - a i ∈ Ideal.jacobson (⊥ : Ideal (unitBall F)) := fun i => by
      have : b i - a i = (b i - y₀ i) - (a i - y₀ i) := by ring
      rw [this]
      exact sub_mem (mem_jacobson_bot_of_norm_lt_one _ (hb1 i)) (mem_jacobson_bot_of_norm_lt_one _ (ha1 i))
    have := henselLift_unique A (unitBall F) _ p.m p.G a b le_rfl hsa hb0 hd
    funext i
    rw [← ha, ← hb, this]
  by_cases hz : ∀ i, aeval y₀ (p.G i) = 0
  · refine ⟨fun i => π (p.y₀ i), ⟨fun i => ?_, fun i => by simp⟩, fun y' hy' => uniq _ _ hy' ?_⟩
    · have := congrArg (Subtype.val) (hz i)
      rw [coe_aeval_unitBall π hal] at this
      exact this
    · refine ⟨fun i => ?_, fun i => by simp⟩
      have := congrArg (Subtype.val) (hz i)
      rw [coe_aeval_unitBall π hal] at this
      exact this
  · push Not at hz
    obtain ⟨i₁, hi₁⟩ := hz
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => ‖((aeval y₀ (p.G i) : unitBall F) : F)‖) ⟨i₁, Finset.mem_univ _⟩
    set ϖ : unitBall F := aeval y₀ (p.G i₀) with hϖ
    have hϖ0 : ϖ ≠ 0 := by
      intro e
      have := hmax i₁ (Finset.mem_univ _)
      rw [e] at this
      simp only [ZeroMemClass.coe_zero, norm_zero] at this
      exact hi₁ (Subtype.ext (norm_le_zero_iff.1 this))
    have hϖ1 : ‖(ϖ : F)‖ < 1 := hG0 i₀
    have := isAdicComplete_unitBall ϖ hϖ0 hϖ1
    obtain ⟨y, ⟨hy0, -⟩, hy1⟩ := hensel_lemma_systems A (unitBall F) (Ideal.span {ϖ}) p.m p.G y₀
      (fun i => by
        have := (mem_span_pow_iff_norm_le ϖ hϖ0 (aeval y₀ (p.G i)) 1).2 (by simpa using hmax i (Finset.mem_univ _))
        simpa using this) hu₀
    have hsol : p.IsHenselSolution π (fun i => (y i : F)) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := congrArg (Subtype.val) (hy0 i)
        rw [coe_aeval_unitBall π hal] at this
        exact this
      · have h3 := (mem_span_pow_iff_norm_le ϖ hϖ0 _ 1).1 (by simpa using hy1 i)
        exact lt_of_le_of_lt (by simpa [y₀, hal] using h3) hϖ1
    exact ⟨_, hsol, fun y' hy' => uniq _ _ hy' hsol⟩

end IsHenselianFunction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
