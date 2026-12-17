import Desingularization.SemistableReduction.EquivariantFamilies.HenselianValueArithmetic
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MoveChain
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem exists_map_subtype_eq_of_valuation_coeff_le_one {σ : Type*} (p : MvPolynomial σ K) (h : ∀ m, v' (p.coeff m) ≤ 1) :
    ∃ q : MvPolynomial σ v'.integer, map v'.integer.subtype q = p := by
  classical
  refine ⟨∑ m ∈ p.support, monomial m ⟨p.coeff m, h m⟩, ?_⟩
  rw [map_sum]; conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial]; rfl

theorem realHahnSeries_coeff_zero_one : (1 : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 = 1 := by
  have := Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero (κ := κ) 1
  rwa [map_one] at this

variable (k κ) in
structure GaussPointContext (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0) (n : ℕ) where
  P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  α₀ : Fin n → κ
  t₀ : κ
  hv : ∀ f, v f = v' f
  hP : ∀ f, ‖P₀ f‖ = v' f
  g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ (constantParameters α₀ t₀)

namespace GaussPointContext
variable {v : AbsoluteValue K ℝ} (G : GaussPointContext k κ v v' n)

noncomputable abbrev evalAtBase (p : MvPolynomial (Fin (n + 1)) v'.integer) : Desingularization.AbsorbingWords.RealHahnSeries κ :=
  eval₂ (FormalFlows.restrictPoint G.P₀ v'.integer) (constantParameters G.α₀ G.t₀) p

noncomputable abbrev gaussPoint (U₀ : MvPolynomial (Fin n) v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  pointWithInverseDenominator v' (rename Fin.castSucc U₀) G.P₀ (constantParameters G.α₀ G.t₀)

def IsAdmissibleDenominator (U₀ : MvPolynomial (Fin n) v'.integer) : Prop := ‖G.evalAtBase (rename Fin.castSucc U₀)‖ = 1

theorem norm_basePoint_apply : ∀ f, ‖G.P₀ f‖ = v f := fun f => (G.hP f).trans (G.hv f).symm

theorem isAdmissible_gaussPoint {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    Desingularization.HenselianFunctions.IsAdmissible (idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀)) (G.gaussPoint U₀) :=
  isAdmissible_pointWithInverseDenominator G.hP G.g₀.1 h

theorem isAdmissibleDenominator_one : G.IsAdmissibleDenominator 1 := by simp [IsAdmissibleDenominator]

theorem isAdmissibleDenominator_mul {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₀ : G.IsAdmissibleDenominator U₀) (h₁ : G.IsAdmissibleDenominator U₁) :
    G.IsAdmissibleDenominator (U₀ * U₁) := by
  unfold IsAdmissibleDenominator at *
  show ‖eval₂ _ _ (rename Fin.castSucc (U₀ * U₁))‖ = 1
  rw [map_mul, eval₂_mul, norm_mul]
  exact (congrArg₂ (· * ·) h₀ h₁).trans (one_mul 1)

theorem evalAtBase_ne_zero {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    G.evalAtBase (rename Fin.castSucc U₀) ≠ 0 := by
  intro e; rw [IsAdmissibleDenominator, e, norm_zero] at h; exact zero_ne_one h

theorem isHenselianValue_mul_admissibleDenominator {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₁ : G.IsAdmissibleDenominator U₁) {x : Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hx : IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (constantParameters G.α₀ G.t₀) x) :
    IsHenselianValue v' (rename Fin.castSucc (U₀ * U₁)) G.P₀ (constantParameters G.α₀ G.t₀) x := by
  rw [map_mul]; exact isHenselianValue_mul_denominator (G.evalAtBase_ne_zero h₁) hx

def admissibleSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) where
  carrier := {x | ∃ U₀, G.IsAdmissibleDenominator U₀ ∧ IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (constantParameters G.α₀ G.t₀) x}
  one_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := isHenselianValue_pointWithInverseDenominator (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := constantParameters G.α₀ G.t₀) 1
    simpa only [map_one] using this⟩
  zero_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := isHenselianValue_pointWithInverseDenominator (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := constantParameters G.α₀ G.t₀) 0
    simpa only [map_one, map_zero] using this⟩
  add_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, isHenselianValue_add (G.isHenselianValue_mul_admissibleDenominator h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValue_mul_admissibleDenominator h₀ hy
  mul_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, isHenselianValue_mul (G.isHenselianValue_mul_admissibleDenominator h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValue_mul_admissibleDenominator h₀ hy
  neg_mem' := by
    rintro x ⟨U₀, h₀, hx⟩
    exact ⟨U₀, h₀, isHenselianValue_neg hx⟩

theorem gaussPoint_mem (U₀ : MvPolynomial (Fin n) v'.integer) (h : G.IsAdmissibleDenominator U₀) (a) : G.gaussPoint U₀ a ∈ G.admissibleSubring :=
  ⟨U₀, h, isHenselianValue_pointWithInverseDenominator a⟩

theorem basePoint_mem (a : v'.integer) : G.P₀ (a : K) ∈ G.admissibleSubring := by
  have := G.gaussPoint_mem 1 G.isAdmissibleDenominator_one (C a)
  rwa [pointWithInverseDenominator_C] at this

theorem constantParameters_mem (i : Fin (n + 1)) : constantParameters G.α₀ G.t₀ i ∈ G.admissibleSubring := by
  have := G.gaussPoint_mem 1 G.isAdmissibleDenominator_one (X (some i))
  rwa [pointWithInverseDenominator_X_some] at this

theorem C_constants_mem (i : Fin n) : Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ i) ∈ G.admissibleSubring := by
  rw [← constantParameters_castSucc G.α₀ G.t₀ i]; exact G.constantParameters_mem _

theorem C_gaussConstant_mem : Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀ ∈ G.admissibleSubring := by
  rw [← constantParameters_last G.α₀ G.t₀]; exact G.constantParameters_mem _

theorem norm_le_one_of_mem {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.admissibleSubring) : ‖x‖ ≤ 1 := by
  obtain ⟨U₀, h₀, g, ⟨a, hg⟩, rfl⟩ := hx
  exact (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissible_gaussPoint h₀)).2

theorem exists_common_isAdmissibleDenominator (s : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hs : ∀ x ∈ s, x ∈ G.admissibleSubring) : ∃ U₀, G.IsAdmissibleDenominator U₀ ∧
    ∀ x ∈ s, IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (constantParameters G.α₀ G.t₀) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.isAdmissibleDenominator_one, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨U₀, h₀, e₀⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨U₁, h₁, e₁⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact G.isHenselianValue_mul_admissibleDenominator h₀ e₁
    · exact G.isHenselianValue_mul_admissibleDenominator h₁ (e₀ x hx)

theorem mem_idealMaxAndInverseDenominator_of_norm_lt_one {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {a}
    (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀)) g a) (hs : ‖g (G.gaussPoint U₀)‖ < 1) :
    a ∈ idealMaxAndInverseDenominator v' (rename Fin.castSucc U₀) := by
  refine Desingularization.SemistableReduction.EquivariantActions.MoveChain.mem_idealMaxAndInverseDenominator_of_norm_lt_one G.hP G.g₀ h ?_
  have h1 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissible_gaussPoint h)).1
  have e : G.gaussPoint U₀ a = g (G.gaussPoint U₀) + -(g (G.gaussPoint U₀) - G.gaussPoint U₀ a) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs (by rw [norm_neg]; exact h1))

end GaussPointContext

end Desingularization.SemistableReduction.EquivariantActions.MoveChain
