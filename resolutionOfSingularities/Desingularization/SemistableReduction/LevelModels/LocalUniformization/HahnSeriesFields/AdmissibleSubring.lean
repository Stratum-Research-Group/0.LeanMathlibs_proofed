import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem exists_map_integer_eq_of_valuation_coeff_le_one {σ : Type*} (p : MvPolynomial σ K) (h : ∀ m, v' (p.coeff m) ≤ 1) :
    ∃ q : MvPolynomial σ v'.integer, map v'.integer.subtype q = p := by
  classical
  refine ⟨∑ m ∈ p.support, monomial m ⟨p.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial]
  rfl

theorem coeff_one_zero : (1 : RealHahnSeriesField κ).coeff 0 = 1 := by
  have h := RealHahnSeriesField.coeff_C_zero (κ := κ) 1
  rwa [map_one] at h

variable (k κ) in
structure GaussPointContext (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0) (n : ℕ) where
  P₀ : K →ₐ[k] RealHahnSeriesField κ
  α₀ : Fin n → κ
  t₀ : κ
  hv : ∀ f, v f = v' f
  hP : ∀ f, ‖P₀ f‖ = v' f
  g₀ : IsGaussPoint P₀ (paramsOfConst α₀ t₀)

namespace GaussPointContext
variable {v : AbsoluteValue K ℝ} (G : GaussPointContext k κ v v' n)

noncomputable abbrev evalAtBasePoint (p : MvPolynomial (Fin (n + 1)) v'.integer) : RealHahnSeriesField κ :=
  eval₂ (ValuationAtlases.restrictPoint G.P₀ v'.integer) (paramsOfConst G.α₀ G.t₀) p

noncomputable abbrev gaussPointWithInverse (U₀ : MvPolynomial (Fin n) v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* RealHahnSeriesField κ :=
  pointWithInverse v' (rename Fin.castSucc U₀) G.P₀ (paramsOfConst G.α₀ G.t₀)

def IsAdmissibleDenominator (U₀ : MvPolynomial (Fin n) v'.integer) : Prop := ‖G.evalAtBasePoint (rename Fin.castSucc U₀)‖ = 1

theorem norm_basePoint_apply_eq_valuation : ∀ f, ‖G.P₀ f‖ = v f := fun f => (G.hP f).trans (G.hv f).symm

theorem isAdmissiblePoint_gaussPointWithInverse {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    ValuationAtlases.IsAdmissiblePoint (denominatorIdeal v' (rename Fin.castSucc U₀)) (G.gaussPointWithInverse U₀) :=
  isAdmissiblePoint_pointWithInverse G.hP G.g₀.1 h

theorem isAdmissibleDenominator_one : G.IsAdmissibleDenominator 1 := by simp [IsAdmissibleDenominator]

theorem isAdmissibleDenominator_mul {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₀ : G.IsAdmissibleDenominator U₀) (h₁ : G.IsAdmissibleDenominator U₁) :
    G.IsAdmissibleDenominator (U₀ * U₁) := by
  unfold IsAdmissibleDenominator at *
  show ‖eval₂ _ _ (rename Fin.castSucc (U₀ * U₁))‖ = 1
  rw [map_mul, eval₂_mul, norm_mul]
  exact (congrArg₂ (· * ·) h₀ h₁).trans (one_mul 1)

theorem evalAtBasePoint_ne_zero_of_isAdmissibleDenominator {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    G.evalAtBasePoint (rename Fin.castSucc U₀) ≠ 0 := by
  intro e
  rw [IsAdmissibleDenominator, e, norm_zero] at h
  exact zero_ne_one h

theorem isHenselianValue_mul_of_isAdmissibleDenominator {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₁ : G.IsAdmissibleDenominator U₁) {x : RealHahnSeriesField κ}
    (hx : IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (paramsOfConst G.α₀ G.t₀) x) :
    IsHenselianValue v' (rename Fin.castSucc (U₀ * U₁)) G.P₀ (paramsOfConst G.α₀ G.t₀) x := by
  rw [map_mul]
  exact isHenselianValue_mul_denominator (G.evalAtBasePoint_ne_zero_of_isAdmissibleDenominator h₁) hx

def admissibleSubring : Subring (RealHahnSeriesField κ) where
  carrier := {x | ∃ U₀, G.IsAdmissibleDenominator U₀ ∧ IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (paramsOfConst G.α₀ G.t₀) x}
  one_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := isHenselianValue_pointWithInverse (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := paramsOfConst G.α₀ G.t₀) 1
    simpa only [map_one] using this⟩
  zero_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := isHenselianValue_pointWithInverse (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := paramsOfConst G.α₀ G.t₀) 0
    simpa only [map_one, map_zero] using this⟩
  add_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, isHenselianValue_add (G.isHenselianValue_mul_of_isAdmissibleDenominator h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₀ hy
  mul_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, isHenselianValue_mul (G.isHenselianValue_mul_of_isAdmissibleDenominator h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₀ hy
  neg_mem' := by
    rintro x ⟨U₀, h₀, hx⟩
    exact ⟨U₀, h₀, isHenselianValue_neg hx⟩

theorem gaussPointWithInverse_mem_admissibleSubring (U₀ : MvPolynomial (Fin n) v'.integer) (h : G.IsAdmissibleDenominator U₀) (a) : G.gaussPointWithInverse U₀ a ∈ G.admissibleSubring :=
  ⟨U₀, h, isHenselianValue_pointWithInverse a⟩

theorem basePoint_integer_mem_admissibleSubring (a : v'.integer) : G.P₀ (a : K) ∈ G.admissibleSubring := by
  have h := G.gaussPointWithInverse_mem_admissibleSubring 1 G.isAdmissibleDenominator_one (C a)
  rwa [pointWithInverse_C] at h

theorem paramsOfConst_mem_admissibleSubring (i : Fin (n + 1)) : paramsOfConst G.α₀ G.t₀ i ∈ G.admissibleSubring := by
  have h := G.gaussPointWithInverse_mem_admissibleSubring 1 G.isAdmissibleDenominator_one (X (some i))
  rwa [pointWithInverse_X_some] at h

theorem C_constants_mem_admissibleSubring (i : Fin n) : RealHahnSeriesField.C (G.α₀ i) ∈ G.admissibleSubring := by
  rw [← paramsOfConst_castSucc G.α₀ G.t₀ i]
  exact G.paramsOfConst_mem_admissibleSubring _

theorem C_lastConstant_mem_admissibleSubring : RealHahnSeriesField.C G.t₀ ∈ G.admissibleSubring := by
  rw [← paramsOfConst_last G.α₀ G.t₀]
  exact G.paramsOfConst_mem_admissibleSubring _

theorem norm_le_one_of_mem_admissibleSubring {x : RealHahnSeriesField κ} (hx : x ∈ G.admissibleSubring) : ‖x‖ ≤ 1 := by
  obtain ⟨U₀, h₀, g, ⟨a, hg⟩, rfl⟩ := hx
  exact (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissiblePoint_gaussPointWithInverse h₀)).2

theorem exists_isHenselianValue_of_finset (s : Finset (RealHahnSeriesField κ)) (hs : ∀ x ∈ s, x ∈ G.admissibleSubring) : ∃ U₀, G.IsAdmissibleDenominator U₀ ∧
    ∀ x ∈ s, IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (paramsOfConst G.α₀ G.t₀) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.isAdmissibleDenominator_one, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨U₀, h₀, e₀⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨U₁, h₁, e₁⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₀ e₁
    · exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₁ (e₀ x hx)

theorem residue_mem_denominatorIdeal_of_norm_lt_one {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* RealHahnSeriesField κ) → RealHahnSeriesField κ} {a}
    (hg : ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) g a) (hs : ‖g (G.gaussPointWithInverse U₀)‖ < 1) :
    a ∈ denominatorIdeal v' (rename Fin.castSucc U₀) := by
  refine mem_denominatorIdeal_of_norm_lt_one G.hP G.g₀ h ?_
  have h1 := (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissiblePoint_gaussPointWithInverse h)).1
  have e : G.gaussPointWithInverse U₀ a = g (G.gaussPointWithInverse U₀) + -(g (G.gaussPointWithInverse U₀) - G.gaussPointWithInverse U₀ a) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs (by rw [norm_neg]; exact h1))

end GaussPointContext

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
