import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianValueOperations
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem exists_map_subtype_eq_of_valuation_le_one {σ : Type*} (p : MvPolynomial σ K) (h : ∀ m, v' (p.coeff m) ≤ 1) :
    ∃ q : MvPolynomial σ v'.integer, map v'.integer.subtype q = p := by
  classical
  refine ⟨∑ m ∈ p.support, monomial m ⟨p.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial]
  rfl

theorem coeff_zero_one : (1 : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 = 1 := by
  have h := Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero (κ := κ) 1
  rwa [map_one] at h

variable (k κ) in
structure GaussPointContext (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0) (n : ℕ) where
  P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  α₀ : Fin n → κ
  t₀ : κ
  hv : ∀ f, v f = v' f
  hP : ∀ f, ‖P₀ f‖ = v' f
  g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ (constParams α₀ t₀)
  γg : Subfield K

namespace GaussPointContext
variable {v : AbsoluteValue K ℝ} (G : GaussPointContext k κ v v' n)

noncomputable abbrev evalAtBase (p : MvPolynomial (Fin (n + 1)) v'.integer) : Desingularization.AbsorbingWords.RealHahnSeries κ :=
  eval₂ (PushedBall.restrictPoint G.P₀ v'.integer) (constParams G.α₀ G.t₀) p

noncomputable abbrev gaussPoint (U₀ : MvPolynomial (Fin n) v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  pointAway v' (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀)

def IsAdmissibleDenominator (U₀ : MvPolynomial (Fin n) v'.integer) : Prop := ‖G.evalAtBase (rename Fin.castSucc U₀)‖ = 1

theorem norm_basePoint_eq_valuation : ∀ f, ‖G.P₀ f‖ = v f := fun f => (G.hP f).trans (G.hv f).symm

theorem isAdmissible_gaussPoint {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    Desingularization.HenselianFunctions.IsAdmissible (residueIdealAway v' (rename Fin.castSucc U₀)) (G.gaussPoint U₀) :=
  isAdmissible_pointAway G.hP G.g₀.1 h

theorem isAdmissibleDenominator_one : G.IsAdmissibleDenominator 1 := by simp [IsAdmissibleDenominator]

theorem isAdmissibleDenominator_mul {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₀ : G.IsAdmissibleDenominator U₀) (h₁ : G.IsAdmissibleDenominator U₁) :
    G.IsAdmissibleDenominator (U₀ * U₁) := by
  unfold IsAdmissibleDenominator at *
  show ‖eval₂ _ _ (rename Fin.castSucc (U₀ * U₁))‖ = 1
  rw [map_mul, eval₂_mul, norm_mul]
  exact (congrArg₂ (· * ·) h₀ h₁).trans (one_mul 1)

theorem evalAtBase_ne_zero {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    G.evalAtBase (rename Fin.castSucc U₀) ≠ 0 := by
  intro e
  rw [IsAdmissibleDenominator, e, norm_zero] at h
  exact zero_ne_one h

theorem isHenselianValueAt_denominator_mul {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₁ : G.IsAdmissibleDenominator U₁) {x : Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hx : IsHenselianValueAt v' G.γg (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x) :
    IsHenselianValueAt v' G.γg (rename Fin.castSucc (U₀ * U₁)) G.P₀ (constParams G.α₀ G.t₀) x := by
  rw [map_mul]
  exact Desingularization.LogResolution.AdditiveWords.HenselianValues.isHenselianValueAt_denominator_mul (G.evalAtBase_ne_zero h₁) hx

def admissibleValueSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) where
  carrier := {x | ∃ U₀, G.IsAdmissibleDenominator U₀ ∧ IsHenselianValueAt v' G.γg (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x}
  one_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := isHenselianValueAt_pointAway (γg := G.γg) (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := constParams G.α₀ G.t₀) 1
    simpa only [map_one] using this⟩
  zero_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := isHenselianValueAt_pointAway (γg := G.γg) (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := constParams G.α₀ G.t₀) 0
    simpa only [map_one, map_zero] using this⟩
  add_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, isHenselianValueAt_add (G.isHenselianValueAt_denominator_mul h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValueAt_denominator_mul h₀ hy
  mul_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, isHenselianValueAt_mul (G.isHenselianValueAt_denominator_mul h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValueAt_denominator_mul h₀ hy
  neg_mem' := by
    rintro x ⟨U₀, h₀, hx⟩
    exact ⟨U₀, h₀, isHenselianValueAt_neg hx⟩

theorem mem_admissibleValueSubring_iff {x : Desingularization.AbsorbingWords.RealHahnSeries κ} : x ∈ G.admissibleValueSubring ↔
    ∃ U₀, G.IsAdmissibleDenominator U₀ ∧ IsHenselianValueAt v' G.γg (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x := Iff.rfl

theorem gaussPoint_mem (U₀ : MvPolynomial (Fin n) v'.integer) (h : G.IsAdmissibleDenominator U₀) (a) : G.gaussPoint U₀ a ∈ G.admissibleValueSubring :=
  ⟨U₀, h, isHenselianValueAt_pointAway a⟩

theorem basePoint_mem (a : v'.integer) : G.P₀ (a : K) ∈ G.admissibleValueSubring := by
  have h := G.gaussPoint_mem 1 G.isAdmissibleDenominator_one (C a)
  rwa [pointAway_C] at h

theorem constParams_mem (i : Fin (n + 1)) : constParams G.α₀ G.t₀ i ∈ G.admissibleValueSubring := by
  have h := G.gaussPoint_mem 1 G.isAdmissibleDenominator_one (X (some i))
  rwa [pointAway_X_some] at h

theorem C_baseConstants_mem (i : Fin n) : Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ i) ∈ G.admissibleValueSubring := by
  rw [← constParams_castSucc G.α₀ G.t₀ i]
  exact G.constParams_mem _

theorem C_lastConstant_mem : Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀ ∈ G.admissibleValueSubring := by
  rw [← constParams_last G.α₀ G.t₀]
  exact G.constParams_mem _

theorem norm_le_one_of_mem {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.admissibleValueSubring) : ‖x‖ ≤ 1 := by
  obtain ⟨U₀, h₀, g, ⟨a, hg⟩, rfl⟩ := hx
  exact (PushedBall.IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissible_gaussPoint h₀)).2

theorem exists_common_isAdmissibleDenominator (s : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hs : ∀ x ∈ s, x ∈ G.admissibleValueSubring) : ∃ U₀, G.IsAdmissibleDenominator U₀ ∧
    ∀ x ∈ s, IsHenselianValueAt v' G.γg (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.isAdmissibleDenominator_one, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨U₀, h₀, e₀⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨U₁, h₁, e₁⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact G.isHenselianValueAt_denominator_mul h₀ e₁
    · exact G.isHenselianValueAt_denominator_mul h₁ (e₀ x hx)

theorem residue_mem_residueIdealAway_of_norm_lt_one {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {a}
    (hg : PushedBall.IsPresentedFunctionWithResidue ((PushedBall.groundIn G.γg v'.integer).map MvPolynomial.C) (residueIdealAway v' (rename Fin.castSucc U₀)) g a) (hs : ‖g (G.gaussPoint U₀)‖ < 1) :
    a ∈ residueIdealAway v' (rename Fin.castSucc U₀) := by
  refine mem_residueIdealAway_of_norm_lt_one G.hP G.g₀ h ?_
  have h1 := (PushedBall.IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissible_gaussPoint h)).1
  have e : G.gaussPoint U₀ a = g (G.gaussPoint U₀) + -(g (G.gaussPoint U₀) - G.gaussPoint U₀ a) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs (by rw [norm_neg]; exact h1))

end GaussPointContext

end Desingularization.LogResolution.AdditiveWords.HenselianValues
