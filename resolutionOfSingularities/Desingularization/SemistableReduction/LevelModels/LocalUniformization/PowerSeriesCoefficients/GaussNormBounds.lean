import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonarchimedeanSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {R : Subalgebra vk.integer K} {ν : K → ℝ}

lemma mem_and_le_pow_of_mem_span_pow (h : IsBoundedMulSeminorm R ν) {S : Set K} {t : ℝ} (hS : S ⊆ R) (ht : 0 ≤ t) (hb : ∀ s ∈ S, ν s ≤ t) :
    ∀ i : ℕ, ∀ c ∈ ((Submodule.span R S) ^ i : Submodule R K), c ∈ R ∧ ν c ≤ t ^ i := by
  intro i
  induction i with
  | zero =>
    intro c hc
    rw [pow_zero, Submodule.mem_one] at hc
    obtain ⟨y, rfl⟩ := hc
    exact ⟨y.2, by simpa using h.le_one _ y.2⟩
  | succ i ih =>
    intro c hc
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on (C := fun c => c ∈ R ∧ ν c ≤ t ^ (i+1)) hc ?_ ?_
    · intro m hm n hn
      obtain ⟨h1, h2⟩ := mem_and_le_of_mem_span h hS ht hb m hm
      obtain ⟨h3, h4⟩ := ih n hn
      refine ⟨R.mul_mem h1 h3, ?_⟩
      rw [h.mul _ h1 _ h3, pow_succ']
      exact mul_le_mul h2 h4 (h.nonneg _) ht
    · intro x y hx hy
      exact ⟨R.add_mem hx.1 hy.1, (h.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩

lemma le_of_mem_integralClosureIdeal (h : IsBoundedMulSeminorm R ν) {S : Set K} {t : ℝ} (hS : S ⊆ R) (ht : 0 ≤ t) (hb : ∀ s ∈ S, ν s ≤ t) :
    ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S, f ∈ R → ν f ≤ t := by
  rintro f ⟨n, c, hn, hc, he⟩ hf
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ν f := lt_of_le_of_lt ht hlt
  have hfn : 0 < ν (f ^ n) := by rw [map_pow h hf]; exact pow_pos hpos n
  have hterm : ∀ i ∈ Finset.range n, c (n - i) * f ^ i ∈ R ∧ ν (c (n - i) * f ^ i) < ν (f ^ n) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2⟩ := mem_and_le_pow_of_mem_span_pow h hS ht hb (n - i) (c (n - i)) (hc (n - i))
    refine ⟨R.mul_mem h1 (R.pow_mem hf i), ?_⟩
    rw [h.mul _ h1 _ (R.pow_mem hf i), map_pow h hf, map_pow h hf]
    have hlt2 : t ^ (n - i) < ν f ^ (n - i) := pow_lt_pow_left₀ hlt ht (by omega)
    calc ν (c (n - i)) * ν f ^ i ≤ t ^ (n - i) * ν f ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hpos.le _)
      _ < ν f ^ (n - i) * ν f ^ i := mul_lt_mul_of_pos_right hlt2 (pow_pos hpos _)
      _ = ν f ^ n := by rw [← pow_add]; congr 1; omega
  have hs := map_sum_lt h (Finset.range n) (fun i => c (n - i) * f ^ i) hfn (fun i hi => (hterm i hi).1)
    (fun i hi => (hterm i hi).2)
  have hsR := (sum_mem_and_map_sum_le h (Finset.range n) (fun i => c (n - i) * f ^ i) hfn.le (fun i hi => (hterm i hi).1)
    (fun i hi => (hterm i hi).2.le)).1
  have := map_add_eq_of_lt h (R.pow_mem hf n) hsR hs
  rw [he, h.zero] at this
  linarith

theorem le_of_mem_span_and_integralClosureIdeal {S : Set K} {t : ℝ} (h : IsBoundedMulSeminorm R ν) (hS : S ⊆ R) (ht : 0 ≤ t)
    (hb : ∀ s ∈ S, ν s ≤ t) : (∀ f ∈ span R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S, f ∈ R → ν f ≤ t :=
  ⟨fun f hf => (mem_and_le_of_mem_span h hS ht hb f hf).2, le_of_mem_integralClosureIdeal h hS ht hb⟩

end

section
variable {σ : Type} {ν : K → ℝ}

lemma bddAbove_range_coeff {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) ≤ t) :
    BddAbove (Set.range fun d => ν (coeff d F)) :=
  ⟨t, by rintro _ ⟨d, rfl⟩; exact hb d⟩

lemma coeff_le_gaussNorm_of_forall_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) ≤ t) (d : σ →₀ ℕ) :
    ν (coeff d F) ≤ gaussNorm ν F := le_ciSup (bddAbove_range_coeff hb) d

lemma gaussNorm_le_of_forall_coeff_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) ≤ t) : gaussNorm ν F ≤ t := ciSup_le hb

theorem coeff_le_gaussNorm_and_le_one_and_nonneg {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (h : IsBoundedMulSeminorm R ν) (hF : HasCoeffsIn R F) :
    (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F := by
  have hb : ∀ d, ν (coeff d F) ≤ 1 := fun d => h.le_one _ (hF d)
  exact ⟨coeff_le_gaussNorm_of_forall_le hb, gaussNorm_le_of_forall_coeff_le hb, (h.nonneg _).trans (coeff_le_gaussNorm_of_forall_le hb 0)⟩

theorem gaussNorm_eq_of_scalesByUnit {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {m : K} (h : IsBoundedMulSeminorm R ν) (hm : m ∈ R)
    (hs : ScalesByUnit R τ m) : gaussNorm ν (τ m) = ν m := by
  obtain ⟨u, hu, hu0, hτ⟩ := hs
  have hc : ∀ d, ν (coeff d (τ m)) = ν m * ν (coeff d u) := by
    intro d; rw [hτ, coeff_C_mul, h.mul _ hm _ (hu d)]
  have hb : ∀ d, ν (coeff d (τ m)) ≤ ν m := by
    intro d; rw [hc]; exact mul_le_of_le_one_right (h.nonneg _) (h.le_one _ (hu d))
  apply le_antisymm (gaussNorm_le_of_forall_coeff_le hb)
  have := coeff_le_gaussNorm_of_forall_le hb 0
  rwa [hc, coeff_zero_eq_constantCoeff_apply, hu0, h.one, mul_one] at this

theorem gaussNorm_comp_le_iff_coeffSpan_le {R : Subalgebra vk.integer K} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ} (h : IsBoundedMulSeminorm R ν)
    (hk : MapsCoeffsInto τ R) (hI : I ⊆ R) (ht : 0 ≤ t) :
    ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t) := by
  have hc : coeffSet τ I ⊆ R := by
    rintro g ⟨f, hf, d, rfl⟩; exact hk f (hI hf) d
  constructor
  · intro hI' g hg
    refine (mem_and_le_of_mem_span h hc ht ?_ g hg).2
    rintro s ⟨f, hf, d, rfl⟩
    exact (coeff_le_gaussNorm_of_forall_le (fun d => h.le_one _ (hk f (hI hf) d)) d).trans (hI' f hf)
  · intro hD f hf
    exact gaussNorm_le_of_forall_coeff_le (fun d => hD _ (Submodule.subset_span ⟨f, hf, d, rfl⟩))

theorem gaussNorm_composeExpansions {σ' : Type} {R : Subalgebra vk.integer K} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K)
    (h : IsBoundedMulSeminorm R ν) (h1 : MapsCoeffsInto τ₁ R) (h2 : MapsCoeffsInto τ₂ R) (f : K) (hf : f ∈ R) :
    gaussNorm ν (composeExpansions τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f) := by
  have hB : ∀ a b, ν (coeff a (τ₁ (coeff b (τ₂ f)))) ≤ 1 := fun a b => h.le_one _ (h1 _ (h2 f hf b) a)
  have hcoef : ∀ d, coeff d (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) := fun d => rfl
  have hL : ∀ d, ν (coeff d (composeExpansions τ₁ τ₂ f)) ≤ 1 := fun d => by rw [hcoef]; exact hB _ _
  have hR : ∀ b, (fun g => gaussNorm ν (τ₁ g)) (coeff b (τ₂ f)) ≤ 1 := fun b => gaussNorm_le_of_forall_coeff_le (hB · b)
  apply le_antisymm
  · apply gaussNorm_le_of_forall_coeff_le
    intro d
    rw [hcoef]
    exact (coeff_le_gaussNorm_of_forall_le (hB · _) _).trans (coeff_le_gaussNorm_of_forall_le (ν := fun g => gaussNorm ν (τ₁ g)) hR _)
  · apply gaussNorm_le_of_forall_coeff_le
    intro b
    apply gaussNorm_le_of_forall_coeff_le
    intro a
    have := coeff_le_gaussNorm_of_forall_le hL (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
    rwa [hcoef, Equiv.apply_symm_apply] at this

end

theorem isBoundedMulSeminorm_toFun_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R) : IsBoundedMulSeminorm R w.v where
  nonneg := w.nonneg
  zero := (w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl)
  one := w.one
  mul := fun x hx y hy => w.mul x (hw.1 hx) y (hw.1 hy)
  add := fun x hx y hy => w.add x (hw.1 hx) y (hw.1 hy)
  le_one := fun x hx => (hw.2 x hx).1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
