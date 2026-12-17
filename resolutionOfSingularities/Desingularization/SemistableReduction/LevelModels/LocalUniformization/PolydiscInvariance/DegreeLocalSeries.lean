import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UnitBallGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesFlatten
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
universe rbu
private theorem Desingularization.SemistableReduction.seminormPoint_algebraMap_integer_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def coeffSubalgebra (B : Subalgebra vk.integer K) (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {F | ∀ d, coeff d F ∈ B}
  mul_mem' {F G} hF hG := fun d => by
    classical
    rw [coeff_mul]; exact Subalgebra.sum_mem _ fun q _ => B.mul_mem (hF _) (hG _)
  one_mem' := fun d => by
    classical
    rw [coeff_one]; split_ifs
    exacts [B.one_mem, B.zero_mem]
  add_mem' {F G} hF hG := fun d => by rw [map_add]; exact B.add_mem (hF d) (hG d)
  zero_mem' := fun d => by rw [map_zero]; exact B.zero_mem
  algebraMap_mem' c := fun d => by
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]; split_ifs
    exacts [B.algebraMap_mem c, B.zero_mem]

theorem C_mem_coeffSubalgebra {B : Subalgebra vk.integer K} {σ : Type} {f : K} (hf : f ∈ B) : (C f : MvPowerSeries σ K) ∈ coeffSubalgebra B σ := fun d => by
  classical
  rw [coeff_C]; split_ifs
  exacts [hf, B.zero_mem]

theorem X_mem_coeffSubalgebra (B : Subalgebra vk.integer K) {σ : Type} (i : σ) : (X i : MvPowerSeries σ K) ∈ coeffSubalgebra B σ := fun d => by
  classical
  rw [coeff_X]; split_ifs
  exacts [B.one_mem, B.zero_mem]

theorem inv_mem_coeffSubalgebra {B : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ coeffSubalgebra B σ)
    (h1 : constantCoeff F = 1) : F⁻¹ ∈ coeffSubalgebra B σ := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    rw [coeff_inv, h1, inv_one]
    split_ifs
    · exact B.one_mem
    · refine B.mul_mem (B.neg_mem B.one_mem) (Subalgebra.sum_mem _ fun x hx => ?_)
      split_ifs with hlt
      · exact B.mul_mem (hF _) (ih _ hlt)
      · exact B.zero_mem

section
variable {η : SeminormPoint vk K} {P : K →ₐ[k] Ω}

def unitBall (hP : IsIsometricEmbedding η P) : Subalgebra vk.integer K where
  carrier := {x | η.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    have hx' : η.v x ≤ 1 := hx
    have hy' : η.v y ≤ 1 := hy
    show η.v (x * y) ≤ 1
    rw [toFun_eq_norm_apply hP] at *
    rw [map_mul, norm_mul]; exact mul_le_one₀ hx' (norm_nonneg _) hy'
  one_mem' := by show η.v 1 ≤ 1; rw [toFun_eq_norm_apply hP, map_one, norm_one]
  add_mem' {x y} hx hy := by
    have hx' : η.v x ≤ 1 := hx
    have hy' : η.v y ≤ 1 := hy
    show η.v (x + y) ≤ 1
    rw [toFun_eq_norm_apply hP] at *
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx' hy')
  zero_mem' := by show η.v 0 ≤ 1; rw [toFun_eq_norm_apply hP, map_zero, norm_zero]; exact zero_le_one
  algebraMap_mem' c := by
    show η.v _ ≤ 1
    rw [IsScalarTower.algebraMap_apply vk.integer k K]; exact Desingularization.SemistableReduction.seminormPoint_algebraMap_integer_le_one η c

theorem valuation_finsum_le (hP : IsIsometricEmbedding η P) {α : Type*} {f : α → K} (hf : (Function.support f).Finite) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ a, η.v (f a) ≤ t) : η.v (finsum f) ≤ t := by
  rw [finsum_eq_sum f hf, toFun_eq_norm_apply hP, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ht fun a _ => by rw [← toFun_eq_norm_apply hP]; exact h a

theorem valuation_coeff_subst_le (hP : IsIsometricEmbedding η P) {σ τ : Type} [Finite σ] {c : σ → MvPowerSeries τ K}
    (hc0 : ∀ i, constantCoeff (c i) = 0) (hcb : ∀ i, c i ∈ coeffSubalgebra (unitBall hP) τ) {F : MvPowerSeries σ K} {t : ℝ}
    (ht : 0 ≤ t) (hF : ∀ e, η.v (coeff e F) ≤ t) (d : τ →₀ ℕ) : η.v (coeff d (subst c F)) ≤ t := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  rw [coeff_subst ha]
  refine valuation_finsum_le hP (coeff_subst_finite ha F d) ht fun e => ?_
  have h1 : η.v (coeff d (e.prod fun s n => c s ^ n)) ≤ 1 := by
    have : (e.prod fun s n => c s ^ n) ∈ coeffSubalgebra (unitBall hP) τ :=
      Subalgebra.prod_mem _ fun s _ => Subalgebra.pow_mem _ (hcb s) _
    exact this d
  rw [smul_eq_mul, toFun_eq_norm_apply hP, map_mul, norm_mul, ← toFun_eq_norm_apply hP, ← toFun_eq_norm_apply hP]
  calc _ ≤ t * 1 := mul_le_mul (hF e) h1 (η.nonneg _) ht
    _ = t := mul_one t
end

def polyGenerators {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] (σ : Type) : Set (MvPowerSeries σ K) :=
  (fun f => (C f : MvPowerSeries σ K)) '' ((⊤ : Subalgebra vk.integer K) : Set K) ∪ Set.range X

theorem polynomialSubalgebra_top_eq_adjoin {σ : Type} : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ = Algebra.adjoin vk.integer (polyGenerators vk K σ) := rfl

theorem isAlgebraic_map_of_injective {σ : Type} (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K) (hinj : Function.Injective φ)
    (hgen : ∀ x ∈ polyGenerators vk K σ, IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (φ x)) {F : MvPowerSeries σ K}
    (hF : IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) F) : IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (φ F) := by
  obtain ⟨q, hq0, hq⟩ := hF
  have h1 : IsAlgebraic (Algebra.adjoin vk.integer (φ '' polyGenerators vk K σ)) (φ F) := by
    set B := Algebra.adjoin vk.integer (φ '' polyGenerators vk K σ)
    set G := (q.map (algebraMap (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) _)).map φ.toRingHom with hGdef
    have hG : G ≠ 0 := by
      rw [hGdef, Ne, Polynomial.map_eq_zero_iff hinj, Polynomial.map_eq_zero_iff Subtype.val_injective]; exact hq0
    have hc : ∀ i, G.coeff i ∈ B := by
      intro i
      rw [hGdef, Polynomial.coeff_map, Polynomial.coeff_map]
      have hm : (φ.restrictScalars vk.integer) (q.coeff i : MvPowerSeries σ K) ∈
          (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ).map (φ.restrictScalars vk.integer) :=
        Subalgebra.mem_map.2 ⟨_, (q.coeff i).2, rfl⟩
      have hsub : (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ).map (φ.restrictScalars vk.integer) ≤ B := by
        rw [polynomialSubalgebra_top_eq_adjoin, AlgHom.map_adjoin, AlgHom.coe_restrictScalars']; try exact le_rfl
      exact hsub hm
    have hl : G ∈ Polynomial.lifts (algebraMap B (MvPowerSeries σ K)) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q', hq'⟩ := Polynomial.mem_lifts _ |>.1 hl
    refine ⟨q', fun h0 => hG (by rw [← hq', h0, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq', hGdef]
    · rw [Polynomial.eval_map]
      have := Polynomial.eval₂_hom φ.toRingHom F (p := q.map (algebraMap (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) _))
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [AlgHom.toRingHom_eq_coe, this, Polynomial.eval_map, ← Polynomial.aeval_def, hq, map_zero]
  rw [polynomialSubalgebra_top_eq_adjoin]
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hx.1
    exact hgen y hy) h1

def IsDegreeLocal {σ τ : Type} [Finite σ] [Finite τ] (φ : MvPowerSeries σ K → MvPowerSeries τ K) : Prop :=
  ∀ n F, truncTotal n (φ F) = truncTotal n (φ (truncTotal n F : MvPowerSeries σ K))

theorem isDegreeLocal_comp {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ] {φ : MvPowerSeries τ K → MvPowerSeries ρ K} {ψ : MvPowerSeries σ K → MvPowerSeries τ K}
    (hφ : IsDegreeLocal φ) (hψ : IsDegreeLocal ψ) : IsDegreeLocal (φ ∘ ψ) := fun n F => by
  show truncTotal n (φ (ψ F)) = truncTotal n (φ (ψ _))
  rw [hφ n (ψ F), hψ n F, ← hφ n (ψ _)]

theorem isDegreeLocal_subst {σ τ : Type} [Finite σ] [Finite τ] {c : σ → MvPowerSeries τ K}
    (hc : ∀ i, constantCoeff (c i) = 0) : IsDegreeLocal (subst (R := K) c) :=
  fun _ _ => truncTotal_subst_eq_truncTotal_truncTotal_subst hc

theorem eq_of_isDegreeLocal {σ : Type} [Finite σ] {φ₁ φ₂ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K} (h1 : IsDegreeLocal φ₁) (h2 : IsDegreeLocal φ₂)
    (hC : ∀ f, φ₁ (C f) = φ₂ (C f)) (hX : ∀ i, φ₁ (X i) = φ₂ (X i)) (F : MvPowerSeries σ K) : φ₁ F = φ₂ F := by
  have hpoly : ∀ p : MvPolynomial σ K, φ₁ (p : MvPowerSeries σ K) = φ₂ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C]; exact hC a
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp, hX]
  ext d
  have hd : d.degree < d.degree + 1 := Nat.lt_succ_self _
  rw [← coeff_truncTotal (φ₁ F) hd, h1, hpoly, ← h2, coeff_truncTotal _ hd]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
