import Desingularization.SemistableReduction.LevelSubgroups.LevelSubgroups
import Desingularization.SemistableReduction.LevelSubgroups.TorsionUnipotentParametrization
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdditiveCurveInClosure
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.UnitriangularMatrices
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {N : ℕ}

lemma pow_prime_pow_eq_one_of_isUnitriangular {g : Matrix (Fin N) (Fin N) κ} (hg : IsUnitriangular g) : g ^ (p ^ N) = 1 := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; exact Subsingleton.elim _ _
  have : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  have hn : IsOfLevel 1 (g - 1) := isOfLevel_one_sub_one_of_isUnitriangular hg
  have hq : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hz : (g - 1) ^ (p ^ N) = 0 :=
    (hn.pow (p ^ N) hq).eq_zero_of_le (by
      have := Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := N); omega)
  have e : g = 1 + (g - 1) := by abel
  rw [e, add_pow_char_pow_of_commute p N (Commute.one_left _), one_pow, hz, add_zero]

end Desingularization.SemistableReduction.AlgClosedValuedFields.UnitriangularMatrices

namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential Desingularization.SemistableReduction.AlgClosedValuedFields.UnitriangularMatrices

theorem UnipotentFrames.existsOneParameterSubgroupInClosure_of_additiveCurve {p : ℕ} [Fact p.Prime] (h : AdditiveCurveInZariskiClosure.{u} p) : UnipotentFrames.ExistsOneParameterSubgroupInClosure.{u} p := by
  intro κ _ _ _ N Γ hΓ hinf
  classical
  have hN : N ≠ 0 := by
    rintro rfl; exact hinf (Set.toFinite _)
  have : NeZero N := ⟨hN⟩
  have hq : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hinvΓ : ∀ g : GL (Fin N) κ, (g : Matrix (Fin N) (Fin N) κ) ∈ Γ →
      ((g⁻¹ : GL (Fin N) κ) : Matrix (Fin N) (Fin N) κ) ∈ Γ := by
    intro g hg
    have e : (g : Matrix (Fin N) (Fin N) κ) * (g : Matrix (Fin N) (Fin N) κ) ^ (p ^ N - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hq, pow_prime_pow_eq_one_of_isUnitriangular (hΓ _ hg)]
    rw [Units.inv_eq_of_mul_eq_one_right e]
    exact Γ.pow_mem hg _
  let Γ' : Subgroup (GL (Fin N) κ) :=
    { carrier := {g | (g : Matrix (Fin N) (Fin N) κ) ∈ Γ}
      mul_mem' := by
        intro a b ha hb
        show ((a * b : GL (Fin N) κ) : Matrix (Fin N) (Fin N) κ) ∈ Γ
        rw [Units.val_mul]; exact Γ.mul_mem ha hb
      one_mem' := by
        show ((1 : GL (Fin N) κ) : Matrix (Fin N) (Fin N) κ) ∈ Γ
        rw [Units.val_one]; exact Γ.one_mem
      inv_mem' := fun {g} hg => hinvΓ g hg }
  have hΓ' : ∀ g ∈ Γ', IsUnitriangular (g : Matrix (Fin N) (Fin N) κ) := fun g hg => hΓ _ hg
  have hinf' : (Γ' : Set (GL (Fin N) κ)).Infinite := by
    intro hfin
    apply hinf
    refine (hfin.image (fun g : GL (Fin N) κ => (g : Matrix (Fin N) (Fin N) κ))).subset ?_
    intro g hg
    refine ⟨⟨g, g ^ (p ^ N - 1), ?_, ?_⟩, hg, rfl⟩
    · rw [← pow_succ', Nat.sub_add_cancel hq, pow_prime_pow_eq_one_of_isUnitriangular (hΓ g hg)]
    · rw [← pow_succ, Nat.sub_add_cancel hq, pow_prime_pow_eq_one_of_isUnitriangular (hΓ g hg)]
  obtain ⟨E₀, hE₀Γ, hE₀inf, hE₀c, hE₀p⟩ := exists_infinite_elementary_abelian_generalLinear Γ' hΓ' p hinf'
  obtain ⟨n, E, P, hEadd, hE0, hEinj, hEsurj, hEP⟩ := exists_injective_polynomial_param_of_pow_eq_one (p := p)
    ((fun g : GL (Fin N) κ => (g : Matrix (Fin N) (Fin N) κ)) '' E₀)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← Units.val_mul, ← Units.val_mul, hE₀c x hx y hy])
    (by rintro _ ⟨x, hx, rfl⟩; exact hΓ' x (hE₀Γ hx))
    (by rintro _ ⟨x, hx, rfl⟩; rw [← Units.val_pow_eq_pow_val, hE₀p x hx, Units.val_one])
  let H₀ : AddSubmonoid (Fin n → κ) :=
    { carrier := {t | E t ∈ Γ}
      add_mem' := by
        intro t t' ht ht'
        show E (t + t') ∈ Γ
        rw [hEadd]; exact Γ.mul_mem ht ht'
      zero_mem' := by
        show E 0 ∈ Γ
        rw [hE0]; exact Γ.one_mem }
  have hneg : ∀ t : Fin n → κ, -t = (p - 1) • t := by
    intro t; funext i
    rw [Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le,
      CharP.cast_eq_zero, Nat.cast_one]
    ring
  let H : AddSubgroup (Fin n → κ) :=
    { H₀ with
      neg_mem' := by
        intro t ht
        rw [hneg t]
        exact H₀.nsmul_mem ht _ }
  have hHinf : (H : Set (Fin n → κ)).Infinite := by
    let φ : GL (Fin N) κ → (Fin n → κ) := fun g =>
      if h : ∃ t, E t = (g : Matrix (Fin N) (Fin N) κ) then h.choose else 0
    have hφ : ∀ g ∈ E₀, E (φ g) = (g : Matrix (Fin N) (Fin N) κ) := by
      intro g hg
      have h := hEsurj _ ⟨g, hg, rfl⟩
      have : φ g = h.choose := dif_pos h
      rw [this]; exact h.choose_spec
    refine Set.infinite_of_injOn_mapsTo (f := φ) (fun g hg g' hg' h => Units.ext ?_) ?_ hE₀inf
    · rw [← hφ g hg, ← hφ g' hg', h]
    · intro g hg
      show E (φ g) ∈ Γ
      rw [hφ g hg]; exact hE₀Γ hg
  obtain ⟨c, hc0, hcadd, hcvan⟩ := h κ n H hHinf
  let ct : κ → Fin n → κ := fun x i => (c i).eval x
  have hct_add : ∀ a b, ct (a + b) = ct a + ct b := fun a b => funext fun i => hcadd i a b
  have hct0 : ct 0 = 0 := by
    have := hct_add 0 0
    rw [add_zero] at this
    simpa using this
  let γ : Matrix (Fin N) (Fin N) (Polynomial κ) := Matrix.of fun a l => aeval c (P a l)
  have hγ : ∀ x a l, (γ a l).eval x = E (ct x) a l := by
    intro x a l
    rw [hEP]
    show Polynomial.eval x (aeval c (P a l)) = eval (ct x) (P a l)
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.coe_aeval_eq_eval]
    rfl
  have hγm : ∀ x, γ.map (Polynomial.eval x) = E (ct x) := fun x => by
    ext a l; rw [Matrix.map_apply, hγ]
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro h1
    apply hc0
    funext i
    apply Polynomial.funext
    intro x
    have e : E (ct x) = E 0 := by
      rw [← hγm, h1, hE0, Matrix.map_one _ Polynomial.eval_zero Polynomial.eval_one]
    have := congrFun (hEinj e) i
    simpa [ct] using this
  · rw [hγm, hct0, hE0]
  · intro a b; rw [hγm, hγm, hγm, hct_add, hEadd]
  · intro f hf x
    have key : ∀ t, eval t (bind₁ (fun z : Fin N × Fin N => P z.1 z.2) f) =
        eval (fun z : Fin N × Fin N => E t z.1 z.2) f := by
      intro t
      change aeval t ((bind₁ fun z : Fin N × Fin N => P z.1 z.2) f) =
        aeval (fun z : Fin N × Fin N => E t z.1 z.2) f
      rw [aeval_bind₁]
      congr 2; funext z; rw [hEP]; rfl
    have := hcvan _ (fun t ht => by rw [key]; exact hf _ ht) x
    rw [key] at this
    convert this using 2
    congr 1; funext z; exact hγ x z.1 z.2

end Desingularization.SemistableReduction.AlgClosedValuedFields
