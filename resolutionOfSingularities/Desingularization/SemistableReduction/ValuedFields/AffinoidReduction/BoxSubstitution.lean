import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TowerWeight
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints

section
variable {σ τ : Type} {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma mem_box_one_of_isConst {f : MvPowerSeries τ R} (hf : constantCoeff f = 0) : IsInBox 1 f := by
  intro I hI
  have hI0 : I = 0 := by
    ext m
    have := hI m
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  rw [hI0, coeff_zero_eq_constantCoeff_apply, hf]

lemma mem_box_pow_of_isConst {f : MvPowerSeries τ R} (hf : constantCoeff f = 0) (N : ℕ) :
    IsInBox (p ^ N) (f ^ p ^ N) := by
  induction N with
  | zero => simpa using mem_box_one_of_isConst hf
  | succ N ih =>
    have h := ih.pow
    rwa [← pow_mul, ← pow_succ] at h

lemma mem_box_subst [Finite σ] {a : σ → MvPowerSeries τ R} (ha0 : ∀ s, constantCoeff (a s) = 0)
    {N : ℕ} {f : MvPowerSeries σ R} (hf : IsInBox (p ^ N) f) : IsInBox (p ^ N) (subst a f) := by
  classical
  have hs : HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  intro J hJ
  rw [coeff_subst hs]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  by_cases hd : MvPowerSeries.coeff d f = 0
  · rw [hd, zero_smul]
  · have hex : ∃ s, p ^ N ≤ d s := by
      by_contra hc
      push Not at hc
      exact hd (hf d hc)
    obtain ⟨s, hsd⟩ := hex
    have hsupp : s ∈ d.support := by
      rw [Finsupp.mem_support_iff]
      have : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
      omega
    have hprod : (d.prod fun s e => a s ^ e) =
        (a s ^ (d s - p ^ N) * ∏ x ∈ d.support.erase s, a x ^ d x) * a s ^ p ^ N := by
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hsupp]
      conv_lhs => rw [show d s = (d s - p ^ N) + p ^ N from (Nat.sub_add_cancel hsd).symm, pow_add]
      ring
    rw [hprod, (mem_box_pow_of_isConst (ha0 s) N).mul_left _ J hJ, smul_zero]
end

section
variable {k : Type u} [Field k] {F Q : Type u} [Field F] [Algebra k F] [NormedField Q] [Algebra k Q]
  {p n : ℕ} [Fact p.Prime] [CharP Q p]

theorem subst_eq_of_coeff_condition {η : F →ₐ[k] Q} {Ψ : F →ₐ[k] MvPowerSeries (Fin n) Q} (hvc : IsValuationCompatible p η Ψ)
    {τ' : Type} {a b : Fin n → MvPowerSeries τ' Q} (ha0 : ∀ m, constantCoeff (a m) = 0)
    (hb0 : ∀ m, constantCoeff (b m) = 0) (h : ∀ x, subst a (Ψ x) = subst b (Ψ x)) : a = b := by
  classical
  have ha : HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  have hb : HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
  funext m
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  symm
  rw [← sub_eq_zero]
  apply eq_zero_of_mem_box hp1
  intro N
  obtain ⟨r, hh, c, -, hcoef⟩ := hvc.gen N m 2 (by norm_num)
  set D : MvPowerSeries (Fin n) Q := ∑ s, c s • Ψ (hh s) - X m with hD
  have hDbox : IsInBox (p ^ N) D := by
    intro I hI
    rw [hD, map_sub, hcoef I hI, sub_self]
  have hA := mem_box_subst (p := p) ha0 hDbox
  have hB := mem_box_subst (p := p) hb0 hDbox
  have e : ∀ (φ : MvPowerSeries (Fin n) Q →ₐ[Q] MvPowerSeries τ' Q),
      φ D = ∑ s, c s • φ (Ψ (hh s)) - φ (X m) := by
    intro φ
    rw [hD, map_sub, map_sum]
    simp only [map_smul]
  have ea : subst a D = ∑ s, c s • subst a (Ψ (hh s)) - a m := by
    have h1 := e (substAlgHom ha)
    simpa only [coe_substAlgHom, subst_X ha] using h1
  have eb : subst b D = ∑ s, c s • subst b (Ψ (hh s)) - b m := by
    have h1 := e (substAlgHom hb)
    simpa only [coe_substAlgHom, subst_X hb] using h1
  have key : subst a D - subst b D = b m - a m := by
    rw [ea, eb]
    simp only [h]
    abel
  have hfin := hA.sub hB
  rwa [key] at hfin
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
