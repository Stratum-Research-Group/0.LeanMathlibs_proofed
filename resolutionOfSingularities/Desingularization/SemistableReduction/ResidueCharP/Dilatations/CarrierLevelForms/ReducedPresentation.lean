import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EigenGrading
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries Desingularization.SemistableReduction.LevelIdeals.WeightGrading

section
variable {Ξ K K' : Type u} [CommRing Ξ] [Field K] [Field K'] {kk : Type u} [Field kk] [Algebra kk K'] {k : Type u} [Field k] {vk : Valuation k ℝ≥0}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {ι : Ξ →+* K} {r : Ξ →+* K'}

private theorem map_prod_one_add_X_pow {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ} (a : Fin N → ℕ) :
    map φ (∏ i : Fin N, (1 + X i : MvPowerSeries (Fin N) R) ^ a i) = ∏ i : Fin N, (1 + X i : MvPowerSeries (Fin N) S) ^ a i := by
  rw [map_prod]
  simp only [map_pow, map_add, map_one, map_X]

theorem mem_weightSubmodule_of_eq_mul {N j : ℕ} (τ' : K' →ₐ[kk] MvPowerSeries (Fin N) K') (e : Fin N → Fin j) (l : Fin j → ℤ) (x : K')
    (h : τ' x * ∏ i : Fin N, (1 + X i) ^ (-l (e i)).toNat = C x * ∏ i : Fin N, (1 + X i) ^ (l (e i)).toNat) : x ∈ weightSubmodule τ' e l := by
  rw [mem_weightSubmodule]
  set A : (MvPowerSeries (Fin N) K')ˣ := ∏ i : Fin N, oneAddXUnit i ^ (-l (e i)).toNat
  set B : (MvPowerSeries (Fin N) K')ˣ := ∏ i : Fin N, oneAddXUnit i ^ (l (e i)).toNat
  have hA : (A : MvPowerSeries (Fin N) K') = ∏ i : Fin N, (1 + X i) ^ (-l (e i)).toNat := by
    simp only [A, Units.coe_prod, Units.val_pow_eq_pow_val, coe_oneAddXUnit]
  have hB : (B : MvPowerSeries (Fin N) K') = ∏ i : Fin N, (1 + X i) ^ (l (e i)).toNat := by
    simp only [B, Units.coe_prod, Units.val_pow_eq_pow_val, coe_oneAddXUnit]
  have hch : characterUnit (K' := K') e l = B * A⁻¹ := by
    simp only [characterUnit, A, B, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, Int.toNat_sub_toNat_neg]
  rw [← hA, ← hB] at h
  rw [hch, Units.val_mul, ← mul_assoc, ← h, mul_assoc, Units.mul_inv, mul_one]

theorem eq_mul_of_mem_weightSubmodule {N j : ℕ} (τ' : K' →ₐ[kk] MvPowerSeries (Fin N) K') (e : Fin N → Fin j) (l : Fin j → ℤ) (x : K') (hx : x ∈ weightSubmodule τ' e l) :
    τ' x * ∏ i : Fin N, (1 + X i) ^ (-l (e i)).toNat = C x * ∏ i : Fin N, (1 + X i) ^ (l (e i)).toNat := by
  rw [mem_weightSubmodule] at hx
  set A : (MvPowerSeries (Fin N) K')ˣ := ∏ i : Fin N, oneAddXUnit i ^ (-l (e i)).toNat
  set B : (MvPowerSeries (Fin N) K')ˣ := ∏ i : Fin N, oneAddXUnit i ^ (l (e i)).toNat
  have hA : (A : MvPowerSeries (Fin N) K') = ∏ i : Fin N, (1 + X i) ^ (-l (e i)).toNat := by
    simp only [A, Units.coe_prod, Units.val_pow_eq_pow_val, coe_oneAddXUnit]
  have hB : (B : MvPowerSeries (Fin N) K') = ∏ i : Fin N, (1 + X i) ^ (l (e i)).toNat := by
    simp only [B, Units.coe_prod, Units.val_pow_eq_pow_val, coe_oneAddXUnit]
  have hch : characterUnit (K' := K') e l = B * A⁻¹ := by
    simp only [characterUnit, A, B, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, Int.toNat_sub_toNat_neg]
  rw [← hA, ← hB, hx, hch, Units.val_mul, mul_assoc, mul_assoc, Units.inv_mul, mul_one]

theorem mem_weightSubmodule_of_isInducedPresentation {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hι : Function.Injective ι) (hind : IsInducedPresentation ι r p p') {j : ℕ}
    (h : p.N = j) (l : Fin j → ℤ) (f : Ξ)
    (hf : p.τ (ι f) * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat = C (ι f) * ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat)
    (h' : p'.N = j) : r f ∈ weightSubmodule p'.τ (Fin.cast h') l := by
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  dsimp only at hN h'
  subst hN
  rw [isInducedPresentation_mk_iff] at hind
  obtain ⟨-, -, hI⟩ := hind
  obtain ⟨Gs, ha, hb⟩ := hI f
  apply mem_weightSubmodule_of_eq_mul
  have hΞ : Gs * ∏ i : Fin p.N, (1 + X i : MvPowerSeries (Fin p.N) Ξ) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin p.N, (1 + X i : MvPowerSeries (Fin p.N) Ξ) ^ (l (Fin.cast h i)).toNat := by
    apply map_injective hι
    rw [map_mul, map_mul, map_prod_one_add_X_pow, map_prod_one_add_X_pow, ha, map_C]
    exact hf
  have hr := congrArg (map r) hΞ
  rw [map_mul, map_mul, map_prod_one_add_X_pow, map_prod_one_add_X_pow, hb, map_C] at hr
  exact hr
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField}
  {K' : Type u} [Field K'] [Algebra kk K']

theorem subalgebraToField_injective (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) : Function.Injective (subalgebraToField L ξ) :=
  fun a b h => Subtype.ext (L.incl.injective h)

theorem expansion_subalgebraToField_algebraMap_eq_C (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (c : L.valuation.integer) :
    p.τ (subalgebraToField L ξ (algebraMap L.valuation.integer ξ c)) = C (subalgebraToField L ξ (algebraMap L.valuation.integer ξ c)) := by
  have h : subalgebraToField L ξ (algebraMap L.valuation.integer ξ c) = algebraMap g.Eb K ((c : L.E) : g.Eb) := L.compat (c : L.E)
  rw [h, p.τ.commutes, MvPowerSeries.algebraMap_apply]

theorem exists_inducesReducedPresentation {ρ : ξ →+* K'} (hρ : IsResidueMap L ξ ρ) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hT : p.T = 1)
    (hkξ : PresentationPreserves L p (ξ : Set L.FormField)) (hkm : PresentationPreserves L p (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ)) : ∃ p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K', InducesReducedPresentation ρ p p' := by
  have hι := subalgebraToField_injective L ξ
  obtain ⟨p', hp'⟩ := IsInducedPresentation.exists_of_expansion_coeff_mem_range (ι := subalgebraToField L ξ) (r := ρ) hι hρ.surj p
    (fun f d => by
      obtain ⟨c, hc, e⟩ := hkξ (f : L.FormField) f.2 d
      exact ⟨⟨c, hc⟩, e⟩)
    (fun f hf d c hc => by
      have hm : (f : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := (hρ.ker f).1 hf
      obtain ⟨c', hc', e'⟩ := hkm (f : L.FormField) hm d
      have hcc : c = ⟨c', hc'.1⟩ := hι (hc.trans e'.symm)
      rw [hcc]
      exact (hρ.ker _).2 hc')
    ⟨1, by rw [map_one, hT]⟩
    (fun a => by
      obtain ⟨c, rfl⟩ := residueMap_comp_levelIntegerToInteger_surjective L.toDiscreteSubfieldOver a
      exact ⟨algebraMap L.valuation.integer ξ c, hρ.compat c, expansion_subalgebraToField_algebraMap_eq_C p c⟩)
  exact ⟨p', (induces_iff_induces_comp_inclusion ρ p p').2 hp'⟩

end

end Desingularization.SemistableReduction.LevelIdeals
