import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TailMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRootsAsHenselianFunctions
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k]

theorem map_eval_map_aeval {R₀ B B' : Type*} [CommRing R₀] [CommRing B] [CommRing B'] [Algebra R₀ B] [Algebra R₀ B']
    (φ : B →ₐ[R₀] B') {ι : Type*} (G : Polynomial (MvPolynomial ι R₀)) (t : ι → B) (y : B) :
    φ ((G.map (MvPolynomial.aeval t).toRingHom).eval y) =
      (G.map (MvPolynomial.aeval fun i => φ (t i)).toRingHom).eval (φ y) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  change (φ : B →+* B') _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  rw [← MvPolynomial.comp_aeval]; rfl

def polynomialsOver {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (L : IntermediateField k Ω)
    (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) L[X] where
  carrier := {p | ∀ m, ((p.coeff m : L) : Ω) ∈ R}
  mul_mem' := fun {p q} hp hq m => by
    simp only [Set.mem_ofPred_eq] at *
    rw [Polynomial.coeff_mul]; push_cast
    exact sum_mem fun x _ => mul_mem (hp _) (hq _)
  add_mem' := fun {p q} hp hq m => by
    simp only [Set.mem_ofPred_eq] at *
    rw [Polynomial.coeff_add]; push_cast; exact add_mem (hp m) (hq m)
  algebraMap_mem' := fun c m => by
    show ((((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) L[X]) c).coeff m : L) : Ω) ∈ R
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · have e : ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) L c : L) : Ω) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω c := rfl
      rw [e]; exact algebraMap_mem R c
    · rw [IntermediateField.coe_zero]; exact zero_mem _

theorem eval_map_aeval_mem {R₀ B : Type*} [CommRing R₀] [CommRing B] [Algebra R₀ B] (T : Subalgebra R₀ B) {ι : Type*}
    (G : Polynomial (MvPolynomial ι R₀)) (t : ι → B) (ht : ∀ i, t i ∈ T) (y : B) (hy : y ∈ T) :
    (G.map (MvPolynomial.aeval t).toRingHom).eval y ∈ T := by
  rw [Polynomial.eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hy _)
  rw [Polynomial.coeff_map]
  have : (MvPolynomial.aeval t) (G.coeff i) ∈ Algebra.adjoin R₀ (Set.range t) := by
    rw [← MvPolynomial.aeval_range]; exact ⟨_, rfl⟩
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ht i) this

theorem coeff_eval_trunc_eq_zero_of_root {R₀ L : Type*} [CommRing R₀] [Field L] [Algebra R₀ L] (τ : L →ₐ[R₀] PowerSeries L) {ι : Type*}
    (G : Polynomial (MvPolynomial ι R₀)) (tt : ι → L) (θ : L)
    (hroot : (G.map (MvPolynomial.aeval tt).toRingHom).eval θ = 0) (ptt : ι → L[X]) (E : ℕ)
    (hptt : ∀ i, ∀ m < E, (ptt i).coeff m = PowerSeries.coeff m (τ (tt i))) :
    ∀ m < E, ((G.map (MvPolynomial.aeval ptt).toRingHom).eval (PowerSeries.trunc E (τ θ))).coeff m = 0 := by
  intro m hm
  set I : Ideal (PowerSeries L) := Ideal.span {PowerSeries.X ^ E} with hI
  have hmod : ∀ p q : PowerSeries L, (∀ m < E, PowerSeries.coeff m p = PowerSeries.coeff m q) →
      Ideal.Quotient.mk I p = Ideal.Quotient.mk I q := by
    intro p q h
    rw [Ideal.Quotient.eq, hI, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro n hn; rw [map_sub, h n hn, sub_self]
  set φ : L[X] →ₐ[R₀] PowerSeries L := (Polynomial.coeToPowerSeries.algHom L).restrictScalars R₀
  set q : PowerSeries L →ₐ[R₀] PowerSeries L ⧸ I := (Ideal.Quotient.mkₐ L I).restrictScalars R₀
  set Pz := (G.map (MvPolynomial.aeval ptt).toRingHom).eval (PowerSeries.trunc E (τ θ)) with hPz
  have h1 := map_eval_map_aeval (q.comp φ) G ptt (PowerSeries.trunc E (τ θ))
  have h2 := map_eval_map_aeval (q.comp τ) G tt θ
  rw [hroot, map_zero] at h2
  have e1 : ∀ i, (q.comp φ) (ptt i) = (q.comp τ) (tt i) := fun i => hmod _ _ fun m hm => by
    show PowerSeries.coeff m ((ptt i : L[X]) : PowerSeries L) = _
    rw [Polynomial.coeff_coe, hptt i m hm]; rfl
  have e2 : (q.comp φ) (PowerSeries.trunc E (τ θ)) = (q.comp τ) θ := hmod _ _ fun m hm => by
    show PowerSeries.coeff m ((PowerSeries.trunc E (τ θ) : L[X]) : PowerSeries L) = _
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm]; rfl
  simp only [e1, e2] at h1
  rw [← h2] at h1
  have h3 : Ideal.Quotient.mk I ((Pz : L[X]) : PowerSeries L) = 0 := h1
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h3
  have := h3 m hm
  rwa [Polynomial.coeff_coe] at this

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sub_sum_range_lt_one (c : ℕ → Ω) (s x : Ω) (hs : HasSum (fun e => c e * x ^ e) s) (hc : ∀ e, ‖c e‖ ≤ 1)
    (hx : ‖x‖ < 1) (E : ℕ) (hE : 0 < E) : ‖s - ∑ e ∈ Finset.range E, c e * x ^ e‖ < 1 := by
  have h1 := (hasSum_nat_add_iff' E).2 hs
  rw [← h1.tsum_eq]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (C := ‖x‖ ^ E)
    (by positivity) fun e => ?_) (pow_lt_one₀ (norm_nonneg _) hx hE.ne')
  rw [norm_mul, norm_pow, pow_add]
  calc ‖c (e + E)‖ * (‖x‖ ^ e * ‖x‖ ^ E) ≤ 1 * (1 * ‖x‖ ^ E) := by
        gcongr
        · exact hc _
        · exact pow_le_one₀ (norm_nonneg _) hx.le
    _ = ‖x‖ ^ E := by ring

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
