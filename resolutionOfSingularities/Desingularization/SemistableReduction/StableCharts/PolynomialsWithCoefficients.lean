import Desingularization.SemistableReduction.StableCharts.TailsMembership
import Desingularization.SemistableReduction.StableCharts.HenselRoots
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace JetApproximation
variable {k : Type u} [Field k]

theorem map_eval_map_aeval {B B' : Type*} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B'] (φ : B →ₐ[k] B') {D : ℕ}
    (G : Polynomial (MvPolynomial (Fin D) k)) (t : Fin D → B) (y : B) :
    φ ((G.map (MvPolynomial.aeval t).toRingHom).eval y) =
      (G.map (MvPolynomial.aeval fun i => φ (t i)).toRingHom).eval (φ y) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  change (φ : B →+* B') _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  rw [← MvPolynomial.comp_aeval]; rfl

def polynomialsWithCoeffsIn {Ω : Type u} [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω) (R : Subalgebra k Ω) : Subalgebra k L[X] where
  carrier := {p | ∀ m, ((p.coeff m : L) : Ω) ∈ R}
  mul_mem' := fun {p q} hp hq m => by
    simp only [Set.mem_ofPred_eq] at *
    rw [Polynomial.coeff_mul]; push_cast
    exact sum_mem fun x _ => mul_mem (hp _) (hq _)
  add_mem' := fun {p q} hp hq m => by
    simp only [Set.mem_ofPred_eq] at *
    rw [Polynomial.coeff_add]; push_cast; exact add_mem (hp m) (hq m)
  algebraMap_mem' := fun c m => by
    show ((((algebraMap k L[X]) c).coeff m : L) : Ω) ∈ R
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · exact algebraMap_mem R c
    · rw [IntermediateField.coe_zero]; exact zero_mem _

theorem eval_map_aeval_mem {B : Type*} [CommRing B] [Algebra k B] (T : Subalgebra k B) {D : ℕ}
    (G : Polynomial (MvPolynomial (Fin D) k)) (t : Fin D → B) (ht : ∀ i, t i ∈ T) (y : B) (hy : y ∈ T) :
    (G.map (MvPolynomial.aeval t).toRingHom).eval y ∈ T := by
  rw [Polynomial.eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hy _)
  rw [Polynomial.coeff_map]
  have : (MvPolynomial.aeval t) (G.coeff i) ∈ Algebra.adjoin k (Set.range t) := by
    rw [← MvPolynomial.aeval_range]; exact ⟨_, rfl⟩
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ht i) this

theorem coeff_eval_trunc_eq_zero_of_lt {L : Type*} [Field L] [Algebra k L] (τ : L →ₐ[k] PowerSeries L) {D : ℕ}
    (G : Polynomial (MvPolynomial (Fin D) k)) (tt : Fin D → L) (θ : L)
    (hroot : (G.map (MvPolynomial.aeval tt).toRingHom).eval θ = 0) (ptt : Fin D → L[X])
    (hptt : ∀ i, (ptt i : PowerSeries L) = τ (tt i)) (E : ℕ) :
    ∀ m < E, ((G.map (MvPolynomial.aeval ptt).toRingHom).eval (PowerSeries.trunc E (τ θ))).coeff m = 0 := by
  intro m hm
  set φ : L[X] →ₐ[k] PowerSeries L := (Polynomial.coeToPowerSeries.algHom L).restrictScalars k
  have hφ : ∀ p : L[X], φ p = (p : PowerSeries L) := fun p => rfl
  have hP := map_eval_map_aeval φ G ptt (PowerSeries.trunc E (τ θ))
  simp only [hφ, hptt] at hP
  have h0 := map_eval_map_aeval τ G tt θ
  rw [hroot, map_zero] at h0
  have hd : (PowerSeries.X : PowerSeries L) ^ E ∣
      (((G.map (MvPolynomial.aeval ptt).toRingHom).eval (PowerSeries.trunc E (τ θ)) : L[X]) : PowerSeries L) := by
    rw [hP]
    have key : (G.map (MvPolynomial.aeval fun i => τ (tt i)).toRingHom).eval
        ((PowerSeries.trunc E (τ θ) : L[X]) : PowerSeries L) =
        (G.map (MvPolynomial.aeval fun i => τ (tt i)).toRingHom).eval
        ((PowerSeries.trunc E (τ θ) : L[X]) : PowerSeries L) -
        (G.map (MvPolynomial.aeval fun i => τ (tt i)).toRingHom).eval (τ θ) := by rw [← h0, sub_zero]
    rw [key]
    refine dvd_trans ?_ (Polynomial.sub_dvd_eval_sub _ _ _)
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hn, sub_self]
  have := (PowerSeries.X_pow_dvd_iff.1 hd) m hm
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

end JetApproximation
end Desingularization.SemistableReduction.FormalFlows
