import Desingularization.LogResolution.StableChartRefinement.BallConclusion
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace UltrametricEstimates

theorem normValuation_lt_normValuation_iff {a b : Ω} : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  show ‖a‖₊ < ‖b‖₊ ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem normValuation_lt_one_iff {a : Ω} : normValuation Ω a < 1 ↔ ‖a‖ < 1 := by
  show ‖a‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_add_le_max (a b : Ω) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

theorem norm_sub_le_max (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact norm_add_le_max _ _

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    have := norm_add_le_max (a - b) b; rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := norm_sub_le_max a (a - b); rwa [sub_sub_cancel] at this
  rcases le_total ‖a‖ ‖a - b‖ with h3 | h3
  · rw [max_eq_right h3] at h2; linarith
  · rw [max_eq_left h3] at h2; rw [max_eq_right h.le] at h1; linarith

theorem norm_mul_sub_mul_lt_norm_mul {a b a' b' : Ω} (h : ‖a - b‖ < ‖b‖) (h' : ‖a' - b'‖ < ‖b'‖) :
    ‖a * a' - b * b'‖ < ‖b * b'‖ := by
  have hn' : ‖a'‖ = ‖b'‖ := norm_eq_of_norm_sub_lt h'
  have hb : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hb' : 0 < ‖b'‖ := lt_of_le_of_lt (norm_nonneg _) h'
  have e : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  have hbb : ‖b * b'‖ = ‖b‖ * ‖b'‖ := norm_mul _ _
  rw [e, hbb]
  refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hn']; exact mul_lt_mul_of_pos_right h hb'
  · rw [norm_mul]; exact mul_lt_mul_of_pos_left h' hb

theorem norm_sub_lt_norm_cancel_right {a b a' b' : Ω} (h : ‖a * a' - b * b'‖ < ‖b * b'‖) (h' : ‖a' - b'‖ < ‖b'‖) :
    ‖a - b‖ < ‖b‖ := by
  have hn' : ‖a'‖ = ‖b'‖ := norm_eq_of_norm_sub_lt h'
  have hb' : 0 < ‖b'‖ := lt_of_le_of_lt (norm_nonneg _) h'
  have hb : 0 < ‖b‖ := by
    rcases (norm_nonneg b).lt_or_eq with hb | hb
    · exact hb
    · exfalso; rw [norm_mul, ← hb, zero_mul] at h; exact absurd h (not_lt.2 (norm_nonneg _))
  have e : (a - b) * a' = (a * a' - b * b') - b * (a' - b') := by ring
  have h2 : ‖b * (a' - b')‖ < ‖b * b'‖ := by
    rw [norm_mul, norm_mul]; exact mul_lt_mul_of_pos_left h' hb
  have h3 : ‖(a - b) * a'‖ < ‖b * b'‖ := by
    rw [e]; exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt h h2)
  rw [norm_mul, norm_mul, hn'] at h3
  exact lt_of_mul_lt_mul_right h3 hb'.le

theorem norm_pow_sub_pow_lt_norm_pow {a b : Ω} (h : ‖a - b‖ < ‖b‖) (n : ℕ) : ‖a ^ n - b ^ n‖ < ‖b ^ n‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact norm_mul_sub_mul_lt_norm_mul ih h

theorem norm_prod_sub_prod_lt_norm_prod {ι : Type*} (s : Finset ι) (f g : ι → Ω) (h : ∀ i, ‖f i - g i‖ < ‖g i‖) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < ‖∏ i ∈ s, g i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj]; exact norm_mul_sub_mul_lt_norm_mul (h j) ih

end UltrametricEstimates

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates in
theorem isCenteredPoint_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (π : C.R →ₐ[k] Ω)
    (h : IsInUnitBall (normValuation Ω) C.R C.x π) : IsCentredPoint C.R C.x π := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h1 : ‖π f - f‖ < 1 := Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates.normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one h f)
    have hf1 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C f f.2
    have hle : ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
      have := norm_add_le_max (π f - f) (f : Ω); rwa [sub_add_cancel] at this
    exact ⟨hle.trans (max_le h1.le hf1), fun hlt => lt_of_le_of_lt hle (max_lt h1 hlt)⟩
  · have := normValuation_lt_normValuation_iff.1 (h.2 i f hf)
    rw [hf] at this
    exact Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates.norm_eq_of_norm_sub_lt this

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates in
theorem norm_sub_lt_norm_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (T : Subalgebra k Ω) (hChartLeT : C.R ≤ T)
    (ψ : T →ₐ[k] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1)
    (hx : ∀ j, ‖ψ ⟨C.x j, hChartLeT (C.x_mem j).1⟩ - C.x j‖ < ‖C.x j‖)
    {μ : Ω} (hμ : C.IsMonomial μ) (hμT : μ ∈ C.R) : ‖ψ ⟨μ, hChartLeT hμT⟩ - μ‖ < ‖μ‖ := by
  classical
  obtain ⟨e, heR, he1, c, rfl⟩ := hμ
  have he : ‖e‖ = 1 := congrArg NNReal.toReal he1
  let xT : Fin C.r → T := fun j => ⟨C.x j, hChartLeT (C.x_mem j).1⟩
  have hx0 : ∀ j, C.x j ≠ 0 := fun j => C.valIndep.1 j
  let cp : Fin C.r → ℕ := fun j => (c j).toNat
  let cm : Fin C.r → ℕ := fun j => (-c j).toNat
  have hc : ∀ j, C.x j ^ c j = C.x j ^ cp j / C.x j ^ cm j := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]
    congr 1; simp only [cp, cm]; omega
  have hprod : ∏ j, C.x j ^ c j = (∏ j, C.x j ^ cp j) / ∏ j, C.x j ^ cm j := by
    rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun j _ => hc j
  have hBm0 : ∏ j, C.x j ^ cm j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  let A : T := ∏ j, xT j ^ cp j
  let Bm : T := ∏ j, xT j ^ cm j
  have hA : (A : Ω) = ∏ j, C.x j ^ cp j := by simp [A, xT]
  have hBm : (Bm : Ω) = ∏ j, C.x j ^ cm j := by simp [Bm, xT]
  let eT : T := ⟨e, hChartLeT heR⟩
  have key : (⟨e * ∏ j, C.x j ^ c j, hChartLeT hμT⟩ : T) * Bm = eT * A := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hA, hBm, eT]
    rw [hprod, mul_assoc, div_mul_cancel₀ _ hBm0]
  have hk := congrArg ψ key
  simp only [map_mul] at hk
  have keyΩ : (e * ∏ j, C.x j ^ c j) * (Bm : Ω) = e * (A : Ω) := congrArg Subtype.val key
  have hrE : ‖ψ eT - e‖ < ‖e‖ := by rw [he]; exact h1 eT
  have hrA : ‖ψ A - A‖ < ‖(A : Ω)‖ := by
    rw [hA]; simp only [A, map_prod, map_pow]
    exact norm_prod_sub_prod_lt_norm_prod Finset.univ (fun j => ψ (xT j) ^ cp j) (fun j => C.x j ^ cp j) fun j => norm_pow_sub_pow_lt_norm_pow (hx j) (cp j)
  have hrB : ‖ψ Bm - Bm‖ < ‖(Bm : Ω)‖ := by
    rw [hBm]; simp only [Bm, map_prod, map_pow]
    exact norm_prod_sub_prod_lt_norm_prod Finset.univ (fun j => ψ (xT j) ^ cm j) (fun j => C.x j ^ cm j) fun j => norm_pow_sub_pow_lt_norm_pow (hx j) (cm j)
  refine norm_sub_lt_norm_cancel_right (a' := ψ Bm) (b' := (Bm : Ω)) ?_ hrB
  rw [hk, keyΩ]; exact norm_mul_sub_mul_lt_norm_mul hrE hrA

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates in
theorem isInUnitBall_comp_inclusion {L : IntermediateField k Ω} (C C' : ValuationChart (normValuation Ω) L) (h : C.R ≤ C'.R) (hM : ∀ i, C'.IsMonomial (C.x i))
    (π : C'.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) C'.R C'.x π) : IsInUnitBall (normValuation Ω) C.R C.x (π.comp (Subalgebra.inclusion h)) := by
  obtain ⟨θ, hθ, hθ'⟩ := hπ.1
  refine ⟨⟨θ, hθ, fun f => ?_⟩, fun i f hf => ?_⟩
  · have := hθ' (Subalgebra.inclusion h f)
    rw [Subalgebra.coe_inclusion] at this
    exact this
  · have hfi : Subalgebra.inclusion h f = ⟨C.x i, h (C.x_mem i).1⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_inclusion, hf])
    rw [AlgHom.comp_apply, hfi, hf]
    exact normValuation_lt_normValuation_iff.2 (norm_sub_lt_norm_of_isMonomial C' C'.R le_rfl π (fun g => Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.UltrametricEstimates.normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one hπ g))
      (fun j => normValuation_lt_normValuation_iff.1 (hπ.2 j ⟨C'.x j, (C'.x_mem j).1⟩ rfl)) (hM i) (h (C.x_mem i).1))

theorem exists_inBall_comp_inclusion_eq (hTP : PointsExtendToToricRefinement k Ω) {L : IntermediateField k Ω} (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C')
    (h : C.R ≤ C'.R) (π : C.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) :
    ∃ π', IsInUnitBall (normValuation Ω) C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π := by
  obtain ⟨π', -, hc, hb⟩ := hTP L C C' h hT π (isCenteredPoint_of_isInUnitBall C π hπ)
  exact ⟨π', hb hπ, hc⟩

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
