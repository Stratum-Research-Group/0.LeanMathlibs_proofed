import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointCompatibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace UltrametricEstimates

theorem normValuation_lt_iff {a b : Ω} : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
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

theorem norm_mul_sub_mul_lt {a b a' b' : Ω} (h : ‖a - b‖ < ‖b‖) (h' : ‖a' - b'‖ < ‖b'‖) :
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

theorem norm_sub_lt_of_norm_mul_sub_lt {a b a' b' : Ω} (h : ‖a * a' - b * b'‖ < ‖b * b'‖) (h' : ‖a' - b'‖ < ‖b'‖) :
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

theorem norm_pow_sub_pow_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) (n : ℕ) : ‖a ^ n - b ^ n‖ < ‖b ^ n‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact norm_mul_sub_mul_lt ih h

theorem norm_prod_sub_prod_lt {ι : Type*} (s : Finset ι) (f g : ι → Ω) (h : ∀ i, ‖f i - g i‖ < ‖g i‖) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < ‖∏ i ∈ s, g i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj]; exact norm_mul_sub_mul_lt (h j) ih

end UltrametricEstimates

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.UltrametricEstimates in
theorem isPt_of_inBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (h : IsInUnitBall (normValuation Ω) C.R C.x π) : IsCentredPoint C.R C.x π := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h1 : ‖π f - f‖ < 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.UltrametricEstimates.normValuation_lt_one_iff.1 (h.1 f)
    have hf1 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_valuationChart_ring C f f.2
    have hle : ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
      have := norm_add_le_max (π f - f) (f : Ω); rwa [sub_add_cancel] at this
    exact ⟨hle.trans (max_le h1.le hf1), fun hlt => lt_of_le_of_lt hle (max_lt h1 hlt)⟩
  · have := normValuation_lt_iff.1 (h.2 i f hf)
    rw [hf] at this
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.UltrametricEstimates.norm_eq_of_norm_sub_lt this

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.UltrametricEstimates in
theorem norm_sub_lt_norm_of_mono_of_close {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRLeT : C.R ≤ T)
    (ψ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1)
    (hx : ∀ j, ‖ψ ⟨C.x j, hRLeT (C.x_mem j).1⟩ - C.x j‖ < ‖C.x j‖)
    {μ : Ω} (hμ : C.IsMonomial μ) (hμT : μ ∈ C.R) : ‖ψ ⟨μ, hRLeT hμT⟩ - μ‖ < ‖μ‖ := by
  classical
  obtain ⟨γ, hγ, e, heR, he1, c, rfl⟩ := hμ
  obtain ⟨g₁, g₂, hg₁, hg₂, hgg⟩ := BallDynamics.BallPointCompatibility.exists_groundValuationRing_mul_eq (Ω := Ω) γ hγ
  have he : ‖e‖ = 1 := congrArg NNReal.toReal he1
  let xT : Fin C.r → T := fun j => ⟨C.x j, hRLeT (C.x_mem j).1⟩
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
  let eT : T := ⟨e, hRLeT heR⟩
  let μT : T := ⟨algebraMap k Ω γ * e * ∏ j, C.x j ^ c j, hRLeT hμT⟩
  have key : (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) T g₁ * μT) * Bm = (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) T g₂ * eT) * A := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hA, hBm, eT, μT]
    rw [hprod, ← hgg]
    field_simp
  have hk := congrArg ψ key
  simp only [map_mul, AlgHom.commutes] at hk
  have keyΩ : (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ * (algebraMap k Ω γ * e * ∏ j, C.x j ^ c j)) * (Bm : Ω) =
      (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * e) * (A : Ω) := by
    have := congrArg Subtype.val key
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using this
  have hrE : ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * ψ eT - algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * e‖ < ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₂ * e‖ := by
    rw [← mul_sub, norm_mul, norm_mul, he, mul_one]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hg₂) (h1 eT)
  have hrA : ‖ψ A - A‖ < ‖(A : Ω)‖ := by
    rw [hA]; simp only [A, map_prod, map_pow]
    exact norm_prod_sub_prod_lt Finset.univ (fun j => ψ (xT j) ^ cp j) (fun j => C.x j ^ cp j) fun j => norm_pow_sub_pow_lt (hx j) (cp j)
  have hrB : ‖ψ Bm - Bm‖ < ‖(Bm : Ω)‖ := by
    rw [hBm]; simp only [Bm, map_prod, map_pow]
    exact norm_prod_sub_prod_lt Finset.univ (fun j => ψ (xT j) ^ cm j) (fun j => C.x j ^ cm j) fun j => norm_pow_sub_pow_lt (hx j) (cm j)
  have hrel : ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ * ψ μT - algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ * (algebraMap k Ω γ * e * ∏ j, C.x j ^ c j)‖ <
      ‖algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω g₁ * (algebraMap k Ω γ * e * ∏ j, C.x j ^ c j)‖ := by
    refine norm_sub_lt_of_norm_mul_sub_lt (a' := ψ Bm) (b' := (Bm : Ω)) ?_ hrB
    rw [hk, keyΩ]; exact norm_mul_sub_mul_lt hrE hrA
  rw [← mul_sub, norm_mul, norm_mul] at hrel
  exact lt_of_mul_lt_mul_left hrel (norm_nonneg _)

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.UltrametricEstimates in
theorem inBall_comp_inclusion {L : IntermediateField k Ω} (C C' : ValuationChart (normValuation Ω) L) (h : C.R ≤ C'.R) (hM : ∀ i, C'.IsMonomial (C.x i))
    (π : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) C'.R C'.x π) : IsInUnitBall (normValuation Ω) C.R C.x (π.comp (Subalgebra.inclusion h)) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have := hπ.1 (Subalgebra.inclusion h f)
    rw [Subalgebra.coe_inclusion] at this
    exact this
  · have hfi : Subalgebra.inclusion h f = ⟨C.x i, h (C.x_mem i).1⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_inclusion, hf])
    rw [AlgHom.comp_apply, hfi, hf]
    exact normValuation_lt_iff.2 (norm_sub_lt_norm_of_mono_of_close C' C'.R le_rfl π (fun g => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.UltrametricEstimates.normValuation_lt_one_iff.1 (hπ.1 g))
      (fun j => normValuation_lt_iff.1 (hπ.2 j ⟨C'.x j, (C'.x_mem j).1⟩ rfl)) (hM i) (h (C.x_mem i).1))

theorem exists_isInUnitBall_comp_inclusion_eq_of_toric (hTP : PointsExtendToToricRefinement k Ω) {L : IntermediateField k Ω} (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C')
    (h : C.R ≤ C'.R) (π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) :
    ∃ π', IsInUnitBall (normValuation Ω) C'.R C'.x π' ∧ π'.comp (Subalgebra.inclusion h) = π := by
  obtain ⟨π', -, hc, hb⟩ := hTP L C C' h hT π (isPt_of_inBall C π hπ)
  exact ⟨π', hb hπ, hc⟩

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
