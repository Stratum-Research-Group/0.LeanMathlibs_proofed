import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.SupNormOfClosure
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.BlowupCharts
universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ValuativeCriterion

theorem exists_uniform_bound_finset {ι : Type*} (G : Finset ι) (p : ι → ℝ → Prop) (hmono : ∀ i a b, a ≤ b → p i a → p i b)
    (h : ∀ i ∈ G, ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ p i δ) : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ i ∈ G, p i δ := by
  classical
  revert h
  refine Finset.induction_on G ?_ ?_
  · intro _
    exact ⟨0, le_rfl, zero_lt_one, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · intro a s _ ih h
    obtain ⟨δ₁, h₁0, h₁1, h₁⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨δ₂, h₂0, h₂1, h₂⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max δ₁ δ₂, le_max_of_le_left h₁0, max_lt h₁1 h₂1, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ (le_max_right _ _) h₂
    · exact hmono _ _ _ (le_max_left _ _) (h₁ i hi)

variable (hOF : HahnNormProperties.{u}) (hPL : HahnArcLiftExists.{u})
include hOF hPL

theorem subset_integralClosure_of_forall_norm_le {k P : Type u} [Field k] [CommRing P] [Algebra k P] (T : P) (aa bb : Ideal P)
    (hN : IsNoetherianRing P) (hFT : Algebra.FiniteType k P) (hT : T ∈ nonZeroDivisors P) (hbb : ∃ m : ℕ, T ^ m ∈ bb)
    (h : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P T, supNorm y aa ≤ supNorm y bb) :
    (aa : Set P) ⊆ integralClosureOfIdeal bb := by
  classical
  intro f hfa
  by_contra hf
  obtain ⟨m, hm⟩ := hbb
  haveI := hN
  have hbbFG : bb.FG := IsNoetherian.noetherian bb
  set B := _root_.Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.blowupChart bb f with hB
  haveI hFTB : Algebra.FiniteType k B := finiteType_blowupChart bb f hFT hbbFG
  obtain ⟨M, hM, hEM⟩ := Ideal.exists_le_maximal _ (exceptionalIdeal_ne_top bb f hf)
  letI : Field (B ⧸ M) := Ideal.Quotient.field M
  haveI : Algebra.FiniteType k (B ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M) (Ideal.Quotient.mkₐ_surjective k M)
  haveI : Module.Finite k (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ M)
  let κ := AlgebraicClosure k
  haveI : Module.IsTorsionFree k (B ⧸ M) := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree k κ := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Algebra.IsAlgebraic k (B ⧸ M) := Algebra.IsAlgebraic.of_finite k (B ⧸ M)
  let z : B →ₐ[k] κ := (IsAlgClosed.lift : (B ⧸ M) →ₐ[k] κ).comp (Ideal.Quotient.mkₐ k M)
  have hzM : ∀ x ∈ M, z x = 0 := by
    intro x hx
    simp only [z, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  
  have hgE := div_mem_exceptionalIdeal bb f hm
  have hgmul := div_mul_eq_algebraMap bb f hm
  have hzT : z (algebraMap P B T) = 0 := by
    have h1 : z (algebraMap P B T) ^ m = 0 := by
      rw [← map_pow, ← map_pow, ← hgmul, map_mul, hzM _ (hEM hgE), zero_mul]
    exact pow_eq_zero_iff'.1 h1 |>.1
  have hTB := algebraMap_mem_nonZeroDivisors_blowupChart bb f hT
  have hPL' := hPL
  unfold HahnArcLiftExists at hPL'
  obtain ⟨y, hy⟩ := hPL' k B (algebraMap P B T) hFTB hTB κ inferInstance z hzT
  let a := y.toAlgHom
  let yP : HahnArc k κ P T :=
    ⟨a.comp (IsScalarTower.toAlgHom k P B), y.2, y.3⟩
  have hyP : ∀ x : P, yP.toAlgHom x = a (algebraMap P B x) := fun x => rfl
  
  have hlt : ∀ x ∈ M, hahnNorm (a x) < 1 := by
    intro x hx
    rw [← residue_eq_zero_iff hOF, hy, hzM x hx]
  set N := hahnNorm (yP.toAlgHom f) with hNdef
  have hNpos : 0 < N := by
    rcases (hahnNorm_nonneg hOF (yP.toAlgHom f)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hf0 : a (algebraMap P B f) = 0 := (hahnNorm_eq_zero_iff hOF _).1 (by rw [← hyP]; exact h0.symm)
      have hT0 : a (algebraMap P B T) ^ m = 0 := by
        rw [← map_pow, ← map_pow, ← hgmul, map_mul, hf0, mul_zero]
      exact y.2 (pow_eq_zero_iff'.1 hT0).1
  
  have hgen : ∀ b ∈ bb, ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ hahnNorm (yP.toAlgHom b) ≤ δ * N := by
    intro b hb
    refine ⟨hahnNorm (a ⟨_, div_mem_blowupChart bb f hb⟩), hahnNorm_nonneg hOF _,
      hlt _ (hEM (div_mem_exceptionalIdeal bb f hb)), le_of_eq ?_⟩
    rw [hNdef, hyP, hyP, ← div_mul_eq_algebraMap bb f hb, map_mul, hahnNorm_mul hOF]
  obtain ⟨G, hG⟩ := hbbFG
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_uniform_bound_finset G
    (fun b δ => hahnNorm (yP.toAlgHom b) ≤ δ * N)
    (fun _ _ _ hab hp => hp.trans (mul_le_mul_of_nonneg_right hab hNpos.le))
    (fun b hb => hgen b (hG ▸ Ideal.subset_span hb))
  have hbound : ∀ b ∈ bb, hahnNorm (yP.toAlgHom b) ≤ δ * N := by
    intro b hb
    rw [← hG] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hδ x hx
    | zero => rw [map_zero, hahnNorm_zero hOF]; exact mul_nonneg hδ0 hNpos.le
    | add x w _ _ hx hw =>
      rw [map_add]
      exact (hahnNorm_add_le_max hOF _ _).trans (max_le hx hw)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, hahnNorm_mul hOF]
      calc hahnNorm (yP.toAlgHom c) * hahnNorm (yP.toAlgHom x) ≤ 1 * (δ * N) :=
            mul_le_mul (hahnNorm_le_one hOF _) hx (hahnNorm_nonneg hOF _) zero_le_one
        _ = δ * N := one_mul _
  have hsupb : supNorm yP (bb : Set P) ≤ δ * N := supNorm_le yP bb hbound
  have hfN : N ≤ supNorm yP (aa : Set P) := hahnNorm_apply_le_supNorm hOF yP aa hfa
  have hab := h κ inferInstance yP
  have : δ * N < N := by nlinarith
  linarith

theorem subset_integralClosure_iff_forall_norm_le : ValuativeCriterionIntegralClosure.{u} := by
  intro k P _ _ _ T aa bb hN _ hFT hT _ hbb
  exact ⟨subset_integralClosure_of_forall_norm_le hOF hPL T aa bb hN hFT hT hbb,
    fun hsub κ _ _ _ y => supNorm_le_of_subset_integralClosure hOF y aa bb hsub⟩

theorem ideal_eq_of_forall_norm_eq : IntegrallyClosedIdealsEqOfNorms.{u} := by
  intro k P _ _ _ T aa bb hN hIC hFT hT haa hbb hcla hclb hnorm
  have key := subset_integralClosure_iff_forall_norm_le hOF hPL
  unfold ValuativeCriterionIntegralClosure at key
  apply le_antisymm
  · intro x hx
    have := (key k P T aa bb hN hIC hFT hT haa hbb).1
      (fun κ _ _ hκ y => (hnorm κ hκ y).le) hx
    rw [hclb] at this
    exact this
  · intro x hx
    have := (key k P T bb aa hN hIC hFT hT hbb haa).1
      (fun κ _ _ hκ y => (hnorm κ hκ y).ge) hx
    rw [hcla] at this
    exact this

end ValuativeCriterion

theorem valuative_criterion_integralClosure_of_basics (hOF : HahnNormProperties.{u}) (hPL : HahnArcLiftExists.{u}) : ValuativeCriterionIntegralClosure.{u} := by
  exact ValuativeCriterion.subset_integralClosure_iff_forall_norm_le hOF hPL

theorem ideal_eq_of_forall_norm_eq_of_basics (hOF : HahnNormProperties.{u}) (hPL : HahnArcLiftExists.{u}) : IntegrallyClosedIdealsEqOfNorms.{u} := by
  exact ValuativeCriterion.ideal_eq_of_forall_norm_eq hOF hPL

end Desingularization.FunctorialResolution.FormalTubes
