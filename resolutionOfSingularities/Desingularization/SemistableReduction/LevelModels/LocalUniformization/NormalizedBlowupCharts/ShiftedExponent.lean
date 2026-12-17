import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CoefficientSumBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DeformationFixesTorusInvariantSeminorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

noncomputable def shiftedExponent {N j : ℕ} (h : N = j) (M : ℕ) (l : Fin j → ℤ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (l (Fin.cast h i) + M).toNat

theorem shiftedExponent_apply {N j : ℕ} (h : N = j) (M : ℕ) (l : Fin j → ℤ) (i : Fin N) :
    shiftedExponent h M l i = (l (Fin.cast h i) + M).toNat := by
  simp [shiftedExponent]

theorem expansion_mul_onePlusXPow_eq_C_mul_shiftedExponent {j : ℕ} (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (h : tor.N = j)
    (ht : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin tor.N, (1 + X i) ^ (l (Fin.cast h i)).toNat)
    (M : ℕ) (l : Fin j → ℤ) (hM : ∀ i, (-l i).toNat ≤ M) (f : K) (hf : f ∈ G.pc l) :
    tor.τ f * onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M)) = C f * onePlusXPow K (shiftedExponent h M l) := by
  have e1 : onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M)) =
      (∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat) *
        ∏ i : Fin tor.N, (1 + X i) ^ (M - (-l (Fin.cast h i)).toNat) := by
    rw [onePlusXPow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    have := hM (Fin.cast h i)
    simp
    omega
  have e2 : onePlusXPow K (shiftedExponent h M l) = (∏ i : Fin tor.N, (1 + X i) ^ (l (Fin.cast h i)).toNat) *
      ∏ i : Fin tor.N, (1 + X i) ^ (M - (-l (Fin.cast h i)).toNat) := by
    rw [onePlusXPow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, shiftedExponent_apply]
    congr 1
    have := hM (Fin.cast h i)
    omega
  rw [e1, e2, ← mul_assoc, ht l f hf, mul_assoc]

theorem toFun_component_le_toFun_sum {j : ℕ} (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (htor : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor) (η : SeminormPoint vk K)
    (hfix : IsInvariantUnderUnitPolydisc η tor.τ) (s : Finset (Fin j → ℤ)) (g : (Fin j → ℤ) → K)
    (hg : ∀ l ∈ s, g l ∈ G.pc l ∧ g l ∈ η.R) :
    ∀ l ∈ s, η.v (g l) ≤ η.v (∑ l ∈ s, g l) := by
  classical
  obtain ⟨-, -, h, ht⟩ := htor
  have hf : (∑ l ∈ s, g l) ∈ η.R := Subalgebra.sum_mem _ fun l hl => (hg l hl).2
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ l ∈ s, ∀ i, (-l i).toNat ≤ M :=
    ⟨s.sup (fun l => Finset.univ.sup (fun i => (-l i).toNat)), fun l hl i =>
      (Finset.le_sup (f := fun i => (-l i).toNat) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun l => Finset.univ.sup (fun i => (-l i).toNat)) hl)⟩
  have hsum : tor.τ (∑ l ∈ s, g l) * onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M)) =
      ∑ l ∈ s, C (g l) * onePlusXPow K (shiftedExponent h M l) := by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl => expansion_mul_onePlusXPow_eq_C_mul_shiftedExponent G tor h ht M l (hM l hl) _ (hg l hl).1
  have hE : Set.InjOn (shiftedExponent h M) s := by
    intro l hl l' hl' he
    funext i
    have := congrArg (fun e : Fin tor.N →₀ ℕ => e (Fin.cast h.symm i)) he
    simp only [shiftedExponent_apply, Fin.cast_cast, Fin.cast_eq_self] at this
    have h1 := hM l hl i
    have h2 := hM l' hl' i
    omega
  have hfx := hfix _ hf
  refine toFun_le_of_forall_coeff_sum_mul_le η s (shiftedExponent h M) hE g (fun l hl => (hg l hl).2) (η.nonneg _) fun m => ?_
  have e : (∑ l ∈ s, g l * coeff m (onePlusXPow K (shiftedExponent h M l))) =
      coeff m (tor.τ (∑ l ∈ s, g l) * onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M))) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [coeff_C_mul]
  rw [e, coeff_mul]
  refine sum_mem_support_and_toFun_sum_le η _ _ (η.nonneg _) fun p _ => ?_
  have h1 := hfx.1 p.1
  have h2 := hfx.2 p.1
  rw [radiusPow_one, mul_one] at h2
  have hc := mem_support_and_le_one_of_mem_bot η ((isSupportedBelowWithLeadingOne_onePlusXPow (k := k) (K := K) (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M))).2.2 p.2)
  refine ⟨η.R.mul_mem h1 hc.1, ?_⟩
  rw [η.mul _ h1 _ hc.1]
  calc _ ≤ η.v (∑ l ∈ s, g l) * 1 := mul_le_mul h2 hc.2 (η.nonneg _) (η.nonneg _)
    _ = _ := mul_one _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DeformationFixesTorusInvariantSeminorm
