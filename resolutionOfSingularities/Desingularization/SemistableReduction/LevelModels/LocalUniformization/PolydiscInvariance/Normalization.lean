import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsUnitIn
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isIntegral_of_le {A A' : Subalgebra vk.integer K} (h : A ≤ A') {x : K} (hx : IsIntegral A x) :
    IsIntegral A' x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem isIntegral_of_mem_normalization {A : Subalgebra vk.integer K} {x : K} (hx : x ∈ GlobalPrincipalization.normalization A) :
    IsIntegral A x := by
  have hle : GlobalPrincipalization.normalization A ≤ (integralClosure A K).restrictScalars vk.integer := by
    refine Algebra.adjoin_le ?_
    intro y hy
    exact hy
  exact hle hx

theorem mem_normalization_of_isIntegral {A : Subalgebra vk.integer K} {x : K} (hx : IsIntegral A x) : x ∈ GlobalPrincipalization.normalization A :=
  Algebra.subset_adjoin hx

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := fun a ha =>
  mem_normalization_of_isIntegral (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem normalization_mono {A A' : Subalgebra vk.integer K} (h : A ≤ A') : GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization A' :=
  Algebra.adjoin_le fun _ hx => mem_normalization_of_isIntegral (isIntegral_of_le h hx)

theorem normalization_le_of_isNormal {A N : Subalgebra vk.integer K} (h : A ≤ N) (hN : IsNormal N) : GlobalPrincipalization.normalization A ≤ N :=
  Algebra.adjoin_le fun x hx => hN x (isIntegral_of_le h hx)

theorem isIntegral_mul_of_mul_coeff_mem {B B' : Subalgebra vk.integer K} {x H : K} (p : Polynomial B) (hm : p.Monic)
    (hp : Polynomial.aeval x p = 0) (hH : H ∈ B') (hc : ∀ i, H * ((p.coeff i : B) : K) ∈ B') :
    IsIntegral B' (H * x) := by
  set q : K[X] := p.map (algebraMap B K) with hq
  have hqm : q.Monic := hm.map _
  have hdeg : q.natDegree = p.natDegree := hm.natDegree_map _
  have hqx : q.eval x = 0 := by
    rw [hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hp
  set Q : K[X] := q.scaleRoots H with hQ
  have hQm : Q.Monic := (Polynomial.monic_scaleRoots_iff H).2 hqm
  have hQe : Q.eval (H * x) = 0 := by
    have h2 := Polynomial.scaleRoots_eval₂_mul (p := q) (RingHom.id K) x H
    simp only [Polynomial.eval₂_id, RingHom.id_apply] at h2
    rw [hQ, h2, hqx, mul_zero]
  have hlift : Q ∈ Polynomial.lifts (algebraMap B' K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hmem : Q.coeff n ∈ B' := by
      rw [hQ, Polynomial.coeff_scaleRoots, hq, Polynomial.coeff_map]
      rcases lt_trichotomy n q.natDegree with hn | hn | hn
      · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
        rw [he, pow_succ', ← mul_assoc, mul_comm _ H]
        exact B'.mul_mem (hc n) (B'.pow_mem hH e)
      · subst hn
        have h1 : p.coeff q.natDegree = 1 := by
          rw [hdeg]
          exact hm.coeff_natDegree
        rw [h1, ← hq, Nat.sub_self]
        simp
      · have h0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0]
        simp
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hQm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq'map]
  exact hQe

theorem exists_common_mul_mem {P : K → Prop} (hPm : ∀ a b, P a → P b → P (a * b)) {B' : Subalgebra vk.integer K}
    (hPB : ∀ a, P a → a ∈ B') (c : ℕ → K) (hc : ∀ i, ∃ H, P H ∧ H * c i ∈ B') (d : ℕ) :
    ∃ H, P H ∧ ∀ i ≤ d, H * c i ∈ B' := by
  induction d with
  | zero =>
    obtain ⟨H, hP, hH⟩ := hc 0
    exact ⟨H, hP, fun i hi => by rw [Nat.le_zero.1 hi]; exact hH⟩
  | succ d ih =>
    obtain ⟨H, hP, hH⟩ := ih
    obtain ⟨H', hP', hH'⟩ := hc (d + 1)
    refine ⟨H * H', hPm _ _ hP hP', fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (d + 1) with h | h
    · rw [mul_comm H H', mul_assoc]
      exact B'.mul_mem (hPB _ hP') (hH i (by omega))
    · rw [show i = d + 1 by omega, mul_assoc]
      exact B'.mul_mem (hPB _ hP) hH'

theorem exists_isIntegral_mul_of_forall_exists_mul_mem {P : K → Prop} (hP1 : P 1) (hPm : ∀ a b, P a → P b → P (a * b))
    {B B' : Subalgebra vk.integer K} (hPB : ∀ a, P a → a ∈ B') (hden : ∀ c ∈ B, ∃ H, P H ∧ H * c ∈ B')
    {x : K} (hx : IsIntegral B x) : ∃ H, P H ∧ IsIntegral B' (H * x) := by
  obtain ⟨p, hm, hp⟩ := hx
  obtain ⟨H, hP, hH⟩ := exists_common_mul_mem hPm hPB (fun i => ((p.coeff i : B) : K))
    (fun i => hden _ (p.coeff i).2) p.natDegree
  refine ⟨H, hP, isIntegral_mul_of_mul_coeff_mem p hm hp (hPB _ hP) (fun i => ?_)⟩
  rcases Nat.lt_or_ge p.natDegree i with h | h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp
  · exact hH i h

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
