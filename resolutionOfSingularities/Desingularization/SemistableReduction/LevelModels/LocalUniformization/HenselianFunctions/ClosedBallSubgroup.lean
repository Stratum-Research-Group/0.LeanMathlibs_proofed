import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def closedBallSubgroup (e : ℕ) (r : ℝ≥0) : AddSubgroup (Fin e → Ω) where
  carrier := {s | ∀ i, ‖s i‖₊ ≤ r}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro s t hs ht i
    exact (IsUltrametricDist.norm_add_le_max (s i) (t i)).trans (max_le (hs i) (ht i))
  neg_mem' := by intro s hs i; simpa using hs i

def normMulLtOneSubgroup (e : ℕ) (ru : ℝ≥0) : AddSubgroup (Fin e → Ω) where
  carrier := {s | ∀ i, ‖s i‖₊ * ru < 1}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro s t hs ht i
    calc ‖(s + t) i‖₊ * ru ≤ max ‖s i‖₊ ‖t i‖₊ * ru :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max (s i) (t i)) (by positivity)
      _ < 1 := by
          rcases le_total ‖s i‖₊ ‖t i‖₊ with h | h
          · rw [max_eq_right h]; exact ht i
          · rw [max_eq_left h]; exact hs i
  neg_mem' := by intro s hs i; simpa using hs i

theorem normMulLtOneSubgroup_le_closedBallSubgroup {e : ℕ} {ρ ru : ℝ≥0} (h : 1 < ρ * ru) : normMulLtOneSubgroup (Ω := Ω) e ru ≤ closedBallSubgroup e ρ := by
  intro s hs i
  by_contra hc
  rw [not_le] at hc
  have h1 : ρ * ru ≤ ‖s i‖₊ * ru := mul_le_mul_of_nonneg_right hc.le (by positivity)
  exact absurd (hs i) (not_lt.2 (h.le.trans h1))

theorem level_succ_subset (Z : LaterGaussExtension Y) (l : ℕ) : level Z (l+1) ⊆ level Z l :=
  fun _ hP => ⟨X.lev_anti l hP.1, hP.2⟩

theorem theta_mem_level (Z : LaterGaussExtension Y) (b : Bool) (l : ℕ) (hl : l < 6) (s : Fin X.e → Ω) (hs : s ∈ closedBallSubgroup X.e X.ρ)
    (Q : ChartPoint Z) (hQ : Q ∈ level Z (l+1)) : theta Z b s Q ∈ level Z l :=
  ⟨(X.m_lev l hl Q.1 hQ.1).1 b s hs, hQ.2⟩

theorem theta_not_theta (Z : LaterGaussExtension Y) (b : Bool) (s : Fin X.e → Ω) (hs : s ∈ closedBallSubgroup X.e X.ρ) (Q : ChartPoint Z)
    (hQ : Q ∈ level Z 2) : theta Z (!b) s (theta Z b s Q) = Q :=
  Prod.ext ((X.m_inv Q.1 hQ.1 b).1 s hs) rfl

theorem areClose_symm (Z : LaterGaussExtension Y) (P P' : ChartPoint Z) (h : AreClose Z P P') : AreClose Z P' P := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2.symm⟩
  rw [X.close_def] at h1 ⊢
  obtain ⟨a1, a2, a3⟩ := h1
  refine ⟨fun f => ?_, fun i f hf => ?_, fun i f hf => (a3 i f hf).symm⟩
  · rw [norm_sub_rev]; exact a1 f
  · rw [← nnnorm_neg, neg_sub]; exact a2 i f hf

theorem areClose_theta_theta_add (Z : LaterGaussExtension Y) (s : Fin X.e → Ω) (hs : s ∈ closedBallSubgroup X.e X.ρ) (c : Fin X.e → Ω)
    (hc : c ∈ closedBallSubgroup X.e X.ρ) (Q : ChartPoint Z) (hQ : Q ∈ level Z 3) :
    AreClose Z (theta Z true c (theta Z true s Q)) (theta Z true (s + c) Q) :=
  ⟨X.close_add Q.1 hQ.1 s c hs hc, rfl⟩

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
