import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def normBall (e : ℕ) (r : ℝ≥0) : AddSubgroup (Fin e → Ω) where
  carrier := {s | ∀ i, ‖s i‖₊ ≤ r}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro s t hs ht i
    exact (IsUltrametricDist.norm_add_le_max (s i) (t i)).trans (max_le (hs i) (ht i))
  neg_mem' := by intro s hs i; simpa using hs i

def tinyBall (e : ℕ) (ru : ℝ≥0) : AddSubgroup (Fin e → Ω) where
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

theorem tinyBall_le_normBall {e : ℕ} {ρ ru : ℝ≥0} (h : 1 < ρ * ru) : tinyBall (Ω := Ω) e ru ≤ normBall e ρ := by
  intro s hs i
  by_contra hc
  rw [not_le] at hc
  have h1 : ρ * ru ≤ ‖s i‖₊ * ru := mul_le_mul_of_nonneg_right hc.le (by positivity)
  exact absurd (hs i) (not_lt.2 (h.le.trans h1))

theorem levelSet_succ_subset (Z : LaterGaussExtension Y) (l : ℕ) : levelSet Z (l+1) ⊆ levelSet Z l :=
  fun _ hP => ⟨X.lev_anti l hP.1, hP.2⟩

theorem actParameter_mem_levelSet (Z : LaterGaussExtension Y) (b : Bool) (l : ℕ) (hl : l < 6) (s : Fin X.e → Ω) (hs : s ∈ normBall X.e X.ρ)
    (Q : Point Z) (hQ : Q ∈ levelSet Z (l+1)) : actParameter Z b s Q ∈ levelSet Z l :=
  ⟨(X.m_lev l hl Q.1 hQ.1).1 b s hs, hQ.2⟩

theorem actParameter_not_actParameter (Z : LaterGaussExtension Y) (b : Bool) (s : Fin X.e → Ω) (hs : s ∈ normBall X.e X.ρ) (Q : Point Z)
    (hQ : Q ∈ levelSet Z 2) : actParameter Z (!b) s (actParameter Z b s Q) = Q :=
  Prod.ext ((X.m_inv Q.1 hQ.1 b).1 s hs) rfl

theorem close_symm (Z : LaterGaussExtension Y) (P P' : Point Z) (h : Close Z P P') : Close Z P' P := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2.symm⟩
  rw [X.close_def] at h1 ⊢
  obtain ⟨a1, a2, a3⟩ := h1
  refine ⟨fun f => ?_, fun i f hf => ?_, fun i f hf => (a3 i f hf).symm⟩
  · rw [norm_sub_rev]; exact a1 f
  · rw [← nnnorm_neg, neg_sub]; exact a2 i f hf

theorem close_actParameter_add (Z : LaterGaussExtension Y) (s : Fin X.e → Ω) (hs : s ∈ normBall X.e X.ρ) (c : Fin X.e → Ω)
    (hc : c ∈ normBall X.e X.ρ) (Q : Point Z) (hQ : Q ∈ levelSet Z 3) :
    Close Z (actParameter Z true c (actParameter Z true s Q)) (actParameter Z true (s + c) Q) :=
  ⟨X.close_add Q.1 hQ.1 s c hs hc, rfl⟩

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
