import LargeCharacteristic.Mixed.LogStage.Defs
import LargeCharacteristic.Mixed.LogDescent.Interface
import LargeCharacteristic.GaugeFacts

noncomputable section

universe u

open scoped Classical

namespace LargeCharacteristic.Mixed

def logStageInvariantOf {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p) :
    LogStageInvariant.{u} p₀ d where
  mu := @fun O _ _ _ _ e => logOMu O e
  val := @fun O _ _ _ _ e => logOVal gau O e
  ideal := @fun O _ _ _ _ e r => logOIdeal gau O e r
  centre := @fun O _ _ _ _ e => logOCentre gau O e
  weights := @fun O _ _ _ _ e => logOWeights gau O e
  den := logODen.{u} gau p₀ d
  den_pos := fun v => by
    unfold logODen
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exact one_pos
  bound := logOBound.{u} gau p₀ d
  weights_nonneg_le := by
    intro O _ _ ι _ e hO j
    refine ⟨logO_weights_nonneg gau hg O e hO j, ?_⟩
    have h := logOBound_exists gau hg (logOVal gau O e)
    show logOWeights gau O e j ≤ (logOBound gau p₀ d (logOVal gau O e) : ℚ)
    unfold logOBound
    rw [dif_pos h]
    exact Nat.find_spec h O e hO rfl j
  one_le_mu := logO_one_le_mu gau hg
  reg := logO_reg gau hg
  supp := logO_supp gau hg
  map_ringEquiv := logO_map_ringEquiv gau hg
  reindex := logO_reindex gau hg
  unit_mul := logO_unit_mul gau hg
  ineq := logO_ineq gau hg
  delta := logO_delta gau hg
  lift := logO_lift gau hg
  den_spec := by
    intro O _ _ ι _ e hO hmu hw
    have h := logODen_exists gau hg (logOVal gau O e)
    show (∀ j, ∃ z : ℤ, ((logODen gau p₀ d (logOVal gau O e) : ℕ) : ℚ) * logOWeights gau O e j = z) ∧ _
    unfold logODen
    rw [dif_pos h]
    exact (Nat.find_spec h).2 O e hO hmu hw rfl
  vertex := logO_vertex gau hg
  sep := by
    intro O _ _ ι _ e hO P _ hP
    obtain ⟨h1, h2, h3, h4⟩ := logO_sep gau hg O e hO P hP
    refine ⟨h1, h2, h3, ?_⟩
    intro hmu hw
    first
    | exact h4
    | exact h4 hmu hw
  gen := logO_gen gau hg
  acc := logO_acc gau hg

theorem exists_logStageInvariant' (d : ℕ) : ∃ p₀ : ℕ, Nonempty (LogStageInvariant.{u} p₀ d) := by
  obtain ⟨gau, p₀, hg⟩ := Gauge.exists_good (d + 2)
  exact ⟨p₀, ⟨logStageInvariantOf gau hg⟩⟩

end LargeCharacteristic.Mixed

end
