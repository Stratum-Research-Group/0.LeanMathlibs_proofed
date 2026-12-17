import Desingularization.SemistableReduction.PolydiscInvariance.DeformationSubstitution
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι : Type} [DecidableEq ι]

theorem exists_isDeformation_multiplying_list_by_one_add (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (a : SeriesAlgHom k L Unit) (ha : IsDeformation a) (θ : ι → SeriesAlgHom k L Unit)
    (hθ : ∀ b, IsDeformation (θ b)) (c : ι → MvPowerSeries Unit L) (hc : ∀ b, constantCoeff (c b) = 0)
    (y : ι → L) (hy : ∀ b b', θ b (y b') = if b' = b then C (y b') * (1 + X ()) else C (y b'))
    (l : List ι) (hl : l.Nodup) :
    ∃ Φ : SeriesAlgHom k L Unit, IsDeformation Φ ∧ (∀ x, (∀ b, θ b x = C x) → Φ x = a x) ∧
      (∀ b, Φ (y b) = if b ∈ l then a (y b) * (1 + c b) else a (y b)) ∧
      ∀ z : Subalgebra k L, PreservesCoeffs a z → (∀ b, HasCoeffsIn (z : Set L) (c b)) → (∀ b, PreservesCoeffs (θ b) z) →
        PreservesCoeffs Φ z ∧
        (∀ m, (∀ b, MapsToUnitMultiple z (θ b) m) → ∃ N, HasCoeffsIn (z : Set L) N ∧ constantCoeff N = 0 ∧
          Φ m = a m * (1 + N) ∧ (IsLocalSubalgebra z → (∀ b, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (c b)) → HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) N)) ∧
        (IsLocalSubalgebra z → (∀ b, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (c b)) → ∀ f ∈ z, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (Φ f - a f)) := by
  induction l with
  | nil =>
    refine ⟨a, ha, fun x _ => rfl, fun b => by simp, fun z hz _ _ => ⟨hz, fun m _ => ⟨0, fun d => by
      simp [zero_mem], by simp, by simp, fun _ _ d => ⟨by simp [zero_mem], fun h => h.2.1 (by simp)⟩⟩,
      fun _ _ f _ d => ⟨by simp [zero_mem], fun h => h.2.1 (by simp)⟩⟩⟩
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨Φ, hΦ, hΦx, hΦy, hΦz⟩ := ih hl'
    obtain ⟨ψ, hψ, hψx, hψy, hψz⟩ := exists_isDeformation_multiplying_by_one_add hA hB Φ (θ b) hΦ (hθ b) (c b) (hc b)
    refine ⟨ψ, hψ, fun x hx => by rw [hψx x (hx b), hΦx x hx], fun b' => ?_, fun z hz hcz hθz => ?_⟩
    · by_cases e : b' = b
      · subst e
        rw [hψy _ (by rw [hy, if_pos rfl]), hΦy, if_neg hb, if_pos List.mem_cons_self]
      · rw [hψx _ (by rw [hy, if_neg e]), hΦy]
        simp only [List.mem_cons, e, false_or]
    · obtain ⟨hk, hm, hn⟩ := hΦz z hz hcz hθz
      obtain ⟨hk', hf', hm'⟩ := hψz z hk (hcz b) (hθz b)
      refine ⟨hk', fun m hmθ => ?_, fun hloc hcn f hf => ?_⟩
      · obtain ⟨N, hN, hN0, hNe, hNn⟩ := hm m hmθ
        obtain ⟨W, hW, hWe⟩ := hm' m (hmθ b)
        refine ⟨N + c b * W + N * (c b * W), ?_, ?_, ?_, fun hloc hcn => ?_⟩
        · exact fun d => by
            rw [map_add, map_add]
            exact add_mem (add_mem (hN d) (hasCoeffsIn_mul hA z (hcz b) hW d))
              (hasCoeffsIn_mul hA z hN (hasCoeffsIn_mul hA z (hcz b) hW) d)
        · simp [hN0, hc b]
        · rw [hWe, hNe]; ring
        · have h1 : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (c b * W) := by
            rw [mul_comm]; exact hasCoeffsIn_nonUnits_mul hA z hloc hW (hcn b)
          intro d
          rw [map_add, map_add]
          refine add_mem_nonUnits hloc (add_mem_nonUnits hloc (hNn hloc hcn d) (h1 d)) ?_
          rw [mul_comm]
          exact hasCoeffsIn_nonUnits_mul hA z hloc (hasCoeffsIn_mul hA z (hcz b) hW) (hNn hloc hcn) d
      · obtain ⟨W, hW, hWe⟩ := hf' f hf
        have h1 : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits z) (c b * W) := by
          rw [mul_comm]; exact hasCoeffsIn_nonUnits_mul hA z hloc hW (hcn b)
        intro d
        rw [hWe, show Φ f + c b * W - a f = (Φ f - a f) + c b * W by ring, map_add]
        exact add_mem_nonUnits hloc (hn hloc hcn f hf d) (h1 d)

end Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
