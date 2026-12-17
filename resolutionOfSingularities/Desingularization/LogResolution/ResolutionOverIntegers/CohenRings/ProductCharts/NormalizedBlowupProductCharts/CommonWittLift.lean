import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem untiltFieldNorm_one {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) : untiltFieldNorm Vp ξ 1 = 1 := by
  have e : (1 : UntiltField Vp ξ) = wittImage Vp ξ 1 := by unfold wittImage; rw [map_one, map_one]
  rw [e, untiltFieldNorm_wittImage hξ]; exact (ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.2.2.2.1 _ isUnit_one

theorem untiltFieldNorm_wittImage_teichmuller {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (c : O) :
    untiltFieldNorm Vp ξ (wittImage Vp ξ (WittVector.teichmuller p c)) = Vp.v c := by
  rw [untiltFieldNorm_wittImage hξ]; exact (ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).1 c

theorem untiltFieldNorm_le_max_sub {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x y : UntiltField Vp ξ) :
    untiltFieldNorm Vp ξ x ≤ max (untiltFieldNorm Vp ξ (x - y)) (untiltFieldNorm Vp ξ y) := by
  have := untiltFieldNorm_add_le_max hξ (x - y) y
  rwa [sub_add_cancel] at this

theorem untiltFieldNorm_mul_sub_wittImage_teichmuller_lt {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {y X : UntiltField Vp ξ} {b u₀ : O} (hb : b ≠ 0)
    (hX : untiltFieldNorm Vp ξ (X - wittImage Vp ξ (WittVector.teichmuller p b)) < Vp.v b) (hy : untiltFieldNorm Vp ξ y ≤ 1)
    (hyu : untiltFieldNorm Vp ξ (y - wittImage Vp ξ (WittVector.teichmuller p u₀)) < 1) :
    untiltFieldNorm Vp ξ (y * X - wittImage Vp ξ (WittVector.teichmuller p (u₀ * b))) < Vp.v b := by
  have hb0 : 0 < Vp.v b := pos_iff_ne_zero.mpr (fun h => hb (Vp.eq_zero b h))
  have e : y * X - wittImage Vp ξ (WittVector.teichmuller p (u₀ * b)) =
      y * (X - wittImage Vp ξ (WittVector.teichmuller p b)) +
        wittImage Vp ξ (WittVector.teichmuller p b) * (y - wittImage Vp ξ (WittVector.teichmuller p u₀)) := by
    rw [map_mul, ← wittImage_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (untiltFieldNorm_add_le_max hξ _ _) (max_lt ?_ ?_)
  · rw [untiltFieldNorm_mul hξ]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hy) hX
  · rw [untiltFieldNorm_mul hξ, untiltFieldNorm_wittImage_teichmuller hξ]; exact mul_lt_of_lt_one_right hb0 hyu

variable {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] {m : ℕ} {t : Fin m → Λ}

def HasCommonWittLift (P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t) (f : K') : Prop :=
  ∃ (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R) (a : WittVector p O), wittImage Vp P'.ξ a = P'.η ⟨f, h1⟩ ∧
    untiltFieldNorm Vp Q'.ξ (Q'.η ⟨f, h2⟩ - wittImage Vp Q'.ξ a) < 1

variable {P' Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K' t}

theorem untiltFieldNorm_eval_le_one_of_hasCommonWittLift {f : K'} (hf : HasCommonWittLift P' Q' f) (h2 : f ∈ Q'.R) : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨f, h2⟩) ≤ 1 := by
  obtain ⟨_, _, a, _, hlt⟩ := hf
  exact (untiltFieldNorm_le_max_sub Q'.dist _ (wittImage Vp Q'.ξ a)).trans (max_le hlt.le (untiltFieldNorm_wittImage_le_one Q'.dist a))

theorem hasCommonWittLift_add {f g : K'} (hf : HasCommonWittLift P' Q' f) (hg : HasCommonWittLift P' Q' g) : HasCommonWittLift P' Q' (f + g) := by
  obtain ⟨h1, h2, a, ha, hlt⟩ := hf
  obtain ⟨g1, g2, b, hb, hlt'⟩ := hg
  refine ⟨P'.R.add_mem h1 g1, Q'.R.add_mem h2 g2, a + b, ?_, ?_⟩
  · rw [← wittImage_add, ha, hb]; exact (map_add P'.η ⟨f, h1⟩ ⟨g, g1⟩).symm
  · have e : Q'.η ⟨f + g, Q'.R.add_mem h2 g2⟩ - wittImage Vp Q'.ξ (a + b) =
        (Q'.η ⟨f, h2⟩ - wittImage Vp Q'.ξ a) + (Q'.η ⟨g, g2⟩ - wittImage Vp Q'.ξ b) := by
      rw [← wittImage_add, show Q'.η ⟨f + g, Q'.R.add_mem h2 g2⟩ = Q'.η ⟨f, h2⟩ + Q'.η ⟨g, g2⟩ from
        map_add Q'.η ⟨f, h2⟩ ⟨g, g2⟩]; ring
    rw [e]; exact lt_of_le_of_lt (untiltFieldNorm_add_le_max Q'.dist _ _) (max_lt hlt hlt')

theorem hasCommonWittLift_mul {f g : K'} (hf : HasCommonWittLift P' Q' f) (hg : HasCommonWittLift P' Q' g) : HasCommonWittLift P' Q' (f * g) := by
  have hle := untiltFieldNorm_eval_le_one_of_hasCommonWittLift hf
  obtain ⟨h1, h2, a, ha, hlt⟩ := hf
  obtain ⟨g1, g2, b, hb, hlt'⟩ := hg
  refine ⟨P'.R.mul_mem h1 g1, Q'.R.mul_mem h2 g2, a * b, ?_, ?_⟩
  · rw [← wittImage_mul, ha, hb]; exact (map_mul P'.η ⟨f, h1⟩ ⟨g, g1⟩).symm
  · have e : Q'.η ⟨f * g, Q'.R.mul_mem h2 g2⟩ - wittImage Vp Q'.ξ (a * b) =
        Q'.η ⟨f, h2⟩ * (Q'.η ⟨g, g2⟩ - wittImage Vp Q'.ξ b) + wittImage Vp Q'.ξ b * (Q'.η ⟨f, h2⟩ - wittImage Vp Q'.ξ a) := by
      rw [← wittImage_mul, show Q'.η ⟨f * g, Q'.R.mul_mem h2 g2⟩ = Q'.η ⟨f, h2⟩ * Q'.η ⟨g, g2⟩ from
        map_mul Q'.η ⟨f, h2⟩ ⟨g, g2⟩]; ring
    rw [e]
    refine lt_of_le_of_lt (untiltFieldNorm_add_le_max Q'.dist _ _) (max_lt ?_ ?_)
    · rw [untiltFieldNorm_mul Q'.dist]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle h2)) hlt'
    · rw [untiltFieldNorm_mul Q'.dist]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (untiltFieldNorm_wittImage_le_one Q'.dist b)) hlt

theorem norm_eval_sub_wittImage_lt_one_of_hasCommonWittLift {f : K'} (hf : HasCommonWittLift P' Q' f) (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R) (a' : WittVector p O)
    (ha' : wittImage Vp P'.ξ a' = P'.η ⟨f, h1⟩) : untiltFieldNorm Vp Q'.ξ (Q'.η ⟨f, h2⟩ - wittImage Vp Q'.ξ a') < 1 := by
  obtain ⟨_, _, a, ha, hlt⟩ := hf
  refine lt_of_le_of_lt (untiltFieldNorm_sub_le_max Q'.dist _ (wittImage Vp Q'.ξ a) _) (max_lt hlt ?_)
  rw [wittImage_sub, untiltFieldNorm_wittImage Q'.dist]
  exact untiltNorm_sub_lt_one_of_wittImage_eq P'.dist Q'.dist (ha.trans ha'.symm)

theorem eval_norm_lt_one_iff_of_hasCommonWittLift {f : K'} (hf : HasCommonWittLift P' Q' f) (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R) :
    untiltFieldNorm Vp Q'.ξ (Q'.η ⟨f, h2⟩) < 1 ↔ untiltFieldNorm Vp P'.ξ (P'.η ⟨f, h1⟩) < 1 := by
  obtain ⟨_, _, a, ha, hlt⟩ := hf
  rw [← ha, untiltFieldNorm_wittImage P'.dist, untiltNorm_lt_one_iff_untiltNorm_lt_one P'.dist Q'.dist]
  constructor
  · intro h
    by_contra hc
    have h1' : untiltNorm Vp Q'.ξ a = 1 := le_antisymm (untiltNorm_le_one Q'.dist a) (not_lt.mp hc)
    rw [← untiltFieldNorm_wittImage Q'.dist] at h1'
    have := untiltFieldNorm_eq_of_sub_lt Q'.dist (hlt.trans_eq h1'.symm)
    rw [this, h1'] at h
    exact lt_irrefl _ h
  · intro h
    rw [← untiltFieldNorm_wittImage Q'.dist] at h
    exact lt_of_le_of_lt (untiltFieldNorm_le_max_sub Q'.dist _ _) (max_lt hlt h)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift
