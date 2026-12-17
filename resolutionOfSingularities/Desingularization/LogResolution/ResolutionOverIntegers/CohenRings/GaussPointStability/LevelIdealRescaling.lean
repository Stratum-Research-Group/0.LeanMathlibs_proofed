import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LocalGluingCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LevelIdealGluing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm Set Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LevelIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {tp : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

def levelIdeal {i : ℕ} (a : IdealSheaf k (T.Kf i)) (D' N U : ℕ) : IdealSheaf k (T.Kf i) :=
  idealMul (idealPow (idealPow a D') N) (idealPow (T.X' i).F.π U)

theorem stable_rescale (h : BaseGermAxioms V tp B T) {i : ℕ} {a : IdealSheaf k (T.Kf i)} (ha : IsStableOnCube V tp B T i a) (D' N U : ℕ) :
    IsStableOnCube V tp B T i (levelIdeal a D' N U) :=
  h.stab_mul _ _ _ (h.stab_pow _ _ _ (h.stab_pow _ _ _ ha)) (h.stab_pow _ _ _ (h.stab_pi i))

theorem log_idealNorm_rescale (h : BaseGermAxioms V tp B T) {i : ℕ} {a : IdealSheaf k (T.Kf i)} (ha : IsStableOnCube V tp B T i a) (D' N U : ℕ) (w : CubeNormSphere T i) :
    Real.log (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X (levelIdeal a D' N U) w.1) =
      (N : ℝ) * D' * Real.log (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X a w.1) - U := by
  have h0 := (h.norm_pos i _ ha w).1
  unfold levelIdeal
  rw [h.norm_mul _ _ _ (h.stab_pow _ _ _ (h.stab_pow _ _ _ ha)) (h.stab_pow _ _ _ (h.stab_pi i)),
    h.norm_pow _ _ _ (h.stab_pow _ _ _ ha), h.norm_pow _ _ _ ha, h.norm_pow _ _ _ (h.stab_pi i), w.2.2,
    Real.log_mul (pow_ne_zero _ (pow_ne_zero _ h0.ne')) (pow_ne_zero _ (Real.exp_pos _).ne'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
  ring

theorem pointwiseBound_rescale_of_pointwiseBound (h : BaseGermAxioms V tp B T) {i : ℕ} (s : CubeStableModel V tp B T i) {a : IdealSheaf k (T.Kf i)} (ha : IsStableOnCube V tp B T i a)
    {D' N U : ℕ} (hD : 1 ≤ D') (hN : 1 ≤ N) (hU : 1 ≤ U) (w : CubeNormSphere T i)
    (hs : type_of% ((fun {P Q : Prop} (_ : P → Q) (x : P) => x) (h.ps_sub i s a ha w) _)) :
    type_of% ((fun {P Q : Prop} (_ : P → Q) (x : P) => x)
      (h.ps_sub i s (levelIdeal a D' N U) (stable_rescale h ha D' N U) w) _) := by
  unfold levelIdeal
  rw [h.ps_mul _ _ _ _ (h.stab_pow _ _ _ (h.stab_pow _ _ _ ha)) (h.stab_pow _ _ _ (h.stab_pi i)),
    h.ps_pow _ _ _ _ (h.stab_pow _ _ _ ha) (by omega), h.ps_pow _ _ _ _ ha (by omega),
    h.ps_pow _ _ _ _ (h.stab_pi i) (by omega)]
  exact ⟨hs, h.ps_pi i s w (h.ps_sub i s a ha w hs)⟩

theorem pointwiseGlue_of_gluingCondition (h : BaseGermAxioms V tp B T) (H : StableModelGluesAlongLevelIdeals V tp B T) : ModelsGlueAcrossLogRatio V tp B T := by
  intro i a b x y s t hxy
  obtain ⟨N, U, U', hN, hU, hU', l1, l2⟩ := exists_nat_between_mul (a.D * b.D) (Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 a.hD) (Nat.one_le_iff_ne_zero.1 b.hD))) hxy
  obtain ⟨r, hr⟩ := H i (levelIdeal a.J b.D N U') (levelIdeal b.J a.D N U) s t (stable_rescale h a.hJ _ _ _) (stable_rescale h b.hJ _ _ _)
  refine ⟨r, fun w h1 h2 h3 => ?_⟩
  have hA := (h.norm_pos i _ a.hJ w).1
  have hB := (h.norm_pos i _ b.hJ w).1
  have hda := D_pos h a
  have hdb := D_pos h b
  have la := log_idealNorm_rescale h a.hJ b.D N U' w
  have lb := log_idealNorm_rescale h b.hJ a.D N U w
  have pa := (h.norm_pos i _ (stable_rescale h a.hJ b.D N U') w).1
  have pb := (h.norm_pos i _ (stable_rescale h b.hJ a.D N U) w).1
  have eψ : (N : ℝ) * ((a.D * b.D : ℕ) : ℝ) * (logNorm a w - logNorm b w) =
      (N : ℝ) * b.D * Real.log (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X a.J w.1) - (N : ℝ) * a.D * Real.log (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X b.J w.1) := by
    simp only [logNorm]; push_cast; field_simp
  have hND : (0 : ℝ) < (N : ℝ) * ((a.D * b.D : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) < ((a.D * b.D : ℕ) : ℝ) := by push_cast; positivity
    positivity
  have small : logNorm a w - logNorm b w < x → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X (levelIdeal a.J b.D N U') w.1 ≤
      Real.exp (-1) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X (levelIdeal b.J a.D N U) w.1 := fun hl => by
    refine le_exp_neg_one_mul_of_log_le pa pb ?_
    have := mul_lt_mul_of_pos_left hl hND
    rw [la, lb]; nlinarith
  have big : y < logNorm a w - logNorm b w → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X (levelIdeal b.J a.D N U) w.1 ≤
      Real.exp (-1) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X (levelIdeal a.J b.D N U') w.1 := fun hl => by
    refine le_exp_neg_one_mul_of_log_le pb pa ?_
    have := mul_lt_mul_of_pos_left hl hND
    rw [la, lb]; nlinarith
  have psS := fun (m : CubeStableModel V tp B T i) e1 e2 =>
    And.intro (pointwiseBound_rescale_of_pointwiseBound h m a.hJ b.hD hN hU' w e1) (pointwiseBound_rescale_of_pointwiseBound h m b.hJ a.hD hN hU w e2)
  obtain ⟨c1, c2, c3⟩ := hr w
  constructor
  · intro hl
    by_cases hx : x ≤ logNorm a w - logNorm b w
    · obtain ⟨e1, e2⟩ := psS s (h1 hl).1 (h1 hl).2
      obtain ⟨e3, e4⟩ := psS t (h2 hx).1 (h2 hx).2
      exact (c3 e1 e2 e3 e4 (h3 hx hl)).1
    · obtain ⟨e1, e2⟩ := psS s (h1 hl).1 (h1 hl).2
      exact c1 (small (not_le.1 hx)) e1 e2
  · intro hx
    by_cases hl : logNorm a w - logNorm b w ≤ y
    · obtain ⟨e1, e2⟩ := psS s (h1 hl).1 (h1 hl).2
      obtain ⟨e3, e4⟩ := psS t (h2 hx).1 (h2 hx).2
      exact (c3 e1 e2 e3 e4 (h3 hx hl)).2
    · obtain ⟨e3, e4⟩ := psS t (h2 hx).1 (h2 hx).2
      exact c2 (big (not_le.1 hl)) e3 e4
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
