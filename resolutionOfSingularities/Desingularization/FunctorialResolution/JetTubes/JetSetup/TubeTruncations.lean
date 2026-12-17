import Desingularization.FunctorialResolution.JetTubes.JetSetup.TruncatedPointsOfTransitions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointsOfCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}

lemma tube_map_surjective_mod_pow (TA : S.TubeChart i j h₁ h₂) (n : ℕ) (b : Q.Chart h₁ h₂) :
    ∃ a : S.TubeRing i j, b - TA.embeddingData.restriction a ∈ Ideal.span {TA.fiberData.parameter ^ n} := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨a₁, ha₁⟩ := TA.embeddingData.surjective_mod_parameter c
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ha₁
    refine ⟨a + TA.embeddingData.parameter ^ n * a₁, Ideal.mem_span_singleton'.mpr ⟨d, ?_⟩⟩
    have hr : TA.embeddingData.restriction (a + TA.embeddingData.parameter ^ n * a₁) =
        TA.embeddingData.restriction a + TA.fiberData.parameter ^ n * TA.embeddingData.restriction a₁ := by
      rw [map_add, map_mul, map_pow, TA.embeddingData.restriction_parameter]
    rw [hr]
    linear_combination hc + TA.fiberData.parameter ^ n * hd

def tubeTruncation (TA : S.TubeChart i j h₁ h₂) (n : ℕ) : S.TubeRing i j →+* Q.Chart h₁ h₂ ⧸ Ideal.span {TA.fiberData.parameter ^ n} :=
  (Ideal.Quotient.mk _).comp TA.embeddingData.restriction.toRingHom

lemma tubeTruncation_surjective (TA : S.TubeChart i j h₁ h₂) (n : ℕ) : Function.Surjective (S.tubeTruncation TA n) := by
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, ha⟩ := S.tube_map_surjective_mod_pow TA n b
  refine ⟨a, ?_⟩
  show Ideal.Quotient.mk _ (TA.embeddingData.restriction a) = Ideal.Quotient.mk _ b
  exact (Ideal.Quotient.eq.mpr (by simpa using ha)).symm

private lemma generator_congr_of_eq {ν ν' : ℕ × ℕ} {x : K} (e : ν = ν') (h : x ∈ Q.piece ν)
    (h' : x ∈ Q.piece ν') : Q.generator h = Q.generator h' := by
  subst e; rfl

theorem tube_point_in_fiber_of_nilpotent (TA : S.TubeChart i j h₁ h₂) {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (ρ : S.TubeRing i j →+* Λ) (hI : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound, ρ x = 0) (hT : ρ TA.embeddingData.parameter ^ S.innerBound = 0) :
    S.InFormalFiber (fun l => ρ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))))
      (ρ.comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)) (ρ TA.embeddingData.parameter) := by
  have hker : RingHom.ker (S.tubeTruncation TA S.innerBound) ≤ RingHom.ker ρ := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    apply hI
    change TA.embeddingData.restriction x ∈ Ideal.span {TA.fiberData.parameter ^ S.innerBound}
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  let G0 : (Q.Chart h₁ h₂ ⧸ Ideal.span {TA.fiberData.parameter ^ S.innerBound}) →+* Λ :=
    RingHom.liftOfSurjective (S.tubeTruncation TA S.innerBound) (S.tubeTruncation_surjective TA S.innerBound) ⟨ρ, hker⟩
  have hG0 : ∀ x, G0 (S.tubeTruncation TA S.innerBound x) = ρ x := fun x =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ x
  let G : Q.Chart h₁ h₂ →+* Λ := G0.comp (Ideal.Quotient.mk _)
  have hGr : ∀ x, G (TA.embeddingData.restriction x) = ρ x := fun x => hG0 x
  have ht' : G (Q.chartParameter h₁ h₂) = ρ TA.embeddingData.parameter := by
    rw [← TA.fiberData_parameter, ← TA.embeddingData.restriction_parameter, hGr]
  let P := pointOfChart h₁ h₂ G
  have hP : P.HasParameter (ρ TA.embeddingData.parameter) := pointOfChart_isParameter h₁ h₂ G _ ht'
  have htm : ρ TA.embeddingData.parameter ^ m = 0 := by
    have hle : S.innerBound ≤ m := by
      have := S.innerBound_le
      have := S.m_eq
      omega
    exact pow_eq_zero_of_le hle hT
  have hlev : ∀ a ∈ Q.baseIdeal ^ m, P.eval (algebraMap A Q.bigradedAlgebra a) = 0 := by
    have hle : Q.baseIdeal ≤
        Ideal.comap (P.eval.comp (algebraMap A Q.bigradedAlgebra)) (Ideal.span {ρ TA.embeddingData.parameter}) := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      exact S.t_dvd_of_mem_ideal Λ P _ hP a ha
    intro a ha
    have h1 := Ideal.le_comap_pow (P.eval.comp (algebraMap A Q.bigradedAlgebra)) m (Ideal.pow_right_mono hle m ha)
    rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton, htm, zero_dvd_iff] at h1
    exact h1
  have hx : ∀ l, ρ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
      P.eval (Q.generator (S.isJetOf.1 l)) := by
    intro l
    rw [← hGr, TA.embeddingData_map]
    simp [chartPolynomialEval, P, pointOfChart_eval]
  have hσ : ∀ c, P.eval (algebraMap A Q.bigradedAlgebra (quotientLift (Q.baseIdeal ^ m) (S.truncatedJetMap c))) =
      (ρ.comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)) c := by
    intro c
    have hdiff : quotientLift (Q.baseIdeal ^ m) (S.truncatedJetMap c) - S.jetLift c ∈ Q.baseIdeal ^ m := by
      rw [← Ideal.Quotient.eq, S.jetLift_spec]
      exact Function.surjInv_eq _ _
    have h0 := hlev _ hdiff
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, RingHom.comp_apply, RingHom.comp_apply, ← hGr, TA.embeddingData_map]
    simp [chartPolynomialEval, P, pointOfChart_eval, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂)]
  refine ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.levelPointToJetHom S.isJetOf S.presented _ ⟨P, hlev, hσ⟩, ?_, ?_⟩
  · funext l
    exact (hx l).symm
  · intro i' n n' hi
    have h1 := S.eval_generator_shift _ P.eval hlev hσ i' n n' hi
    have h2 := hP n n' (S.jetElements i') (show S.jetElements i' ∈ Q.piece (n, n' + 1) from hi ▸ S.isJetOf.1 i')
    simp only [hx]
    rw [← h1, h2, generator_congr_of_eq hi.symm]

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
