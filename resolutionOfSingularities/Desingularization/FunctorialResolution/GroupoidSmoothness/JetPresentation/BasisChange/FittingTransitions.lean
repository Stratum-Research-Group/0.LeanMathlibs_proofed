import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

def _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BasisChange.map {R : Type u} [CommRing R] {J : JetPresentation R} {Λ Λ' : Type u} [CommRing Λ]
    [CommRing Λ'] (f : Λ →+* Λ') (ε : J.BasisChange Λ) : J.BasisChange Λ' where
  source := f.comp ε.source
  target := f.comp ε.target
  matrix := ε.matrix.map f
  matrix_unitCoeff := ε.matrix_unitCoeff.map (RingHom.mapMatrix f)
  matrix_degree s l hsl := ε.matrix_degree s l (fun h => hsl (by simp [Matrix.map_apply, h]))
  matrix_one s := by
    simp only [Matrix.map_apply, RingHom.comp_apply, ← map_mul, ← map_sum, ε.matrix_one s]
  matrix_mul i j hij s := by
    simp only [Matrix.map_apply, RingHom.comp_apply, ← map_mul, ← map_sum, ε.matrix_mul i j hij s]
  matrix_levelMap i s := by
    simp only [Matrix.map_apply, RingHom.comp_apply, ← map_mul, ← map_sum, ε.matrix_levelMap i s]

@[simp] lemma _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BasisChange.map_σ {R : Type u} [CommRing R] {J : JetPresentation R} {Λ Λ' : Type u}
    [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (ε : J.BasisChange Λ) : (ε.map f).source = f.comp ε.source := rfl

@[simp] lemma _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BasisChange.map_σ₁ {R : Type u} [CommRing R] {J : JetPresentation R} {Λ Λ' : Type u}
    [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (ε : J.BasisChange Λ) : (ε.map f).target = f.comp ε.target := rfl

@[simp] lemma _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BasisChange.map_g {R : Type u} [CommRing R] {J : JetPresentation R} {Λ Λ' : Type u}
    [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (ε : J.BasisChange Λ) : (ε.map f).matrix = ε.matrix.map f := rfl

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem exists_transition_of_fitting (hFP : FittingValueInvariantUnderJetBasisChange.{u})
    (hchart : ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂})
    {κ : Type u} [Field κ] [Algebra k κ] (P P' : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
    (hk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (hk' : ∀ c : k, P'.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (hT : P.HasParameter t) (hT' : P'.HasParameter t) (h0 : 0 < hahnNorm t) (h1 : hahnNorm t < 1)
    (ε : S.jetData.BasisChange (HahnRing κ ⧸ Ideal.span {t ^ S.M}))
    (hσ : ∀ c, ε.source c = Ideal.Quotient.mk _ (P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c)))))
    (hσ₁ : ∀ c, ε.target c = Ideal.Quotient.mk _ (P'.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c)))))
    (hlam : ∀ l, Ideal.Quotient.mk _ (P.eval (Q.generator (S.isJetOf.1 l))) =
      ∑ s, ε.matrix s l * Ideal.Quotient.mk _ (P'.eval (Q.generator (S.isJetOf.1 s))))
    (D : ℕ) {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
    (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (hu' : IsUnit (P'.eval (Q.generator h₁' * Q.generator h₂'))) :
    max (fittingValueAtArc k P' h₁' h₂' hu' D) (hahnNorm t ^ S.M) = max (fittingValueAtArc k P h₁ h₂ hu D) (hahnNorm t ^ S.M) := by
  have hM : 2 ≤ S.M := by
    have h := S.consts
    unfold AdmissibleExponents at h
    have := S.innerBound_le
    omega
  rcases S with ⟨jetData, tjm, jetEl, isJet, pres, fg, rad, tpow, tdvd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, M, _, mEq, mLe, pf, p, pp, cp, e, qEq, ft, _, prime, sm, _, _, _, _, _, _, _, _, _, _⟩
  have hM' : 2 ≤ M := hM
  subst qEq
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      rw [pow_zero] at mLe
      omega
    · exact h
  exact @hFP k _ pf p pp cp κ _ _ A K _ _ _ _ ft Q e m tjm jetData jetEl isJet pres fg rad mLe he prime sm tpow
    hchart D P P' t hk hk' hT hT' h0 h1 (tdvd _ P t hT) (tdvd _ P' t hT') M (by omega) ε hσ hσ₁ hlam
    _ _ _ _ _ _ _ _ h₁ h₂ h₁' h₂' hu hu'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
