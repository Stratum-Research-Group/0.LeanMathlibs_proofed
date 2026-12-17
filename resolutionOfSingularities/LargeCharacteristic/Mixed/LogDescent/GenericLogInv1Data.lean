import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Excellent.Generic
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1Parts

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

theorem logGen_inv1_data (hlift : LogOLiftProp.{u} gau p₀) : ∀ (B : Type u) [CommRing B],
    IsExcellentRing B → ∀ {ι : Type} [Fintype ι] (e : ι → B) (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ (g₀ : B) (A : Type u) (_ : CommRing A) (_ : Algebra B A) (p a m : ℕ)
        (F : MonicSystem (MvPolynomial (Fin a) A) (Fin m)),
        g₀ ∉ q ∧ p.Prime ∧ p₀ ≤ p ∧ CharP A p ∧ IsDomain A ∧ IsExcellentRing A ∧
        (∀ c : A, ∃ (b : B) (k : ℕ), algebraMap B A b = c * algebraMap B A g₀ ^ k) ∧
        IsRegularRing (MvPolynomial (Fin a) A) ∧

        (∀ (z : Ideal B) [z.IsPrime], q ≤ z → g₀ ∉ z →
          (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
            Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime ∧
          ∀ b : B, MvPolynomial.C (algebraMap B A b) ∈ Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
            Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) → b ∈ z) ∧

        (∃ (h : ℕ) (t : Fin h → MvPolynomial (Fin a) A),
          Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) =
            Ideal.span (Set.range t) ∧
          (Ideal.span (Set.range t)).height = h ∧
          IsRegularRing (MvPolynomial (Fin a) A ⧸ Ideal.span (Set.range t)) ∧
          ∀ (_ : (Ideal.span (Set.range t)).IsPrime), Infinite (Ideal.span (Set.range t)).ResidueField) ∧

        (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).1 ≠ ⊤ ∧
        (∀ (_ : (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
            Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime),
          Excellent.excInvAtPrime F gau (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) =
            (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).1) ∧
        ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g₀ ∉ z →
          LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          ∀ (_ : (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime),
            Excellent.excInvAtPrime F gau (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
                Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) ≤
              (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1 ∧
            ringKrullDim (Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
                Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)))) ≤
              ((d + 2 - 1 : ℕ) : WithBot ℕ∞) := by
  intro B _ hB ι _ e q _ he hq hμε
  obtain ⟨g₀, A, _, _, p, a, m, F, hg₀q, hp, hpp₀, hcharA, hdomA, hexcA, hsurjA, hregR, hprime, hyq,
    hcones⟩ := genericLogInv1_cones gau hg hlift B hB e q he hq hμε
  haveI : IsNoetherianRing B := hB.1
  have hnoeth : ∀ (z : Ideal B) [z.IsPrime], IsNoetherianRing (Localization.AtPrime z) :=
    fun z _ => IsLocalization.isNoetherianRing z.primeCompl _ inferInstance
  have hkey : ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g₀ ∉ z →
      LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
      ∀ (hyz : (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime),
      (Excellent.excInvAtPrime F gau (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) ≤
        (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1) ∧
      (z = q → Excellent.excInvAtPrime F gau (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) =
        (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1) ∧
      ringKrullDim (Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)))) ≤
        ((d + 2 - 1 : ℕ) : WithBot ℕ∞) := by
    intro z _ hqz hg₀z hz hyz
    haveI := hnoeth z
    obtain ⟨hdim, f, x, Y, u, N, nY, nE, w, hdom, Fz, hloc, θ, hS, hFz, hpos, hwN, hw, hset, hchar,
      hθ, hFθ, hex⟩ := hcones z hqz hg₀z hz hyz
    have h1 := genericLogInv1_excInvAtPrime_eq_logSystemInv F gau _ θ hθ hex
    rw [hFθ] at h1
    have hinv1 : (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1 =
        logInv1 (genericLogInv1D B z) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
          gau := by
      unfold logOVal
      rw [dif_pos (hnoeth z)]
      rfl
    have hgp : gau.Good (ringChar (ResidueField (genericLogInv1D B z))) := by
      rw [hchar]
      exact hg p hpp₀
    refine ⟨?_, fun hzq => ?_, hdim⟩
    · rw [h1, hinv1]
      exact logCone_restrict_inv_le gau hS rfl hgp hpos hwN hw hFz
    · rw [h1, hinv1]
      exact logCone_restrict_inv gau (hset hzq) rfl hgp hpos hFz
  obtain ⟨h, t, hyt, hht, hregq, hinfq⟩ := hyq
  have hyqP := (hprime q le_rfl hg₀q).1
  refine ⟨g₀, A, inferInstance, inferInstance, p, a, m, F, hg₀q, hp, hpp₀, hcharA, hdomA, hexcA, hsurjA,
    hregR, hprime, ⟨h, t, hyt, hht, hregq, hinfq⟩, ?_, fun _ => (hkey q le_rfl hg₀q hq hyqP).2.1 rfl, ?_⟩
  · haveI := hnoeth q
    obtain ⟨-, f, x, Y, u, N, nY, nE, w, hdom, Fz, hloc, θ, hS, hFz, hpos, hwN, hw, hset, -⟩ :=
      hcones q le_rfl hg₀q hq hyqP
    have hinv1 : (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).1 =
        logInv1 (genericLogInv1D B q) (logOFamily (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
          gau := by
      unfold logOVal
      rw [dif_pos (hnoeth q)]
      rfl
    rw [hinv1, ← (hset rfl).lift.2.2.2.1]
    exact ENNReal.ofReal_ne_top
  · intro z _ hqz hg₀z hz hyz
    exact ⟨(hkey z hqz hg₀z hz hyz).1, (hkey z hqz hg₀z hz hyz).2.2⟩

end LargeCharacteristic.Mixed

end
