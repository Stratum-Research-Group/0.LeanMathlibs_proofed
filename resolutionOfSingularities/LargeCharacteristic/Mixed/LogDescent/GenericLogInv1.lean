import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1Data
import LargeCharacteristic.Mixed.ExcellentFiniteType

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

theorem logGen_inv1_ge (hlift : LogOLiftProp.{u} gau p₀) : ∀ (B : Type u) [CommRing B], IsExcellentRing B → ∀ {ι : Type} [Fintype ι]
    (e : ι → B) (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).1 ≤
            (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1 := by
  intro B _ hB ι _ e q _ he hq hμε
  obtain ⟨g₀, A, _, _, p, a, m, F, hg₀q, hp, hpp₀, hcharA, hdomA, hexcA, hsurjA, hregR, hprime, hyq, htop,
    hinvq, hinvz⟩ := logGen_inv1_data gau hg hlift B hB e q he hq hμε
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, t, hyt, hht, hregq, hinfq⟩ := hyq
  have hyqP : (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime :=
    (hprime q le_rfl hg₀q).1
  haveI htP : (Ideal.span (Set.range t)).IsPrime := hyt ▸ hyqP
  haveI : CharP (MvPolynomial (Fin a) A) p := inferInstance
  have hexcR : IsExcellentRing (MvPolynomial (Fin a) A) :=
    excellentFiniteType_isExcellentRing hexcA
  have hq' := hinvq hyqP
  have hcongr : ∀ (I J : Ideal (MvPolynomial (Fin a) A)) [I.IsPrime] [J.IsPrime], I = J →
      Excellent.excInvAtPrime F gau I = Excellent.excInvAtPrime F gau J := by
    rintro I J _ _ rfl
    rfl
  have hne : Excellent.excInvAtPrime F gau (Ideal.span (Set.range t)) ≠ ⊤ := by
    rw [← hcongr _ _ hyt, hq']
    exact htop
  obtain ⟨α, hαy, hα⟩ := Excellent.excGeneric_exists_not_mem (p := p) (N := d + 2) hexcR
    (Ideal.span (Set.range t)) t rfl hht hregq (hinfq htP) F gau (hg p hpp₀) hne
  have hXmem : ∀ (J : Ideal (MvPolynomial (Fin a) A)) (f : MvPolynomial (Fin a) A),
      f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
        J ⊔ Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
    intro J f
    apply Ideal.mem_sup_right
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro mm hmm
    rw [MvPolynomial.mem_support_iff] at hmm
    by_contra hcon
    push Not at hcon
    have hm0 : mm = 0 := by
      ext i
      exact hcon i (Set.mem_univ i)
    subst hm0
    apply hmm
    simp [MvPolynomial.constantCoeff_eq]
  obtain ⟨b, k, hb⟩ := hsurjA (MvPolynomial.constantCoeff α)
  have hbmem : ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g₀ ∉ z →
      α ∈ Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) → b ∈ z := by
    intro z _ hqz hg₀z hαz
    apply (hprime z hqz hg₀z).2
    have h1 : MvPolynomial.C (MvPolynomial.constantCoeff α) ∈
        Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
      have := Ideal.sub_mem _ hαz (hXmem (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z) α)
      simpa using this
    rw [hb, map_mul]
    exact Ideal.mul_mem_right _ _ h1
  have hbq : b ∉ q := by
    intro hbq'
    apply hαy
    rw [← hyt]
    have h1 : MvPolynomial.C (algebraMap B A b) ∈
        Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hbq')
    rw [hb, map_mul] at h1
    have hg0 : MvPolynomial.C (algebraMap B A g₀) ∉
        Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) :=
      fun h => hg₀q ((hprime q le_rfl hg₀q).2 g₀ h)
    have h2 : MvPolynomial.C (MvPolynomial.constantCoeff α) ∈
        Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
      rw [map_pow] at h1
      rcases hyqP.mem_or_mem h1 with h | h
      · exact h
      · exact absurd (hyqP.mem_of_pow_mem _ h) hg0
    have h3 := Ideal.add_mem _ (hXmem (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) q) α) h2
    simpa using h3
  refine ⟨g₀ * b, fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hg₀q hbq, ?_⟩
  intro z _ hqz hgz hz
  have hg₀z : g₀ ∉ z := fun h => hgz (Ideal.mul_mem_right _ _ h)
  have hbz : b ∉ z := fun h => hgz (Ideal.mul_mem_left _ _ h)
  by_contra hlt
  push Not at hlt
  have hyzP := (hprime z hqz hg₀z).1
  obtain ⟨hle, hdim⟩ := hinvz z hqz hg₀z hz hyzP
  have hsub : Ideal.span (Set.range t) ≤ Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) := by
    rw [← hyt]
    exact sup_le_sup_right (Ideal.map_mono hqz) _
  have hlt' : Excellent.excInvAtPrime F gau (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) <
        Excellent.excInvAtPrime F gau (Ideal.span (Set.range t)) := by
    rw [← hcongr _ _ hyt, hq']
    exact lt_of_le_of_lt hle hlt
  exact hbz (hbmem z hqz hg₀z (hα _ hyzP hsub hdim hlt'))

end LargeCharacteristic.Mixed

end
