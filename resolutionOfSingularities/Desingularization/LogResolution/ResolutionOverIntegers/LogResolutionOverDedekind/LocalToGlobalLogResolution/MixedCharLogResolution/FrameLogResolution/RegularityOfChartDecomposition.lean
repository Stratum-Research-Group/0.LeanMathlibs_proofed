import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularParameterSystems
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularParameterSystemExtension

namespace RegularParameterSystemExtension

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem quotientStalkImage_prod_pow {R₁ : Subalgebra k K} (I : Ideal R₁) (Q : Ideal (R₁ ⧸ I)) [Q.IsPrime] {r : ℕ}
    (x : Fin r → R₁) (γ : Fin r → ℕ) : quotientStalkImage I Q (∏ l, x l ^ γ l) = ∏ l, quotientStalkImage I Q (x l) ^ γ l := by
  simp only [quotientStalkImage, map_prod, map_pow]

theorem quotientStalkImage_mul {R₁ : Subalgebra k K} (I : Ideal R₁) (Q : Ideal (R₁ ⧸ I)) [Q.IsPrime] (a b : R₁) :
    quotientStalkImage I Q (a * b) = quotientStalkImage I Q a * quotientStalkImage I Q b := by
  simp only [quotientStalkImage, map_mul]

theorem blowupStalkImage_prod_pow {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (P : Ideal R') [P.IsPrime] {r : ℕ}
    (x : Fin r → R₁) (γ : Fin r → ℕ) : blowupStalkImage h P (∏ l, x l ^ γ l) = ∏ l, blowupStalkImage h P (x l) ^ γ l := by
  simp only [blowupStalkImage, map_prod, map_pow]

theorem blowupStalkImage_mul {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (P : Ideal R') [P.IsPrime] (a b : R₁) :
    blowupStalkImage h P (a * b) = blowupStalkImage h P a * blowupStalkImage h P b := by
  simp only [blowupStalkImage, map_mul]

theorem isRegularLocalRing_and_cons_of_quotient_ringEquiv (hRQ : RegularOfRegularQuotient.{u}) {A B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B]
    [hB : IsRegularLocalRing B] (uA : A) (hum : uA ∈ IsLocalRing.maximalIdeal A) (hnz : uA ∈ nonZeroDivisors A)
    (φ : (A ⧸ Ideal.span {uA}) ≃+* B) :
    IsRegularLocalRing A ∧ ∀ (n : ℕ) (t : Fin n → B), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B n t →
      ∀ T : Fin n → A, (fun i => Ideal.Quotient.mk (Ideal.span {uA}) (T i)) = (fun i => φ.symm (t i)) →
        Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (n + 1) (Fin.cons uA T) := by
  haveI hq : IsRegularLocalRing (A ⧸ Ideal.span {uA}) := IsRegularLocalRing.of_ringEquiv φ.symm
  obtain ⟨h1, h2⟩ := @hRQ A _ _ _ uA hum hnz hq
  refine ⟨h1, fun n t ht T hT => h2 n T ?_⟩
  rw [hT]
  exact isRegularParameterSystem_map_ringEquiv φ.symm ht

theorem exists_isRegularParameterSystem_append_of_ringEquiv {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (uA : A)
    (φ : (A ⧸ Ideal.span {uA}) ≃+* B) {a : ℕ} (p : Fin a → A) (q : Fin a → B)
    (hpq : ∀ i, φ (Ideal.Quotient.mk _ (p i)) = q i)
    (hA2 : ∀ (n : ℕ) (t : Fin n → B), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B n t →
      ∀ T : Fin n → A, (fun i => Ideal.Quotient.mk (Ideal.span {uA}) (T i)) = (fun i => φ.symm (t i)) →
        Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (n + 1) (Fin.cons uA T))
    (hq : ∃ (n : ℕ) (t : Fin n → B), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B (a + n) (Fin.append q t)) :
    ∃ (n : ℕ) (t : Fin n → A),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (a + 1 + n) (Fin.append (Fin.append p (fun _ : Fin 1 => uA)) t) := by
  obtain ⟨n, t, ht⟩ := hq
  obtain ⟨lift, hlift⟩ : ∃ lift : (A ⧸ Ideal.span {uA}) → A, ∀ z, Ideal.Quotient.mk _ (lift z) = z :=
    ⟨Function.surjInv Ideal.Quotient.mk_surjective, Function.surjInv_eq _⟩
  refine ⟨n, fun j => lift (φ.symm (t j)), isRegularParameterSystem_append_of_cons _ _ _ (hA2 _ _ ht _ ?_)⟩
  funext i
  induction i using Fin.addCases with
  | left j => rw [Fin.append_left, Fin.append_left, ← hpq j, RingEquiv.symm_apply_apply]
  | right j => rw [Fin.append_right, Fin.append_right, hlift]

theorem span_eq_monomial_of_monomialFormsLift (hM : MonomialFormsLift.{u}) {A : Type u} [CommRing A] [IsLocalRing A] (uA gA πA : A) {r m : ℕ}
    (xA : Fin r → A) (yA fA : Fin m → A) (γ α : Fin r → ℕ) (b : Fin m → Fin r → ℕ) (c : ℕ)
    (hum : uA ∈ IsLocalRing.maximalIdeal A) (hc : 1 ≤ c)
    (hα : ∀ l, α l ≤ c * γ l) (hb : ∀ i l, b i l ≤ c * γ l)
    (hg : ∃ ε a : A, IsUnit ε ∧ gA = ε * ∏ l, xA l ^ γ l + gA ^ c * uA * a)
    (hp : ∃ ε a : A, IsUnit ε ∧ πA = ε * ∏ l, xA l ^ α l + gA ^ c * uA * a)
    (hf : ∀ i, ∃ ε a : A, IsUnit ε ∧ fA i = ε * ((∏ l, xA l ^ b i l) * yA i) + gA ^ c * uA * a) :
    Ideal.span {gA} = Ideal.span {∏ l, xA l ^ γ l} ∧ Ideal.span {πA} = Ideal.span {∏ l, xA l ^ α l} ∧
      ∀ i, ∃ Y η : A, IsUnit η ∧ fA i = (∏ l, xA l ^ b i l) * Y ∧ Y - η * yA i ∈ Ideal.span {uA} := by
  obtain ⟨εg, ag, hεg, hg⟩ := hg
  obtain ⟨εp, ap, hεp, hp⟩ := hp
  choose εf af hεf hf using hf
  obtain ⟨⟨η, hη, hgη⟩, ⟨η', hη', hpη⟩, hfs⟩ :=
    hM A uA gA πA xA yA fA γ α b c εg εp ag ap εf af hum hc hεg hεp hεf hα hb hg hp
      (fun i => by rw [hf i]; ring)
  refine ⟨?_, ?_, hfs⟩
  · rw [hgη, Ideal.span_singleton_mul_left_unit hη]
  · rw [hpη, Ideal.span_singleton_mul_left_unit hη']

set_option synthInstance.maxHeartbeats 400000 in
theorem isRegularLocalRing_and_monomialForms_of_ringEquiv (hRQ : RegularOfRegularQuotient.{u}) (hM : MonomialFormsLift.{u}) {R₁ R' : Subalgebra k K} (h : R₁ ≤ R')
    [IsNoetherianRing R'] (I : Ideal R₁) (P : Ideal R') [P.IsPrime] (uu : R') (huP : uu ∈ P) (hu0 : uu ≠ 0)
    (Q : Ideal (R₁ ⧸ I)) [Q.IsPrime] (hQ : Q.comap (Ideal.Quotient.mk I) = P.comap (Subalgebra.inclusion h))
    (φ : (Localization.AtPrime P ⧸ Ideal.span {algebraMap R' (Localization.AtPrime P) uu}) ≃+*
      Localization.AtPrime Q)
    (hφ : ∀ a : R₁, φ (Ideal.Quotient.mk _ (blowupStalkImage h P a)) = quotientStalkImage I Q a)
    {m r s : ℕ} (c : ℕ) (hc : 1 ≤ c) (g₁ π₁ : R₁) (f₁ : Fin m → R₁)
    (hI : ∀ z ∈ I, ∃ κ : R₁, (z : K) = (g₁ : K) ^ c * (uu : K) * κ)
    (x : Fin r → R₁) (y : Fin m → R₁) (σ : Fin s ↪ Fin m) (γ α : Fin r → ℕ) (b : Fin m → Fin r → ℕ)
    (hα : ∀ l, α l ≤ c * γ l) (hb : ∀ i l, b i l ≤ c * γ l)
    (hreg : IsRegularLocalRing (Localization.AtPrime Q))
    (hrsp : IsPartOfRegularSystemOfParameters (Localization.AtPrime Q) (Fin.append (fun l => quotientStalkImage I Q (x l)) (fun j => quotientStalkImage I Q (y (σ j)))))
    (hγs : Ideal.span {quotientStalkImage I Q g₁} = Ideal.span {∏ l, quotientStalkImage I Q (x l) ^ γ l})
    (hαs : Ideal.span {quotientStalkImage I Q π₁} = Ideal.span {∏ l, quotientStalkImage I Q (x l) ^ α l})
    (hbs : ∀ i, Ideal.span {quotientStalkImage I Q (f₁ i)} = Ideal.span {(∏ l, quotientStalkImage I Q (x l) ^ b i l) * quotientStalkImage I Q (y i)}) :
    IsRegularLocalRing (Localization.AtPrime P) ∧
      IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage h P (x l)) (fun j => blowupStalkImage h P (y (σ j))))
          (fun _ : Fin 1 => algebraMap R' (Localization.AtPrime P) uu)) ∧
      Ideal.span {blowupStalkImage h P g₁} = Ideal.span {∏ l, blowupStalkImage h P (x l) ^ γ l} ∧
      Ideal.span {blowupStalkImage h P π₁} = Ideal.span {∏ l, blowupStalkImage h P (x l) ^ α l} ∧
      ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧ blowupStalkImage h P (f₁ i) = (∏ l, blowupStalkImage h P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage h P (y i) ∈ Ideal.span {algebraMap R' (Localization.AtPrime P) uu} := by
  have hum : algebraMap R' (Localization.AtPrime P) uu ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P uu).mpr huP
  have hdom : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors P)
  have hnz : algebraMap R' (Localization.AtPrime P) uu ∈ nonZeroDivisors (Localization.AtPrime P) := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    apply hu0
    exact IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)
      (by rw [map_zero]; exact h0)
  obtain ⟨hAreg, hA2⟩ := isRegularLocalRing_and_cons_of_quotient_ringEquiv hRQ (hB := hreg) _ hum hnz φ
  have hR := exists_isRegularParameterSystem_append_of_ringEquiv _ φ (Fin.append (fun l => blowupStalkImage h P (x l)) (fun j => blowupStalkImage h P (y (σ j))))
    (Fin.append (fun l => quotientStalkImage I Q (x l)) (fun j => quotientStalkImage I Q (y (σ j)))) (fun i => by
      induction i using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left, hφ]
      | right j => rw [Fin.append_right, Fin.append_right, hφ]) hA2 hrsp
  have hg := exists_isUnit_blowupStalkImage_eq_add_of_span_eq h I P Q hQ g₁ uu c hI g₁ (∏ l, x l ^ γ l) (by rw [quotientStalkImage_prod_pow]; exact hγs)
  have hp := exists_isUnit_blowupStalkImage_eq_add_of_span_eq h I P Q hQ g₁ uu c hI π₁ (∏ l, x l ^ α l) (by rw [quotientStalkImage_prod_pow]; exact hαs)
  have hf := fun i => exists_isUnit_blowupStalkImage_eq_add_of_span_eq h I P Q hQ g₁ uu c hI (f₁ i) ((∏ l, x l ^ b i l) * y i)
    (by rw [quotientStalkImage_mul, quotientStalkImage_prod_pow]; exact hbs i)
  rw [blowupStalkImage_prod_pow] at hg hp
  simp only [blowupStalkImage_mul, blowupStalkImage_prod_pow] at hf
  obtain ⟨h1, h2, h3⟩ := span_eq_monomial_of_monomialFormsLift hM (algebraMap R' (Localization.AtPrime P) uu) (blowupStalkImage h P g₁) (blowupStalkImage h P π₁)
    (fun l => blowupStalkImage h P (x l)) (fun i => blowupStalkImage h P (y i)) (fun i => blowupStalkImage h P (f₁ i)) γ α b c hum hc hα hb hg hp hf
  exact ⟨hAreg, hR, h1, h2, h3⟩

end RegularParameterSystemExtension

set_option synthInstance.maxHeartbeats 400000 in
theorem extensionRegularAtPoint_of_chartDecomposition (hD : ExtensionChartDecomposition.{u}) (hRQ : RegularOfRegularQuotient.{u}) (hM : MonomialFormsLift.{u}) (hL : ExtensionLocalQuotientEquiv.{u}) :
    ExtensionRegularAtPoint.{u} := by
  intro k K _ _ _ R S f g π₀ m r s fs d e hRn hSf hSR hf hf0 hg hg0 hde hd h P _ hu huP Q _ hQ g₁ π₁ f₁
    hg₁ hπ₁ hf₁ x y σ γ α b hy hα hb hreg hrsp hγs hαs hbs
  obtain ⟨φ, hφ⟩ := hL R S f g d e hSR hf hg hg0 (by omega) hd h P hu huP Q hQ
  haveI : IsNoetherianRing R := hRn
  haveI := isNoetherianRing_adjoinFractions R S hSf g
  haveI := isNoetherianRing_adjoinFractions (adjoinFractions R S g) {f} (Set.finite_singleton f) (g ^ e)
  have hD1 := (hD R S f g d e hSR hf hg hg0 (by omega) hd).1
  have hI : ∀ z ∈ saturationKernelIdeal R (adjoinFractions R S g) f g, ∃ κ : adjoinFractions R S g,
      (z : K) = (g₁ : K) ^ (e - d) * ((⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e)) : K) * κ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨s0, hs0, heq⟩ := hD1 _ hw
      exact ⟨⟨s0, hs0⟩, by rw [heq, hg₁]⟩
    | zero => exact ⟨0, by simp⟩
    | add a a' _ _ ha ha' =>
      obtain ⟨κa, ha⟩ := ha
      obtain ⟨κb, ha'⟩ := ha'
      exact ⟨κa + κb, by push_cast; rw [ha, ha']; ring⟩
    | smul a w _ hw =>
      obtain ⟨κ, hκ⟩ := hw
      exact ⟨a * κ, by rw [smul_eq_mul]; push_cast; rw [hκ]; ring⟩
  have hu0 : (⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e)) ≠ 0 := fun h0 =>
    div_ne_zero hf0 (pow_ne_zero e hg0) (congrArg Subtype.val h0)
  exact RegularParameterSystemExtension.isRegularLocalRing_and_monomialForms_of_ringEquiv hRQ hM h _ P _ huP hu0 Q hQ φ hφ (e - d) (by omega) g₁ π₁ f₁ hI x y σ γ α b hα hb hreg
    hrsp hγs hαs hbs

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
