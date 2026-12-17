import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.QuotientPowerApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_ringHom_residueField_modP {Ω : Type u} [CommRing Ω] [IsDomain Ω] [Fact ¬IsUnit (p : Ω)] (nΩ : Ω → ℝ≥0)
    (hn : IsMulUltrametricSeminorm nΩ) (hz : ∀ a, nΩ a = 0 → a = 0) (hdiv : ∀ a b : Ω, nΩ a ≤ nΩ b → b ≠ 0 → b ∣ a)
    (hcomp : ∀ ϖ : Ω, ϖ ≠ 0 → nΩ ϖ < 1 → IsAdicComplete (Ideal.span {ϖ}) Ω)
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ}
    {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (lam : Λ →+* Ω) (ϖ : Ω) (hϖ0 : ϖ ≠ 0) (hϖ1 : nΩ ϖ < 1)
    (htϖ : ∀ j, ϖ ∣ lam (t j)) :
    ∃ g0 : κ →+* ModP Ω p, (∀ x, g0 (red x) - Ideal.Quotient.mk _ (lam x) ∈
        Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : Ω)}) ϖ}) ∧
      ∀ i, g0 (red (s i)) = Ideal.Quotient.mk _ (lam (s i)) := by
  classical
  set mkp := Ideal.Quotient.mk (Ideal.span {(p : Ω)})
  set sb : Fin e → κ := fun i => red (s i)
  have hsb : IsPBasisOfRing p sb := (isPBasis_iff_isPBasisOfRing sb).1 hB.pbasis
  have hker : ∀ (C : Type u) [CommRing C] (g : Λ →+* C), (∀ j, g (t j) = 0) → g (p : Λ) = 0 →
      RingHom.ker red ≤ RingHom.ker g := by
    intro C _ g ht hp0
    rw [hB.red_ker, hB.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact RingHom.mem_ker.2 hp0
    · exact RingHom.mem_ker.2 (ht j)
  by_cases hp0 : (p : Ω) = 0
  · have : CharP Ω p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
    set I := Ideal.span {ϖ}
    let lamBar : Λ →+* Ω ⧸ I := (Ideal.Quotient.mk I).comp lam
    have hk := hker (Ω ⧸ I) lamBar (fun j => by
        show Ideal.Quotient.mk I (lam (t j)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton.2 (htϖ j))
      (by show Ideal.Quotient.mk I (lam (p : Λ)) = 0; rw [map_natCast lam, hp0, map_zero])
    let lamK : κ →+* Ω ⧸ I := RingHom.liftOfSurjective red hB.red_surj ⟨lamBar, hk⟩
    have hlamK : ∀ x, lamK (red x) = lamBar x :=
      fun x => RingHom.liftOfSurjective_comp_apply red hB.red_surj ⟨lamBar, hk⟩ x
    obtain ⟨g0', hg1, hg2⟩ := taylorLiftExists p κ e sb hsb Ω I I ⟨hcomp ϖ hϖ0 hϖ1, le_rfl, isAdicClosed_self _⟩
      lamK (fun i => lam (s i)) (fun i => by show _ = lamK (red (s i)); rw [hlamK]; rfl)
    refine ⟨mkp.comp g0', fun x => ?_, fun i => ?_⟩
    · have h1 : g0' (red x) - lam x ∈ I := by
        rw [← Ideal.Quotient.eq]
        have h2 := RingHom.congr_fun hg1 (red x)
        rw [RingHom.comp_apply] at h2
        rw [h2, hlamK]
        rfl
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
      rw [RingHom.comp_apply, ← map_sub, ← hc, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [RingHom.comp_apply]
      exact congrArg mkp (hg2 i)
  · set IB : Ideal (ModP Ω p) := Ideal.span {mkp ϖ}
    have hpos : 0 < nΩ (p : Ω) := pos_iff_ne_zero.2 fun h => hp0 (hz _ h)
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hpos hϖ1
    have hϖk : (p : Ω) ∣ ϖ ^ k := hdiv _ _ (by rw [seminorm_pow hn]; exact hk.le) hp0
    have hnil : IB ^ k = ⊥ := by
      rw [Ideal.span_singleton_pow, ← map_pow, Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.2 hϖk
    have hmkp : mkp (p : Ω) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    let lamBar : Λ →+* ModP Ω p ⧸ IB := (Ideal.Quotient.mk IB).comp (mkp.comp lam)
    have hk' := hker _ lamBar (fun j => by
        show Ideal.Quotient.mk IB (mkp (lam (t j))) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨c, hc⟩ := htϖ j
        rw [hc, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      (by show Ideal.Quotient.mk IB (mkp (lam (p : Λ))) = 0; rw [map_natCast lam, hmkp, map_zero])
    let lamK : κ →+* ModP Ω p ⧸ IB := RingHom.liftOfSurjective red hB.red_surj ⟨lamBar, hk'⟩
    have hlamK : ∀ x, lamK (red x) = lamBar x :=
      fun x => RingHom.liftOfSurjective_comp_apply red hB.red_surj ⟨lamBar, hk'⟩ x
    obtain ⟨g0, hg1, hg2⟩ := taylorLiftExists p κ e sb hsb (ModP Ω p) IB IB
      ⟨isAdicComplete_of_pow_eq_bot IB k hnil, le_rfl, isAdicClosed_self _⟩ lamK (fun i => mkp (lam (s i)))
      (fun i => by show _ = lamK (red (s i)); rw [hlamK]; rfl)
    refine ⟨g0, fun x => ?_, hg2⟩
    rw [← Ideal.Quotient.eq]
    have h2 := RingHom.congr_fun hg1 (red x)
    rw [RingHom.comp_apply] at h2
    rw [h2, hlamK]
    rfl

section

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_map_mvPolynomial_untiltRingNorm_eq (V : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] (hF : BoundedSeminormsArePullbacks V κ) {Λ : Type u}
    [CommRing Λ] [IsLocalRing Λ] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s t φ) (N : ℕ) (w : MvPolynomial (Fin N) Λ → ℝ≥0) (hw : IsMulUltrametricSeminorm w)
    (hw1 : ∀ g, w g ≤ 1) (hwp : w (p : MvPolynomial (Fin N) Λ) < 1)
    (hwt : ∀ j, w (MvPolynomial.C (t j)) < 1) (hnt : ∃ g, 0 < w g ∧ w g < 1) :
    ∃ (ξ : WittVector p O) (η : MvPolynomial (Fin N) Λ →+* UntiltRing V ξ), IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r := by
  classical
  obtain ⟨Ω, _, _, nΩ, ι, hn, hn1, hι, hdiv, hz, hcomp, hroots⟩ := exists_complete_valuationDomain_extension p w hw hw1 hnt
  have hz0 : nΩ 0 = 0 := hn.1
  have hιp : ι (p : MvPolynomial (Fin N) Λ) = (p : Ω) := map_natCast ι p
  have hnp : nΩ (p : Ω) < 1 := by rw [← hιp, hι]; exact hwp
  have hnu : ¬ IsUnit (p : Ω) := by
    rintro ⟨u, hu⟩
    have h1 : nΩ (u : Ω) * nΩ (↑u⁻¹ : Ω) = 1 := by rw [← hn.2.2.1, Units.mul_inv, hn.2.1]
    have h2 : nΩ (u : Ω) = 1 := by
      refine le_antisymm (hn1 _) ?_
      by_contra hlt
      push Not at hlt
      have h3 := mul_lt_one_of_nonneg_of_lt_one_left (zero_le) hlt (hn1 (↑u⁻¹ : Ω))
      rw [h1] at h3
      exact lt_irrefl _ h3
    rw [hu] at h2
    rw [h2] at hnp
    exact lt_irrefl _ hnp
  haveI : Fact ¬IsUnit (p : Ω) := ⟨hnu⟩
  haveI : IsAdicComplete (Ideal.span {(p : Ω)}) Ω := by
    by_cases hp0 : (p : Ω) = 0
    · rw [hp0, Ideal.span_singleton_eq_bot.2 rfl]; infer_instance
    · exact hcomp _ hp0 hnp
  set lam : Λ →+* Ω := ι.comp MvPolynomial.C with hlam
  obtain ⟨gnt, hgnt0, hgnt1⟩ := hnt
  obtain ⟨ϖ, hϖ0, hϖ1, -, hϖd⟩ := exists_ne_zero_norm_lt_one_dvd nΩ hz0 hdiv
    (Fin.cons (p : Ω) (fun j => lam (t j)) : Fin (m + 1) → Ω) (ι gnt) (by rw [hι]; exact hgnt0)
    (by rw [hι]; exact hgnt1) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hnp
      · simp only [Fin.cons_succ]
        show nΩ (ι (MvPolynomial.C (t j))) < 1
        rw [hι]; exact hwt j)
  have hpϖ : ϖ ∣ (p : Ω) := by simpa using hϖd 0
  have htϖ : ∀ j, ϖ ∣ lam (t j) := fun j => by simpa using hϖd j.succ
  obtain ⟨g0, hP0, hP1⟩ := exists_ringHom_residueField_modP nΩ hn hz hdiv hcomp hB lam ϖ hϖ0 hϖ1 htϖ
  set sb : Fin e → κ := fun i => red (s i)
  have hsb : IsPBasisOfRing p sb := (isPBasis_iff_isPBasisOfRing sb).1 hB.pbasis
  have hK : IsAdicComplete (RingHom.ker (frobenius (ModP Ω p) p)) (ModP Ω p) :=
    isAdicComplete_of_pow_eq_bot _ p (ker_frobenius_pow_eq_bot nΩ hn hn1 hz hdiv)
  choose rs hrs0 hrs using fun i : Fin e => hroots (MvPolynomial.C (s i))
  let r : Fin e → ℕ → ModP Ω p := fun i k => Ideal.Quotient.mk _ (rs i k)
  have hr : ∀ i k, r i (k + 1) ^ p = r i k := fun i k => by
    show Ideal.Quotient.mk _ (rs i (k + 1)) ^ p = Ideal.Quotient.mk _ (rs i k)
    rw [← map_pow, hrs]
  obtain ⟨G, hG0, hG1⟩ := exists_ringHom_perfection_coeff_eq hsb hK r hr g0 (fun i => by
    show g0 (red (s i)) = Ideal.Quotient.mk _ (rs i 0)
    rw [hP1, hrs0]; rfl)
  let σ : PerfectClosure κ p →+* PreTilt Ω p := PerfectClosure.lift κ p (PreTilt Ω p) G
  have hσ : ∀ a, σ (PerfectClosure.of κ p a) = G a := fun a => by
    have h := (PerfectClosure.lift κ p (PreTilt Ω p)).symm_apply_apply G
    exact congrArg (fun g : κ →+* PreTilt Ω p => g a) h
  have hGs : ∀ i, G (sb i) = tiltOfCompatibleRoots (rs i) (hrs i) := fun i => Perfection.ext fun k => hG1 i k
  let elts : Fin (m + N + 1) → MvPolynomial (Fin N) Λ :=
    Fin.cons (p : MvPolynomial (Fin N) Λ) (Fin.append (fun j => MvPolynomial.C (t j)) (fun k => MvPolynomial.X k))
  choose ys hys0 hys using fun i => hroots (elts i)
  let rt : Fin (m + N + 1) → PreTilt Ω p := fun i => tiltOfCompatibleRoots (ys i) (hys i)
  let θ := fontaineThetaMap (n := m + N + 1) σ rt
  have hθX : ∀ i, θ (WittVector.teichmuller p (ofMvPolynomialX i)) = ι (elts i) := fun i => by
    show fontaineThetaMap σ rt _ = _
    rw [fontaineThetaMap_teichmuller, toTilt_X, untilt_tiltOfCompatibleRoots, hys0]
  have hθK : ∀ a : κ, θ (WittVector.teichmuller p (ofBaseField a)) = PreTilt.untilt (G a) := fun a => by
    show fontaineThetaMap σ rt _ = _
    rw [fontaineThetaMap_teichmuller, toTilt_ofBaseField, hσ]
  have hθx : θ (WittVector.teichmuller p (ofMvPolynomialX 0)) = (p : Ω) := by
    rw [hθX]; simp [elts, hιp]
  have hθT : ∀ j, θ (WittVector.teichmuller p (ofMvPolynomialX (Fin.castAdd N j).succ)) = lam (t j) := fun j => by
    rw [hθX]; simp [elts, hlam]
  have hθY : ∀ k, θ (WittVector.teichmuller p (ofMvPolynomialX (Fin.natAdd m k).succ)) = ι (MvPolynomial.X k) := fun k => by
    rw [hθX]; simp [elts]
  have hθF : θ ((p : WittVector p (PerfectPolynomialRing κ p (m + N + 1))) - WittVector.teichmuller p (ofMvPolynomialX 0)) = 0 := by
    rw [map_sub, map_natCast, hθx, sub_self]
  have hp1 : nΩ (θ (p : WittVector p (PerfectPolynomialRing κ p (m + N + 1)))) < 1 := by rw [map_natCast]; exact hnp
  obtain ⟨τ, hτ⟩ := exists_ringHom_v_eq_seminorm_teichmuller V hF nΩ hn hn1 θ hp1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hA := wittIsAdicComplete V
  obtain ⟨hξ, hcmp⟩ := isDistinguished_and_norm_eq_untiltRingNorm V hN nΩ hn hn1 θ (ofMvPolynomialX 0) hθF hp1 τ hτ
  set ξ : WittVector p O := (p : WittVector p O) - WittVector.teichmuller p (τ (ofMvPolynomialX 0)) * 1 with hξdef
  let θ' : WittVector p (PerfectPolynomialRing κ p (m + N + 1)) →+* UntiltRing V ξ := (Ideal.Quotient.mk _).comp (WittVector.map τ)
  have hθ'T : ∀ b, θ' (WittVector.teichmuller p b) =
      Ideal.Quotient.mk _ (WittVector.teichmuller p (τ b)) := fun b => by
    show Ideal.Quotient.mk _ (WittVector.map τ (WittVector.teichmuller p b)) = _
    rw [WittVector.map_teichmuller]
  obtain ⟨ϖ0, hϖ00⟩ := V.exists_val (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ϖ', hϖ'0, hϖ'1, -, hϖ'd⟩ := exists_ne_zero_norm_lt_one_dvd V.v (map_zero _) (fun a b h _ => V.dvd_of_le a b h)
    (Fin.cons (τ (ofMvPolynomialX 0)) (fun j => τ (ofMvPolynomialX (Fin.castAdd N j).succ)) : Fin (m + 1) → O) ϖ0
    (by rw [hϖ00]; norm_num) (by rw [hϖ00]; norm_num) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; rw [hτ, hθx]; exact hnp
      · simp only [Fin.cons_succ]; rw [hτ, hθT]; show nΩ (ι (MvPolynomial.C (t j))) < 1
        rw [hι]; exact hwt j)
  have hϖ'x : ϖ' ∣ τ (ofMvPolynomialX 0) := by simpa using hϖ'd 0
  have hϖ't : ∀ j, ϖ' ∣ τ (ofMvPolynomialX (Fin.castAdd N j).succ) := fun j => by simpa using hϖ'd j.succ
  set J' : Ideal (UntiltRing V ξ) :=
    Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ')} with hJ'
  have hdJ' : ∀ b : O, ϖ' ∣ b →
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p b) ∈ J' := by
    rintro b ⟨c, rfl⟩
    rw [map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hpJ' : (p : UntiltRing V ξ) ∈ J' := by
    have e1 : (p : UntiltRing V ξ) =
        Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (τ (ofMvPolynomialX 0))) := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ξ})) p, Ideal.Quotient.eq, Ideal.mem_span_singleton']
      exact ⟨1, by rw [hξdef]; ring⟩
    rw [e1]; exact hdJ' _ hϖ'x
  have hFP := isPBasisPair_append_of_frobeniusLiftBase hB
  let fO : WittVector p O →+* UntiltRing V ξ ⧸ J' := (Ideal.Quotient.mk J').comp (Ideal.Quotient.mk _)
  have hfO : fO (p : WittVector p O) = 0 := by
    show Ideal.Quotient.mk J' (Ideal.Quotient.mk _ (p : WittVector p O)) = 0
    rw [map_natCast (Ideal.Quotient.mk (Ideal.span {ξ})) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hpJ'
  let ωO := teichmullerRingHom fO hfO
  let ρ : Λ →+* PerfectPolynomialRing κ p (m + N + 1) := (ofBaseField (n := m + N + 1)).comp red
  have hredt : ∀ j, red (t j) = 0 := fun j => by
    rw [← RingHom.mem_ker, hB.red_ker, hB.maxl]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hρt : ∀ j, ρ (t j) = 0 := fun j => by show ofBaseField (red (t j)) = 0; rw [hredt, map_zero]
  let φ0 : Λ →+* UntiltRing V ξ ⧸ J' := ωO.comp (τ.comp ρ)
  let aL : Fin (e + m) → UntiltRing V ξ := Fin.append (fun i => θ' (WittVector.teichmuller p (ρ (s i))))
    (fun j => θ' (WittVector.teichmuller p (ofMvPolynomialX (Fin.castAdd N j).succ)))
  have haL : ∀ k, Ideal.Quotient.mk J' (aL k) = φ0 (Fin.append s t k) := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [aL, Fin.append_left]
      show _ = ωO (τ (ρ (s i)))
      rw [teichmullerRingHom_apply, hθ'T]
      rfl
    · simp only [aL, Fin.append_right]
      show _ = ωO (τ (ρ (t j)))
      rw [hρt, map_zero, map_zero, hθ'T, Ideal.Quotient.eq_zero_iff_mem]
      exact hdJ' _ (hϖ't j)
  obtain ⟨ηL, hηL1, hηL2⟩ := formalEtaleLiftExists p Λ (e + m) (Fin.append s t) hFP (UntiltRing V ξ) J' J'
    ⟨Submodule.fg_span_singleton _, untiltRing_isAdicComplete V hN hA hξ ϖ' hϖ'0 hϖ'1, ⟨1, by rw [pow_one]; exact hpJ'⟩,
      le_rfl, isAdicClosed_self _⟩ φ0 aL haL
  let YB : Fin N → PerfectPolynomialRing κ p (m + N + 1) := fun k => ofMvPolynomialX (Fin.natAdd m k).succ
  let Tb : Fin m → PerfectPolynomialRing κ p (m + N + 1) := fun j => ofMvPolynomialX (Fin.castAdd N j).succ
  let η : MvPolynomial (Fin N) Λ →+* UntiltRing V ξ :=
    MvPolynomial.eval₂Hom ηL (fun k => θ' (WittVector.teichmuller p (YB k)))
  refine ⟨ξ, η, hξ, fun g => ?_⟩
  have hιeval : MvPolynomial.eval₂Hom lam (fun k => θ (WittVector.teichmuller p (YB k))) = ι := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [hlam]
    · intro k; simp only [MvPolynomial.eval₂Hom_X']; exact hθY k
  have hn' := isMulUltrametricSeminorm_untiltRingNorm V hN hξ
  set a := max (nΩ ϖ) (V.v ϖ')
  have ha1 : a < 1 := max_lt hϖ1 hϖ'1
  have hM : ∀ M : ℕ, max (w g) (a ^ M) = max (untiltRingNorm V ξ (η g)) (a ^ M) := by
    intro M
    obtain ⟨ιM, hιM⟩ := exists_ringHom_eval_sub_mem_pow hFP ρ hρt Tb YB M
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (ιM g)
    have h1 := hιM Ω lam θ (Ideal.span {ϖ}) (Submodule.fg_span_singleton _) (Ideal.mem_span_singleton.2 hpϖ)
      (fun j => by
        show θ (WittVector.teichmuller p (ofMvPolynomialX (Fin.castAdd N j).succ)) ∈ _
        rw [hθT]
        exact Ideal.mem_span_singleton.2 (htϖ j))
      (fun i => by
        show lam (s i) = θ (WittVector.teichmuller p (ofBaseField (red (s i))))
        rw [hθK]
        change lam (s i) = PreTilt.untilt (G (sb i))
        rw [hGs, untilt_tiltOfCompatibleRoots, hrs0]
        rfl)
      (fun j => by show lam (t j) = θ (WittVector.teichmuller p (ofMvPolynomialX (Fin.castAdd N j).succ)); rw [hθT])
      (fun x => by
        show lam x - θ (WittVector.teichmuller p (ofBaseField (red x))) ∈ _
        rw [hθK]
        have e1 : Ideal.Quotient.mk (Ideal.span {(p : Ω)}) (PreTilt.untilt (G (red x)) - lam x) ∈
            Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : Ω)}) ϖ} := by
          have hu : Ideal.Quotient.mk (Ideal.span {(p : Ω)}) (PreTilt.untilt (G (red x))) = g0 (red x) :=
            (PreTilt.mk_untilt_eq_coeff_zero _).trans (hG0 (red x))
          rw [map_sub, hu]
          exact hP0 x
        have e2 := mem_span_of_mk_mem_span ϖ _ hpϖ e1
        rw [← neg_sub]
        exact (Ideal.neg_mem_iff _).2 e2)
      g z hz
    have h2 := hιM (UntiltRing V ξ) ηL θ' J' (Submodule.fg_span_singleton _) hpJ'
      (fun j => by rw [hθ'T]; exact hdJ' _ (hϖ't j))
      (fun i => by
        have := hηL2 (Fin.castAdd m i)
        simp only [aL, Fin.append_left] at this
        exact this)
      (fun j => by
        have := hηL2 (Fin.natAdd e j)
        simp only [aL, Fin.append_right] at this
        exact this)
      (fun x => by
        rw [← Ideal.Quotient.eq]
        have h3 := RingHom.congr_fun hηL1 x
        rw [RingHom.comp_apply] at h3
        rw [h3, hθ'T]
        show ωO (τ (ρ x)) = _
        rw [teichmullerRingHom_apply]
        rfl)
      g z hz
    rw [hιeval] at h1
    have b1 : nΩ (ι g - θ z) ≤ a ^ M :=
      (le_pow_of_mem_span_pow hn hn1 ϖ _ M h1).trans (pow_le_pow_left₀ (zero_le) (le_max_left _ _) M)
    have b2 : untiltRingNorm V ξ (η g - θ' z) ≤ a ^ M :=
      (untiltRingNorm_le_of_mem_span_pow V hN hξ ϖ' _ M h2).trans (pow_le_pow_left₀ (zero_le) (le_max_right _ _) M)
    rw [← hι g, max_eq_max_of_sub_le hn _ _ _ b1, hcmp z]
    exact (max_eq_max_of_sub_le hn' _ _ _ b2).symm
  exact (eq_of_forall_max_pow_eq ha1 hM).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
