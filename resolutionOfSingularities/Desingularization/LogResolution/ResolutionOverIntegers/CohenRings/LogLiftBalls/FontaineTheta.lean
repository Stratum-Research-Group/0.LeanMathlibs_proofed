import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormTeichmullerComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section

variable (κ : Type u) [Field κ] [CharP κ p]

abbrev PerfectPolynomialRing (p : ℕ) [Fact p.Prime] [CharP κ p] (n : ℕ) : Type u :=
  PerfectClosure (MvPolynomial (Fin n) (PerfectClosure κ p)) p

variable {κ} {n : ℕ}

noncomputable def ofBaseField : κ →+* PerfectPolynomialRing κ p n :=
  (PerfectClosure.of _ p).comp ((MvPolynomial.C).comp (PerfectClosure.of κ p))

noncomputable def ofMvPolynomialX (i : Fin n) : PerfectPolynomialRing κ p n := PerfectClosure.of _ p (MvPolynomial.X i)

variable {Ω : Type u} [CommRing Ω] [Fact ¬IsUnit (p : Ω)] [IsAdicComplete (Ideal.span {(p : Ω)}) Ω]

noncomputable def toTilt (σ : PerfectClosure κ p →+* PreTilt Ω p) (rts : Fin n → PreTilt Ω p) :
    PerfectPolynomialRing κ p n →+* PreTilt Ω p :=
  PerfectClosure.lift _ p _ (MvPolynomial.eval₂Hom σ rts)

noncomputable def fontaineThetaMap (σ : PerfectClosure κ p →+* PreTilt Ω p) (rts : Fin n → PreTilt Ω p) :
    WittVector p (PerfectPolynomialRing κ p n) →+* Ω :=
  (WittVector.fontaineTheta Ω p).comp (WittVector.map (toTilt σ rts))

theorem fontaineThetaMap_teichmuller (σ : PerfectClosure κ p →+* PreTilt Ω p) (rts : Fin n → PreTilt Ω p) (b : PerfectPolynomialRing κ p n) :
    fontaineThetaMap σ rts (WittVector.teichmuller p b) = PreTilt.untilt (toTilt σ rts b) := by
  rw [fontaineThetaMap, RingHom.comp_apply, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller]

theorem toTilt_X (σ : PerfectClosure κ p →+* PreTilt Ω p) (rts : Fin n → PreTilt Ω p) (i : Fin n) :
    toTilt σ rts (ofMvPolynomialX i) = rts i := by
  show MvPolynomial.eval₂Hom σ rts (MvPolynomial.X i) = rts i
  simp

theorem toTilt_ofBaseField (σ : PerfectClosure κ p →+* PreTilt Ω p) (rts : Fin n → PreTilt Ω p) (a : κ) :
    toTilt σ rts (ofBaseField a) = σ (PerfectClosure.of κ p a) := by
  show MvPolynomial.eval₂Hom σ rts (MvPolynomial.C (PerfectClosure.of κ p a)) = _
  simp

end

section

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {n : ℕ}

theorem exists_ringHom_v_eq_seminorm_teichmuller (V : PerfectCompleteValuation p O) (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) {Ω : Type*} [CommRing Ω]
    (nΩ : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nΩ) (hn1 : ∀ a, nΩ a ≤ 1) (θ : WittVector p (PerfectPolynomialRing κ p n) →+* Ω)
    (hp1 : nΩ (θ (p : WittVector p (PerfectPolynomialRing κ p n))) < 1) :
    ∃ τ : PerfectPolynomialRing κ p n →+* O, ∀ a, V.v (τ a) = nΩ (θ (WittVector.teichmuller p a)) := by
  set T := WittVector.teichmuller p (R := PerfectPolynomialRing κ p n)
  set ι := PerfectClosure.of (MvPolynomial (Fin n) (PerfectClosure κ p)) p
  set β0 : MvPolynomial (Fin n) (PerfectClosure κ p) → ℝ≥0 := fun f => nΩ (θ (T (ι f))) with hβ0
  have hs : IsMulUltrametricSeminorm β0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hβ0, map_zero, T, WittVector.teichmuller_zero, hn.1]
    · simp only [hβ0, map_one, hn.2.1]
    · intro x y; simp only [hβ0, map_mul, hn.2.2.1]
    · intro x y
      simp only [hβ0, map_add]
      exact teichmuller_add_le_max nΩ hn hn1 θ hp1 _ _
  obtain ⟨σ0, hσ0⟩ := hF n β0 hs (fun f => hn1 _)
  refine ⟨PerfectClosure.lift _ p O σ0, fun a => ?_⟩
  have hof : ∀ f, PerfectClosure.lift _ p O σ0 (ι f) = σ0 f := by
    intro f
    have h := (PerfectClosure.lift _ p O).symm_apply_apply σ0
    exact congrArg (fun g : MvPolynomial (Fin n) (PerfectClosure κ p) →+* O => g f) h
  obtain ⟨k, y, hy⟩ := IsPRadical.pow_mem ι p a
  have hpn : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  apply (pow_left_inj₀ (zero_le) (zero_le) hpn).mp
  rw [← map_pow, ← map_pow, ← hy, hof, ← seminorm_pow hn, ← map_pow, ← map_pow, ← hy]
  exact (hσ0 y).symm

end

section

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDistinguished_and_norm_eq_untiltRingNorm (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {Bb : Type u} [CommRing Bb] [CharP Bb p]
    [PerfectRing Bb p] {Ω : Type*} [CommRing Ω] (nΩ : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nΩ) (hn1 : ∀ a, nΩ a ≤ 1)
    (θ : WittVector p Bb →+* Ω) (x : Bb)
    (hθF : θ ((p : WittVector p Bb) - WittVector.teichmuller p x) = 0)
    (hp1 : nΩ (θ (p : WittVector p Bb)) < 1) (τ : Bb →+* O)
    (hτ : ∀ b, V.v (τ b) = nΩ (θ (WittVector.teichmuller p b))) :
    IsDistinguished V ((p : WittVector p O) - WittVector.teichmuller p (τ x) * 1) ∧ ∀ z, nΩ (θ z) =
      untiltRingNorm V ((p : WittVector p O) - WittVector.teichmuller p (τ x) * 1)
        (Ideal.Quotient.mk _ (WittVector.map τ z)) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.isDomain_of_perfectCompleteValuation V
  set W := WittVector p Bb
  set r := nΩ (θ (p : W)) with hrdef
  have hθx : θ (WittVector.teichmuller p x) = θ (p : W) := by
    rw [map_sub, sub_eq_zero] at hθF; exact hθF.symm
  have hτx : V.v (τ x) = r := by rw [hτ, hθx]
  set ξ : WittVector p O := (p : WittVector p O) - WittVector.teichmuller p (τ x) * 1 with hξdef
  have hξ : IsDistinguished V ξ := isDistinguishedSubTeichmuller V (τ x) 1 (by rw [hτx]; exact hp1)
  refine ⟨hξ, fun z => ?_⟩
  set θ' : W →+* UntiltRing V ξ := (Ideal.Quotient.mk _).comp (WittVector.map τ) with hθ'
  show nΩ (θ z) = untiltRingNorm V ξ (θ' z)
  have hn' := isMulUltrametricSeminorm_untiltRingNorm V hN hξ
  have hθ'T : ∀ b, untiltRingNorm V ξ (θ' (WittVector.teichmuller p b)) = V.v (τ b) := by
    intro b
    rw [hθ', RingHom.comp_apply, WittVector.map_teichmuller, untiltRingNorm_mk V hN hξ, (hN ξ hξ).1]
  let S := wittTeichmullerDecomposition p (R := Bb)
  let Nn := comapWittVectorNorms p (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.realValuationNorm V) τ
  have hnB : ∀ b, Nn.nB b = (V.v (τ b) : ℝ) := fun b => rfl
  have hnA1 : ∀ a, Nn.nA a ≤ 1 := fun a => wittDigitNorm_le_one (p := p) (V := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.realValuationNorm V) _
  have hSt : ∀ b, S.teich b = WittVector.teichmuller p b := fun b => rfl
  have hSp : S.p = (p : W) := rfl
  have hF0 : S.teich x + S.p * (-1) = -((p : W) - WittVector.teichmuller p x) := by
    rw [hSt, hSp]; ring
  have hr0 : (0 : ℝ) ≤ r := NNReal.coe_nonneg _
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hp1
  have hθA : ∀ a, (nΩ (θ a) : ℝ) ≤ Nn.nA a :=
    seminorm_le_norm_of_teichmuller_le Nn θ nΩ hn hn1 (fun b => by rw [hSt, hnB, hτ]) r le_rfl hr1
  have hθ'A : ∀ a, (untiltRingNorm V ξ (θ' a) : ℝ) ≤ Nn.nA a := by
    intro a
    rw [hθ', RingHom.comp_apply, untiltRingNorm_mk V hN hξ]
    apply le_wittDigitNorm
    intro c hc
    have : WittVector.map τ a ∈
        Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
      Ideal.mem_span_pair.mpr (by
        obtain ⟨d, hd⟩ := hc
        exact ⟨d, 0, by rw [hd, zero_mul, add_zero, mul_comm]⟩)
    exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.untiltNorm_le_of_mem_span V this
  have hfx : Nn.nB x ≤ (r : ℝ) := by rw [hnB, hτx]
  have huinv : Nn.nA (-1) ≤ 1 := hnA1 _
  have hu : (-1 : W) * (-1) = 1 := by ring
  have hFθ : θ (S.teich x + S.p * (-1)) = 0 := by rw [hF0, map_neg, hθF, neg_zero]
  have hFθ' : θ' (S.teich x + S.p * (-1)) = 0 := by
    rw [hF0, map_neg, neg_eq_zero, hθ', RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_sub,
      map_natCast, WittVector.map_teichmuller, hξdef, mul_one]
    exact Ideal.mem_span_singleton_self _
  have hpθ' : (untiltRingNorm V ξ (θ' S.p) : ℝ) < 1 := by
    rw [hSp, hθ', RingHom.comp_apply, map_natCast, untiltRingNorm_mk V hN hξ]
    exact_mod_cast (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  have hm : ∀ m : ℕ, max (nΩ (θ z) : ℝ) ((r : ℝ) ^ m) =
      max (untiltRingNorm V ξ (θ' z) : ℝ) ((r : ℝ) ^ m) := by
    intro m
    set c := S.red (S.approximationSeq x (-1) z m)
    have hA1 := sub_teichmuller_reduction_approximationSeq_le Nn θ (fun a => (nΩ a : ℝ)) (fun _ => NNReal.coe_nonneg _)
      (fun a b => by rw [hn.2.2.1, NNReal.coe_mul]) hθA x (-1) (-1) hu huinv _ hr0 hr1 hfx hFθ z
      (hnA1 z) m
    have hA2 := sub_teichmuller_reduction_approximationSeq_le Nn θ' (fun a => (untiltRingNorm V ξ a : ℝ)) (fun _ => NNReal.coe_nonneg _)
      (fun a b => by rw [hn'.2.2.1, NNReal.coe_mul]) hθ'A x (-1) (-1) hu huinv _ hr0 hr1 hfx hFθ' z
      (hnA1 z) m
    have hC1 : (nΩ (θ (S.teich c)) : ℝ) = Nn.nB c := by rw [hnB, hSt, hτ]
    have hC2 : (untiltRingNorm V ξ (θ' (S.teich c)) : ℝ) = Nn.nB c := by rw [hnB, hSt, hθ'T]
    have hC0 : 0 ≤ Nn.nB c := by rw [hnB]; exact NNReal.coe_nonneg _
    have ht : (0 : ℝ) ≤ (r : ℝ) ^ m := pow_nonneg hr0 m
    have hA1' : (nΩ (θ z - θ (S.teich c)) : ℝ) ≤
        (nΩ (θ S.p) : ℝ) * max (Nn.nB c) ((r : ℝ) ^ m) := hA1
    have hA2' : (untiltRingNorm V ξ (θ' z - θ' (S.teich c)) : ℝ) ≤
        (untiltRingNorm V ξ (θ' S.p) : ℝ) * max (Nn.nB c) ((r : ℝ) ^ m) := hA2
    have s1 := seminorm_le_max_sub_and_le_max_sub hn (θ z) (θ (S.teich c))
    have s2 := seminorm_le_max_sub_and_le_max_sub hn' (θ' z) (θ' (S.teich c))
    rw [hC1] at s1
    rw [hC2] at s2
    have hpθ : (nΩ (θ S.p) : ℝ) < 1 := hr1
    have e1 := max_eq_max_of_ultrametric_bounds s1.1 s1.2 hA1' hpθ hC0 ht
    have e2 := max_eq_max_of_ultrametric_bounds s2.1 s2.2 hA2' hpθ' hC0 ht
    rw [e1, e2]
  exact_mod_cast eq_of_forall_max_pow_eq (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hr1 hm

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
