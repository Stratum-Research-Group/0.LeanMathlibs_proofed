import Foliation.AllRanks.Local.Slicing.TruncatedFlowLiftIndependence
import Foliation.AllRanks.Local.Slicing.FractionImageRelation
import Foliation.AllRanks.Local.Slicing.LiftedChart
import Foliation.AllRanks.Local.Slicing.DerivationExtendCompletion

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section

section Inj

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem isNoetherianRing_of_isHenselizationAtOrigin {C : RationalChart D} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsNoetherianRing C.R := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let _ : Algebra C.κ C.R := (coefficientFieldHom C hk).toAlgebra
  have : CharZero C.κ := charZero_coefficientField
  have hHA : CodimOne.Local.Statement.IsHenselizationAtOrigin C.κ C.R C.vars := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : C.R →+* B => g z) this
  exact CodimOne.Local.isNoetherianRing_of_isHenselizationAtOrigin C.vars hHA

theorem extendedCompletion_comp_completionMap_injective {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) : Function.Injective (Q.βb.comp Q.completionMap) := by
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  have hΦsub : ∀ f, Q.completionFlowMap f - f ∈ Ideal.span {Q.completedSliceElement} :=
    ((h5.2.2.2 Q.completionMap hcmp).2 Q.completedDerivation hVh Q.completedSliceElement huth).1.2.2.2.2.2.1
  set I : Ideal (SliceCompletionWithVariable Q.sliceChart) := Ideal.span {X none} with hI
  have hτ : Function.Injective ((Ideal.Quotient.mk I).comp (Q.completionInclusion.comp (Q.sliceCompletionMap.comp Q.ψ.toRingHom))) := by
    intro a b h
    change Ideal.Quotient.mk I (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ a))) = Ideal.Quotient.mk I (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ b))) at h
    exact hψinj (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH (quotient_comp_completionInclusion_injective Q hincl h))
  have hmod : ∀ z : P.chart.R, Ideal.Quotient.mk I (Q.βb (Q.completionMap z)) =
      Ideal.Quotient.mk I (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩))) := by
    intro z
    rw [← hβΦ z, Ideal.Quotient.eq]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hΦsub (Q.completionMap z))
    rw [← map_sub, ← neg_sub, ← ha, map_neg, map_mul, hβu]
    exact I.neg_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨hutR, hutc⟩ := huth
  set ut : P.chart.R := ⟨P.sliceElement, hutR⟩
  have hΨu : Q.βb (Q.completionMap ut) ≠ 0 := by
    rw [hutc, hβu]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have := quotient_comp_completionInclusion_injective Q hincl (a₁ := Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) (a₂ := 0)
        (by simp only [RingHom.comp_apply, h0, map_zero])
      have h2 : sliceScaleMonomial Q.sliceChart Q.scaleExponent = 0 := completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH (this.trans (map_zero _).symm)
      unfold sliceScaleMonomial at h2
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h2
      have hx := sliceBoundaryInCompletion_ne_zero Q hcmpH hincl j
      apply hx
      show Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam j)) = 0
      rw [pow_eq_zero_iff'] at hj
      rw [hj.1, map_zero, map_zero]
    · intro h0
      have := congrArg (MvPowerSeries.coeff (Finsupp.single (none : Option (ChartVars Q.sliceChart)) 1)) h0
      rw [MvPowerSeries.coeff_X, if_pos rfl, map_zero] at this
      exact one_ne_zero this

  have hstep : ∀ z : P.chart.R, Q.βb (Q.completionMap z) = 0 → ∃ w : P.chart.R, z = ut * w ∧ Q.βb (Q.completionMap w) = 0 := by
    intro z hz
    have h1 := hmod z
    rw [hz, map_zero] at h1
    have h2 : ((Ideal.Quotient.mk I).comp (Q.completionInclusion.comp (Q.sliceCompletionMap.comp Q.ψ.toRingHom)))
        ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩ = 0 := h1.symm
    have h3 : (⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩ : P.sliceRing Q.sliceMap) = 0 := hτ (h2.trans (map_zero _).symm)
    have h4 : Q.sliceMap z = 0 := congrArg Subtype.val h3
    obtain ⟨w, hw, hzw⟩ := (hSl.2.1 z).mp h4
    refine ⟨⟨w, hw⟩, Subtype.ext hzw, ?_⟩
    have h5' : Q.βb (Q.completionMap z) = Q.βb (Q.completionMap ut) * Q.βb (Q.completionMap ⟨w, hw⟩) := by
      rw [← map_mul, ← map_mul]; congr 2; exact Subtype.ext hzw
    rw [hz] at h5'
    exact (mul_eq_zero.mp h5'.symm).resolve_left hΨu
  have hpow : ∀ n : ℕ, ∀ z : P.chart.R, Q.βb (Q.completionMap z) = 0 → z ∈ Ideal.span {ut} ^ n := by
    intro n
    induction n with
    | zero => intro z _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro z hz
      obtain ⟨w, hzw, hw⟩ := hstep z hz
      rw [hzw, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (ih w hw)
  haveI : IsNoetherianRing P.chart.R := isNoetherianRing_of_isHenselizationAtOrigin hS.isOfRationalType.1.isHenselizationAtOrigin
  have hne : Ideal.span {ut} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    have h0 : Q.sliceMap ut = 0 := (hSl.2.1 ut).mpr ⟨1, Subalgebra.one_mem _, by simp [ut]⟩
    have hu := htop.map Q.sliceMap
    rw [h0] at hu
    exact not_isUnit_zero hu
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {ut}) hne
  intro a b hab
  have hz : Q.βb (Q.completionMap (a - b)) = 0 := by
    rw [map_sub, map_sub]; exact sub_eq_zero.mpr hab
  have hmem : a - b ∈ ⨅ n : ℕ, Ideal.span {ut} ^ n := Ideal.mem_iInf.mpr fun n => hpow n _ hz
  rw [hK] at hmem
  exact sub_eq_zero.mp ((Ideal.mem_bot).mp hmem)

theorem isFractionImage_unique {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {z : E} {x x' : Q.ExtendedFractionField} (h1 : Q.IsFractionImage z x) (h2 : Q.IsFractionImage z x') :
    x = x' :=
  fractionImage_unique (S := P.chart.R) (im := Q.βb.comp Q.completionMap) (extendedCompletion_comp_completionMap_injective Q hQ) h1 h2

end Inj

end

end Foliation.AllRanks.Local.Slicing
