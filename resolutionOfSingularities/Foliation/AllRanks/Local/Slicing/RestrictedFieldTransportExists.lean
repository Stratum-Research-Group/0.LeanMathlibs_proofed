import Foliation.AllRanks.Local.Slicing.ConjugatedDerivationOnChart
import Foliation.AllRanks.Local.Slicing.SliceListLift

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 4000000 in

set_option synthInstance.maxHeartbeats 150000 in
theorem restrictedFieldTransportExists : RestrictedFieldTransportExists k Ω := by
  intro n ρ E _ _ D P Q hQ θs hθs δ hδ
  obtain ⟨h, hR, h0, hh⟩ := exists_den_conjDerivation_chart Q hQ θs hθs δ hδ
  set Dg := conjDerivation Q.galoisTwist δ with hDg
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hcmpH, hincl, -, -, -⟩ := postHolds_components Q hQ
  set me : Q.sliceChart.R := sliceScaleMonomial Q.sliceChart Q.scaleExponent with hme
  have hme0 : (me : Q.sliceAmbient) ≠ 0 := by
    have hx : ∀ i, (Q.sliceChart.monomialParam i : Q.sliceAmbient) ≠ 0 := fun i hx => by
      have h1 : Q.sliceChart.monomialParam i = 0 := Subtype.ext hx
      exact hRat.2.1.2.2.2.1 i (by rw [h1, map_zero])
    rw [hme, sliceScaleMonomial]
    push_cast
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))
  let thL : Q.sliceChart.R →ₗ[k] Q.sliceChart.R :=
    { toFun := fun z => ⟨(me : Q.sliceAmbient) * (h * Dg z), Q.sliceChart.R.mul_mem me.2 (hh z z.2)⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, map_add]
        ring
      map_smul' := fun c a => by
        apply Subtype.ext
        simp only [Subalgebra.coe_smul, Derivation.map_smul, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }
  let th : Derivation k Q.sliceChart.R Q.sliceChart.R := Derivation.mk' thL (fun a b => by
    apply Subtype.ext
    simp only [thL, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul, Subalgebra.coe_add, smul_eq_mul,
      Derivation.leibniz]
    ring)
  have hth_apply : ∀ z : Q.sliceChart.R, ((th z : Q.sliceChart.R) : Q.sliceAmbient) = (me : Q.sliceAmbient) * (h * Dg z) := fun z => rfl
  have hth : th me ∈ Ideal.span {me} :=
    Ideal.mem_span_singleton'.mpr ⟨⟨h * Dg me, hh _ me.2⟩, Subtype.ext (by
      rw [hth_apply]; simp only [Subalgebra.coe_mul]; ring)⟩
  obtain ⟨thu, hmc, hβ, hval⟩ := exists_logDerivation_transport_of_sliceScaleMonomial Q hQ th hth
  set img : Q.sliceChart.R →+* Q.ExtendedFractionField := (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp (Q.completionInclusion.comp Q.sliceCompletionMap) with himg
  have hinj : Function.Injective img :=
    (IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp
      ((injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH))
  set mh : Q.sliceChart.R := ⟨(me : Q.sliceAmbient) * h, Q.sliceChart.R.mul_mem me.2 hR⟩ with hmh
  have hmh0 : mh ≠ 0 := fun e => mul_ne_zero hme0 h0 (congrArg Subtype.val e)
  set c0 := img mh with hc0
  have hc00 : c0 ≠ 0 := fun e => hmh0 (hinj (by rw [← hc0, e, map_zero]))
  refine ⟨c0⁻¹ • thu, ?_, ?_, ?_⟩
  · obtain ⟨g0, hg0, T, hT, hcont⟩ := hmc
    have hn : Q.completionInclusion (Q.sliceCompletionMap mh) ≠ 0 := fun e => hc00 (by rw [hc0, himg]; simp [e])
    refine ⟨Q.completionInclusion (Q.sliceCompletionMap mh) * g0, mul_ne_zero hn hg0, T, fun x => ?_, hcont⟩
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, ← hT x]
    have : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap mh)) = c0 := rfl
    rw [this]
    field_simp
  · rw [Derivation.smul_apply, hβ, smul_zero]
  · rintro z x ⟨a, b, hb0, hab, himgab⟩
    rw [Derivation.smul_apply, smul_eq_mul, hval z]
    have hDz : Dg z = (a : Q.sliceAmbient) / b := hab
    have key : b * th z = mh * a := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul]
      rw [hth_apply, hDz, hmh]
      try field_simp
    have e1 : img b * img (th z) = c0 * (img b * x) := by
      rw [← map_mul, key, map_mul, hc0]
      congr 1
      try exact himgab
    have hb' : img b ≠ 0 := fun e => hb0 (congrArg Subtype.val (hinj (e.trans (map_zero img).symm)))
    have e2 : img (th z) = c0 * x := mul_left_cancel₀ hb' (by rw [e1]; ring)
    show c0⁻¹ * img (th z) = x
    rw [e2, inv_mul_cancel_left₀ hc00]

end Foliation.AllRanks.Local.Slicing
