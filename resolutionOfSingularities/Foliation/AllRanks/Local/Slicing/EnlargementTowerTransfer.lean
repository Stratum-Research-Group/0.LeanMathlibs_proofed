import Foliation.AllRanks.Local.Slicing.EnlargementIndEtaleFirstConjunct
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Polynomial Algebra

section Osh

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem isIntegrallyClosed_boundaryNormalization (D : UniformizationData k Ω E) : IsIntegrallyClosed D.boundaryNormalization := by
  haveI : IsIntegrallyClosed ((integralClosure D.localRing E).restrictScalars k : Subalgebra k E) := by
    refine GradedData.isIntegrallyClosed_of_div_integral _ fun x a b ha hb hb0 hxb hint => ?_
    show x ∈ integralClosure D.localRing E
    rw [mem_integralClosure_iff]
    letI : Algebra (integralClosure D.localRing E) E := inferInstance
    have h1 : IsIntegral (integralClosure D.localRing E) x := by
      have : IsIntegral (((integralClosure D.localRing E).restrictScalars k : Subalgebra k E)) x := hint
      exact this
    let R := D.localRing
    let C := integralClosure R E
    letI aRC : Algebra R C := C.algebra
    letI aCE : Algebra C E := C.toAlgebra
    letI aRE : Algebra R E := R.toAlgebra
    letI : @IsScalarTower R C E aRC.toSMul aCE.toSMul aRE.toSMul :=
      @IsScalarTower.of_algebraMap_eq R C E R.toCommSemiring C.toCommSemiring inferInstance
        aRC aCE aRE (fun _ => rfl)
    letI : Algebra.IsIntegral R C := integralClosure.algebraIsIntegral
    exact isIntegral_trans (R := R) (A := C) x h1
  exact isIntegrallyClosed_inf_of_inv_mem D.adjoinBoundary.toSubalgebra (fun z hz => D.adjoinBoundary.inv_mem hz)

end Osh

section Tow

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}
variable {n ρ : ℕ} {C : RationalChart D} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ} {p0 : Fin C.c}
  {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂} {eps₂ : R₂ →ₐ[k] Ω}

set_option maxHeartbeats 2000000 in

theorem isLocalIndEtaleOver_localizationAt_enlarge (hS : SlicingHypotheses n ρ D C X al cg p0) (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂))
    (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) (B : Subalgebra k E) [IsIntegrallyClosed B] [IsNoetherianRing B]
    (hT : IsLocalIndEtaleOver B (Statement.RationalCharts.localizationAt C.R (RingHom.ker C.toAmbient.toRingHom))) :
    IsLocalIndEtaleOver B (Statement.RationalCharts.localizationAt R₂ (RingHom.ker eps₂.toRingHom)) := by
  classical
  have hac : IsAlgClosed E := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity.isAlgClosed
  have hrat := hS.isOfRationalType
  have hens := hrat.1.isHenselizationAtOrigin
  have hens₂ := hrat₂.1.isHenselizationAtOrigin
  haveI : IsLocalRing C.R := isLocalRing_of_isHenselizationAtOrigin hens
  haveI : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hens₂
  haveI : IsRegularLocalRing C.R := isRegularLocalRing_of_isHenselizationAtOrigin hens
  haveI hRn : IsIntegrallyClosed C.R := isIntegrallyClosed_of_isHenselizationAtOrigin hens
  obtain ⟨⟨hκ, hfin⟩, hext⟩ := coeffField_finite_and_eps_extends_of_isFiniteResidueEnlargement hE

  let tt : Ideal C.R := RingHom.ker C.toAmbient.toRingHom
  let tt₂ : Ideal R₂ := RingHom.ker eps₂.toRingHom
  have htt : tt.IsPrime := RingHom.ker_isPrime _
  have htt₂ : tt₂.IsPrime := RingHom.ker_isPrime _
  set Rt := Statement.RationalCharts.localizationAt C.R tt with hRt
  set Rt₂ := Statement.RationalCharts.localizationAt R₂ tt₂ with hRt₂
  have hT' : IsLocalIndEtaleOver B Rt := hT
  haveI : IsLocalRing Rt := isLocalRing_localizationAt C.R tt htt
  haveI : IsLocalRing Rt₂ := isLocalRing_localizationAt R₂ tt₂ htt₂
  haveI : IsNoetherianRing Rt := by
    letI := (Subalgebra.inclusion (le_localizationAt C.R tt htt)).toRingHom.toAlgebra
    haveI := isLocalization_localizationAt C.R tt htt
    exact IsLocalization.isNoetherianRing tt.primeCompl Rt inferInstance
  haveI hRtn : IsIntegrallyClosed Rt := isIntegrallyClosed_localizationAt C.R tt htt hRn
  have hR₂Rt₂ : R₂ ≤ Rt₂ := le_localizationAt R₂ tt₂ htt₂
  have hnot : ∀ s : C.R, s ∉ tt → (⟨(s : E), hR s.2⟩ : R₂) ∉ tt₂ := by
    intro s hs h
    apply hs
    show C.toAmbient s = 0
    have : eps₂ (Subalgebra.inclusion hR s) = 0 := h
    rwa [hext] at this
  have hRtRt₂ : Rt ≤ Rt₂ := by
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff C.R tt htt z).1 hz
    exact (mem_localizationAt_iff R₂ tt₂ htt₂ _).2 ⟨⟨a, hR a.2⟩, ⟨b, hR b.2⟩, hnot b hb, rfl⟩
  obtain ⟨V', hV', hV'dom, htriv'⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating Rt₂
  have hRtV : ∀ z ∈ Rt, z ∈ V' := fun z hz => hV' z (hRtRt₂ hz)

  have hv'unit : ∀ z ∈ R₂, IsUnitIn R₂ z → V'.valuation z = 1 := by
    intro z hz hu
    have hu' : IsUnit (⟨z, hR₂Rt₂ hz⟩ : Rt₂) :=
      IsUnit.of_mul_eq_one (⟨z⁻¹, hR₂Rt₂ hu.2.2⟩ : Rt₂) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact valuation_eq_one_of_isUnit_subalgebra V' hV' hu'
  have hRtdom : ∀ z ∈ Rt, V'.valuation z = 1 → z⁻¹ ∈ Rt := by
    intro z hz h1
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff C.R tt htt _).1 hz
    have hz0 : (a : E) / b ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V' h1
    have hinv := hV'dom _ (hRtRt₂ hz) h1
    obtain ⟨a', b', hb', he⟩ := (mem_localizationAt_iff R₂ tt₂ htt₂ _).1 hinv
    have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_prime C.R tt htt hb
    have hb'0 : (b' : E) ≠ 0 := coe_ne_zero_of_not_mem_prime R₂ tt₂ htt₂ hb'
    have ha0 : (a : E) ≠ 0 := by intro h; apply hz0; rw [h, zero_div]

    have hprod : (a : E) * a' = b * b' := by
      rw [inv_div, div_eq_div_iff ha0 hb'0] at he
      linear_combination -he
    have ha : a ∉ tt := by
      intro hat
      have h1 : C.toAmbient a = 0 := hat
      have h2 : eps₂ (⟨(a : E), hR a.2⟩ * a' : R₂) = eps₂ (⟨(b : E), hR b.2⟩ * b' : R₂) := by
        congr 1; exact Subtype.ext hprod
      rw [_root_.map_mul, _root_.map_mul] at h2
      have h3 : eps₂ ⟨(a : E), hR a.2⟩ = 0 := by
        have := hext a
        rw [← this] at h1; exact h1
      rw [h3, zero_mul] at h2
      have h4 : eps₂ ⟨(b : E), hR b.2⟩ ≠ 0 := by
        have := hext b
        intro h0; apply hb; show C.toAmbient b = 0; rw [← this]; exact h0
      have h5 : eps₂ b' ≠ 0 := hb'
      exact mul_ne_zero h4 h5 h2.symm
    rw [inv_div]
    exact (mem_localizationAt_iff C.R tt htt _).2 ⟨b, a, ha, rfl⟩

  haveI := hfin
  obtain ⟨θ, hθ, hgen⟩ := exists_primitiveElement_aeval_of_charZero (IntermediateField.extendScalars hκ)
  have hθκ₂ : θ ∈ κ₂ := hθ
  have hθint : IsIntegral C.κ θ := by
    have := IsIntegral.of_finite C.κ (⟨θ, hθ⟩ : IntermediateField.extendScalars hκ)
    exact this.map (IsScalarTower.toAlgHom C.κ (IntermediateField.extendScalars hκ) E)
  have hκ₂unit : ∀ c ∈ κ₂, c ≠ 0 → IsUnitIn R₂ c := fun c hc hc0 =>
    ⟨hens₂.1 c hc, hc0, hens₂.1 _ (κ₂.inv_mem hc)⟩
  have hκ₂P : ∀ P : Polynomial C.κ, aeval θ P ∈ κ₂ := by
    intro P
    rw [aeval_eq_sum_range]
    refine κ₂.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact κ₂.mul_mem (hκ (P.coeff i).2) (pow_mem hθκ₂ i)
  have hRRt : C.R ≤ Rt := le_localizationAt C.R tt htt
  let jR : C.κ →+* Rt := (Subalgebra.inclusion hRRt).toRingHom.comp (coeffFieldToSubringHom hens.1)
  have haevR : ∀ (P : Polynomial C.κ) (z : E), aeval z (P.map jR) = aeval z P := by
    intro P z; simp only [aeval_def, eval₂_map]; congr 1
  have hθHR : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V' Rt θ := by
    refine Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic hRtV ((minpoly.monic hθint).map jR) ?_ ?_
    · rw [haevR]; exact minpoly.aeval C.κ θ
    · rw [derivative_map, haevR]
      have hsep : (minpoly C.κ θ).Separable := (minpoly.irreducible hθint).separable
      have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval C.κ θ)
      exact hv'unit _ (hens₂.1 _ (hκ₂P _)) (hκ₂unit _ (hκ₂P _) hne)
  have hθV : θ ∈ V' := hθHR.mem hRtV
  let T₁ : Subalgebra k E := Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V' Rt θ
  have hRtT₁ : Rt ≤ T₁ := fun z hz => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra _ θ hz
  have hT₁V : ∀ z ∈ T₁, z ∈ V' := fun z hz => Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_mem_unitDenominatorSubalgebra hRtV hθV hz
  have hT₁dom : ∀ z ∈ T₁, V'.valuation z = 1 → z⁻¹ ∈ T₁ := fun z hz h1 => Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hz h1
  have hstep1 : IsLocalIndEtaleOver B T₁ :=
    isLocalIndEtaleOver_trans_of_valuation hac htriv' hT' hRtn hRtT₁ hRtV hRtdom hT₁V hT₁dom
      (fun z hz => ⟨θ, Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ θ, hθHR, hz⟩)
  have hT₁n : IsIntegrallyClosed T₁ := by
    letI : Algebra Rt T₁ := (Subalgebra.inclusion hRtT₁).toRingHom.toAlgebra
    have hess : EssentiallyEtale Rt T₁ :=
      StrictHenselisationInClosure.essentiallyEtale_localizedAdjoin Rt hRtV hθHR T₁.val.toRingHom Subtype.val_injective (fun a => rfl)
        (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.2⟩)
    exact essentiallyEtaleOverNormalIsNormal Rt T₁ hess
  have hθRt₂ : θ ∈ Rt₂ := hR₂Rt₂ (hens₂.1 θ hθκ₂)
  have hT₁Rt₂ : T₁ ≤ Rt₂ := by
    rintro _ ⟨P, P', hP', rfl⟩
    have hA := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset Rt₂ (fun s hs => hRtRt₂ hs) hθRt₂
    rw [div_eq_mul_inv]
    exact Rt₂.mul_mem (hA P) (hV'dom _ (hA P') hP')

  obtain ⟨V, hR₂V, hR₂dom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating R₂
  have hEq := eq_hensLocalPolyAtOrigin hens₂ V hac hR₂V hR₂dom htriv
  have hK1₂ := valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom
  have hxv₂ := valuation_var_lt_one_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom
  have hvv' : ∀ z ∈ R₂, V.valuation z = 1 → V'.valuation z = 1 := fun z hz h1 =>
    hv'unit z hz ⟨hz, Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1, hR₂dom z hz h1⟩
  set x₂ : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → E := fun v => (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : R₂) : E) with hx₂
  have hpolQ : ∀ p : MvPolynomial (Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) κ₂, MvPolynomial.aeval x₂ p ∈ T₁ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨P, hP⟩ := hgen a a.2
      rw [MvPolynomial.aeval_C]
      show (a : E) ∈ T₁
      rw [hP, aeval_eq_sum_range]
      refine T₁.sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact T₁.mul_mem (hRtT₁ (hRRt (hens.1 _ (P.coeff i).2))) (T₁.pow_mem (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ θ) i)
    | add p q hp hq => rw [_root_.map_add]; exact T₁.add_mem hp hq
    | mul_X p v hp =>
      rw [_root_.map_mul, MvPolynomial.aeval_X]
      refine T₁.mul_mem hp (hRtT₁ (hRRt ?_))
      rw [hx₂]; simp only; rw [vars_enlarge C κ₂ R₂ hR eps₂ v]; exact (C.vars v).2
  have hSR₂ : ∀ s ∈ localPolyAtOrigin κ₂ x₂, s ∈ R₂ := fun s hs => hEq.ge (localPolyAtOrigin_le_hensLocalPolyAtOrigin hs)
  have hSQ : localPolyAtOrigin κ₂ x₂ ≤ T₁ := by
    rintro _ ⟨p, q, hq0, hq1, rfl⟩
    rw [div_eq_mul_inv]
    have hqR : MvPolynomial.aeval x₂ q ∈ R₂ := by
      have := hSR₂ _ (aeval_mem_localPolyAtOrigin (K := κ₂) (x := x₂) q)
      exact this
    exact T₁.mul_mem (hpolQ p) (Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra (hpolQ q) (hvv' _ hqR (valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1₂ hxv₂ hq0)))
  have hSQ' : localPolyAtOrigin (enlargeResidueField C κ₂ R₂ hR eps₂).κ
      (fun v => (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : (enlargeResidueField C κ₂ R₂ hR eps₂).R) : E)) ≤ T₁ := hSQ
  have hSR₂' : ∀ s ∈ localPolyAtOrigin (enlargeResidueField C κ₂ R₂ hR eps₂).κ
      (fun v => (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : (enlargeResidueField C κ₂ R₂ hR eps₂).R) : E)), s ∈ R₂ := hSR₂

  refine isLocalIndEtaleOver_trans_of_valuation hac htriv' hstep1 hT₁n hT₁Rt₂ hT₁V hT₁dom hV' hV'dom ?_
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff R₂ tt₂ htt₂ _).1 hz
  obtain ⟨η, hη, hab⟩ := exists_common_henselRoot_of_finset (V := V) (hac := hac) (htriv := htriv) {(a : E), (b : E)}
    (fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hEq.le a.2
      · rw [Finset.mem_singleton] at hw; rw [hw]; exact hEq.le b.2)
  have hηR₂ : η ∈ R₂ := hEq.ge (locV_le_henselizationAlongValuation hη (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ η))

  have htr : ∀ w ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (localPolyAtOrigin (enlargeResidueField C κ₂ R₂ hR eps₂).κ
      (fun v => (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : (enlargeResidueField C κ₂ R₂ hR eps₂).R) : E))) η, w ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V' T₁ η := by
    rintro _ ⟨P, P', hP', rfl⟩
    have hP'R : aeval η P' ∈ R₂ := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset R₂ hSR₂' hηR₂ P'
    refine ⟨P.map (Subalgebra.inclusion hSQ').toRingHom, P'.map (Subalgebra.inclusion hSQ').toRingHom, ?_, ?_⟩
    · rw [aeval_map_subalgebraInclusion hSQ']; exact hvv' _ hP'R hP'
    · rw [aeval_map_subalgebraInclusion hSQ', aeval_map_subalgebraInclusion hSQ']
  have hbunit : V'.valuation (b : E) = 1 := by
    have hbu : IsUnit (⟨(b : E), hR₂Rt₂ b.2⟩ : Rt₂) := by
      have h0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_prime R₂ tt₂ htt₂ hb
      have hinv : (b : E)⁻¹ ∈ Rt₂ := (mem_localizationAt_iff R₂ tt₂ htt₂ _).2 ⟨1, b, hb, by simp⟩
      exact IsUnit.of_mul_eq_one (⟨(b : E)⁻¹, hinv⟩ : Rt₂) (Subtype.ext (mul_inv_cancel₀ h0))
    exact valuation_eq_one_of_isUnit_subalgebra V' hV' hbu
  have ha' := htr _ (hab _ (Finset.mem_insert_self _ _))
  have hb' := htr _ (hab _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine ⟨η, hR₂Rt₂ hηR₂, ?_, ?_⟩
  · haveI := hT₁n
    refine Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic hT₁V ((minpoly.monic hη.1.1).map (Subalgebra.inclusion hSQ').toRingHom) ?_ ?_
    · rw [aeval_map_subalgebraInclusion hSQ']; exact minpoly.aeval _ η
    · rw [derivative_map, aeval_map_subalgebraInclusion hSQ']
      exact hvv' _ (Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset R₂ hSR₂' hηR₂ _) hη.1.2
  · rw [div_eq_mul_inv]
    exact (Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V' T₁ η).mul_mem ha' (Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hb' hbunit)

theorem isTowerChart_enlarge (hS : SlicingHypotheses n ρ D C X al cg p0) (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂))
    (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) (hT : IsTowerChart C) : IsTowerChart (enlargeResidueField C κ₂ R₂ hR eps₂) := by
  have hT' : IsLocalIndEtaleOver D.boundaryNormalization (Statement.RationalCharts.localizationAt C.R (RingHom.ker C.toAmbient.toRingHom)) := hT
  haveI hpr : (RingHom.ker C.toAmbient.toRingHom).IsPrime := RingHom.ker_isPrime _
  haveI : IsLocalRing (Statement.RationalCharts.localizationAt C.R (RingHom.ker C.toAmbient.toRingHom)) :=
    isLocalRing_localizationAt C.R _ (RingHom.ker_isPrime C.toAmbient.toRingHom)
  haveI : IsNoetherianRing (Statement.RationalCharts.localizationAt C.R (RingHom.ker C.toAmbient.toRingHom)) := by
    haveI : IsRegularLocalRing C.R := isRegularLocalRing_of_isHenselizationAtOrigin hS.isOfRationalType.1.isHenselizationAtOrigin
    letI := (Subalgebra.inclusion (le_localizationAt C.R _ (RingHom.ker_isPrime C.toAmbient.toRingHom))).toRingHom.toAlgebra
    haveI := isLocalization_localizationAt C.R _ (RingHom.ker_isPrime C.toAmbient.toRingHom)
    exact IsLocalization.isNoetherianRing (RingHom.ker C.toAmbient.toRingHom).primeCompl _ inferInstance
  haveI : IsNoetherianRing D.boundaryNormalization := isNoetherianRing_of_isLocalIndEtaleOver hT'
  haveI : IsIntegrallyClosed D.boundaryNormalization := isIntegrallyClosed_boundaryNormalization D
  exact isLocalIndEtaleOver_localizationAt_enlarge hS hE hrat₂ D.boundaryNormalization hT'

end Tow

end Foliation.AllRanks.Local.Slicing
