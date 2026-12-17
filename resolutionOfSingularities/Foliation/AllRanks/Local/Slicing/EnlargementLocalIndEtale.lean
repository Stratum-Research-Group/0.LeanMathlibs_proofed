import Foliation.AllRanks.Local.Slicing.HenselOriginAsValuationHenselization
import Foliation.Curves.LocalToGlobal.StrictHenselisationIndEtale
import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationSubalgebras
import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.CodimOne.Local.HenselizationAtOriginRegular
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Polynomial Algebra

section Prim

theorem exists_primitiveElement_aeval_of_charZero {κ E : Type*} [Field κ] [Field E] [Algebra κ E] [CharZero κ] (M : IntermediateField κ E)
    [FiniteDimensional κ M] :
    ∃ θ : E, θ ∈ M ∧ ∀ c ∈ M, ∃ P : Polynomial κ, c = Polynomial.aeval θ P := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element κ M
  refine ⟨α, α.2, fun c hc => ?_⟩
  have hint : IsIntegral κ (α : E) := (IsIntegral.of_finite κ α).map (IsScalarTower.toAlgHom κ M E)
  have h1 : (IntermediateField.adjoin κ {(α : E)} : IntermediateField κ E) = M := by
    have := congrArg (IntermediateField.map M.val) hα
    rw [IntermediateField.adjoin_map] at this
    simp only [Set.image_singleton] at this
    have e : (M.val α : E) = (α : E) := rfl
    rw [e] at this
    rw [this]
    ext x; simp
  rw [← h1] at hc
  have hc' : c ∈ (IntermediateField.adjoin κ {(α : E)} : IntermediateField κ E).toSubalgebra := hc
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hc'
  obtain ⟨P, hP⟩ := hc'
  exact ⟨P, hP.symm⟩

end Prim

section Reg

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem isRegularLocalRing_of_isHenselizationAtOrigin {κ : IntermediateField k E} {R : Subalgebra k E} {W : Type} [Fintype W] {y : W → R}
    (hR : IsHenselizationAtOrigin κ R y) : IsRegularLocalRing R := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hR
  let _ : Algebra κ R := (coeffFieldToSubringHom hk).toAlgebra
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have hHA : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : R) = algebraMap κ R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : R →+* B => g z) this
  exact CodimOne.Local.isRegularLocalRing_of_isHenselizationAtOrigin y hHA

theorem isIntegrallyClosed_of_isHenselizationAtOrigin {κ : IntermediateField k E} {R : Subalgebra k E} {W : Type} [Fintype W]
    {y : W → R} (hR : IsHenselizationAtOrigin κ R y) : IsIntegrallyClosed R := by
  haveI := isRegularLocalRing_of_isHenselizationAtOrigin hR
  exact Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing R

end Reg

section Comp

theorem localIndEtale_essentiallyEtale_trans_of_isLocalHom_first {P Q H : Type u} [CommRing P] [CommRing Q] [CommRing H] [Algebra P Q] [Algebra Q H]
    [Algebra P H] [IsScalarTower P Q H] (hPQ : EssentiallyEtale P Q) (hlPQ : IsLocalHom (algebraMap P Q))
    (hQH : LocalIndEtale Q H) : LocalIndEtale P H := by
  obtain ⟨hl, ι, Rα, hdir, hcov, hR⟩ := hQH
  let e : ∀ i, Rα i ≃ₐ[P] (Rα i).restrictScalars P := fun i =>
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨?_, ι, fun i => (Rα i).restrictScalars P, ?_, hcov, fun i => ⟨?_, ?_⟩⟩
  · rw [IsScalarTower.algebraMap_eq P Q H]
    exact RingHom.isLocalHom_comp _ _
  · exact hdir.mono_comp _ fun _ _ h => h
  · refine ⟨fun x hx => ?_⟩
    have h1 : IsUnit ((e i).symm x) := (hR i).1.map_nonunit _ hx
    have h2 := h1.map (e i)
    rwa [AlgEquiv.apply_symm_apply] at h2
  · have h1 : EssentiallyEtale P (Rα i) := essentiallyEtaleTrans P Q (Rα i) hPQ (hR i).2
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv h1 (e i)

end Comp

section Ind

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem aeval_map_intermediateFieldInclusion {κ κ₂ : IntermediateField k E} (hκ : κ ≤ κ₂) {W : Type} (x : W → E)
    (p : MvPolynomial W κ) :
    MvPolynomial.aeval x (p.map (IntermediateField.inclusion hκ : κ →+* κ₂)) = MvPolynomial.aeval x p := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem localIndEtale_of_chartEnlargement (hac : IsAlgClosed E) {κ κ₂ : IntermediateField k E} (hκ : κ ≤ κ₂)
    (hfin : FiniteDimensional κ (IntermediateField.extendScalars hκ))
    {R R₂ : Subalgebra k E} (hRR : R ≤ R₂) {W : Type} [Fintype W] {y : W → R} {y₂ : W → R₂}
    (hy : ∀ v, (y₂ v : E) = y v) (hR : IsHenselizationAtOrigin κ R y) (hR₂ : IsHenselizationAtOrigin κ₂ R₂ y₂) :
    IsLocalIndEtaleOver R R₂ := by
  classical
  haveI hRl : IsLocalRing R := isLocalRing_of_isHenselizationAtOrigin hR
  haveI hR₂l : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hR₂
  obtain ⟨V, hR₂V, hR₂dom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating R₂
  have hRV : ∀ z ∈ R, z ∈ V := fun z hz => hR₂V z (hRR hz)

  have hmax : ∀ z : R, z ∈ maximalIdeal R → Subalgebra.inclusion hRR z ∈ maximalIdeal R₂ := by
    intro z hz
    obtain ⟨_, _, _, hspan, _⟩ := hR
    obtain ⟨_, _, _, hspan₂, _⟩ := hR₂
    rw [← hspan] at hz
    have h1 := Ideal.mem_map_of_mem (Subalgebra.inclusion hRR) hz
    rw [Ideal.map_span] at h1
    rw [← hspan₂]
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨v, Subtype.ext (hy v)⟩
  have hRdom : ∀ z ∈ R, V.valuation z = 1 → z⁻¹ ∈ R := by
    intro z hz h1
    by_cases hu : IsUnit (⟨z, hz⟩ : R)
    · obtain ⟨u, hu⟩ := hu
      have hz0 : z ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
      have e : z⁻¹ = ((u⁻¹ : Rˣ) : R) := by
        have : (z : E) * ((u⁻¹ : Rˣ) : R) = 1 := by
          have := congrArg (fun t : R => (t : E)) (u.mul_inv)
          simp only [hu, Subalgebra.coe_mul, Subalgebra.coe_one] at this
          exact this
        exact (eq_inv_of_mul_eq_one_right this).symm
      rw [e]; exact ((u⁻¹ : Rˣ) : R).2
    · exfalso
      have hm := hmax _ ((mem_maximalIdeal _).2 hu)
      exact absurd h1 (ne_of_lt (valuation_lt_one_of_mem_maximalIdeal V hR₂V hR₂dom hm))
  have hloc : letI := (Subalgebra.inclusion hRR).toRingHom.toAlgebra; IsLocalHom (algebraMap R R₂) := by
    letI := (Subalgebra.inclusion hRR).toRingHom.toAlgebra
    refine ⟨fun z hz => ?_⟩
    have h1 : V.valuation (z : E) = 1 := valuation_eq_one_of_isUnit_subalgebra V hR₂V hz
    have hz0 : (z : E) ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    exact IsUnit.of_mul_eq_one (⟨(z : E)⁻¹, hRdom _ z.2 h1⟩ : R) (Subtype.ext (mul_inv_cancel₀ hz0))

  let x : W → E := fun v => ((y₂ v : R₂) : E)
  have hxR : ∀ v, x v ∈ R := fun v => by simp only [x, hy]; exact (y v).2
  have hEq := eq_hensLocalPolyAtOrigin hR₂ V hac hR₂V hR₂dom htriv
  have hind₂ : AlgebraicIndependent κ₂ x := algebraicIndependent_vars_of_isHenselizationAtOrigin hR₂
  have hind : AlgebraicIndependent κ x := by
    have := algebraicIndependent_vars_of_isHenselizationAtOrigin hR
    have e : (fun v => ((y v : R) : E)) = x := _root_.funext fun v => (hy v).symm
    rwa [e] at this
  have hK1 := valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hR V hRV hRdom
  have hK1₂ := valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hR₂ V hR₂V hR₂dom
  have hx₂ := valuation_var_lt_one_of_isHenselizationAtOrigin hR₂ V hR₂V hR₂dom

  have hSR : localPolyAtOrigin κ x ≤ R := by
    rintro _ ⟨p, q, hq0, hq1, rfl⟩
    have hA : ∀ r : MvPolynomial W κ, MvPolynomial.aeval x r ∈ R := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simpa using hR.1 a a.2
      | add p q hp hq => rw [_root_.map_add]; exact R.add_mem hp hq
      | mul_X p v hp => rw [_root_.map_mul, MvPolynomial.aeval_X]; exact R.mul_mem hp (hxR v)
    rw [div_eq_mul_inv]
    exact R.mul_mem (hA p) (hRdom _ (hA q) (valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1 hx₂ hq0))

  have hS₂R₂ : IsLocalIndEtaleOver (localPolyAtOrigin κ₂ x) R₂ := by
    rw [hEq]
    exact ⟨le_henselizationAlongValuation, localIndEtale_henselizationAlongValuation (inv_mem_localPolyAtOrigin_of_valuation_eq_one V hK1₂ hx₂)⟩

  haveI := hfin
  obtain ⟨θ, hθ, hgen⟩ := exists_primitiveElement_aeval_of_charZero (IntermediateField.extendScalars hκ)
  have hθκ₂ : θ ∈ κ₂ := hθ
  have hκκ₂ : ∀ c ∈ κ, c ∈ κ₂ := fun c hc => hκ hc
  have hSS₂ : localPolyAtOrigin κ x ≤ localPolyAtOrigin κ₂ x := by
    rintro _ ⟨p, q, hq0, hq1, rfl⟩
    let ι : κ →+* κ₂ := IntermediateField.inclusion hκ
    refine ⟨p.map ι, q.map ι, ?_, ?_, ?_⟩
    · rw [MvPolynomial.constantCoeff_map]; exact (_root_.map_ne_zero_iff _ ι.injective).2 hq0
    · rw [aeval_map_intermediateFieldInclusion hκ x q]; exact hq1
    · rw [aeval_map_intermediateFieldInclusion hκ x p, aeval_map_intermediateFieldInclusion hκ x q]

  have hx : ∀ v, V.valuation (x v) < 1 := fun v => by
    have := valuation_var_lt_one_of_isHenselizationAtOrigin hR V hRV hRdom v
    simp only [x, hy]; exact this
  have hSV := localPolyAtOrigin_le_valuationSubring V hK1 hx
  haveI hSn : IsIntegrallyClosed (localPolyAtOrigin κ x) := isIntegrallyClosed_localPolyAtOrigin hind
  haveI : IsLocalRing (localPolyAtOrigin κ x) := isLocalRing_localPolyAtOrigin hind
  haveI : IsLocalRing (localPolyAtOrigin κ₂ x) := isLocalRing_localPolyAtOrigin hind₂
  have hθint : IsIntegral κ θ := by
    have := IsIntegral.of_finite κ (⟨θ, hθ⟩ : IntermediateField.extendScalars hκ)
    exact this.map (IsScalarTower.toAlgHom κ (IntermediateField.extendScalars hκ) E)
  let jS : κ →+* localPolyAtOrigin κ x :=
    { toFun := fun c => ⟨c, mem_localPolyAtOrigin_of_mem c.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  have haevS : ∀ (P : Polynomial κ) (z : E), aeval z (P.map jS) = aeval z P := by
    intro P z
    simp only [aeval_def, eval₂_map]
    congr 1
  have hκ₂P : ∀ P : Polynomial κ, aeval θ P ∈ κ₂ := by
    intro P
    rw [aeval_eq_sum_range]
    refine κ₂.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact κ₂.mul_mem (hκ (P.coeff i).2) (pow_mem hθκ₂ i)
  have hHR : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V (localPolyAtOrigin κ x) θ := by
    refine Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic hSV ((minpoly.monic hθint).map jS) ?_ ?_
    · rw [haevS]; exact minpoly.aeval κ θ
    · rw [derivative_map, haevS]
      have hsep : (minpoly κ θ).Separable := (minpoly.irreducible hθint).separable
      exact hK1₂ _ (hκ₂P _) (hsep.aeval_derivative_ne_zero (minpoly.aeval κ θ))

  have hpol : ∀ p : MvPolynomial W κ₂, ∃ P : Polynomial (localPolyAtOrigin κ x), aeval θ P = MvPolynomial.aeval x p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨Pa, hPa⟩ := hgen a a.2
      exact ⟨Pa.map jS, by rw [haevS, MvPolynomial.aeval_C]; exact hPa.symm⟩
    | add p q hp hq =>
      obtain ⟨P, hP⟩ := hp
      obtain ⟨Q, hQ⟩ := hq
      exact ⟨P + Q, by rw [_root_.map_add, _root_.map_add, hP, hQ]⟩
    | mul_X p v hp =>
      obtain ⟨P, hP⟩ := hp
      exact ⟨P * C (localPolyAtOriginVar v), by rw [_root_.map_mul, _root_.map_mul, aeval_C, hP, MvPolynomial.aeval_X]; rfl⟩
  have himg : ∀ z : E, z ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V (localPolyAtOrigin κ x) θ ↔ ∃ r : localPolyAtOrigin κ₂ x, ((localPolyAtOrigin κ₂ x).val r : E) = z := by
    intro z
    constructor
    · rintro ⟨P, Q, hQ, rfl⟩
      have hA := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset (localPolyAtOrigin κ₂ x) (fun s hs => hSS₂ hs) (mem_localPolyAtOrigin_of_mem hθκ₂)
      refine ⟨⟨_, (localPolyAtOrigin κ₂ x).mul_mem (hA P) (inv_mem_localPolyAtOrigin_of_valuation_eq_one V hK1₂ hx _ (hA Q) hQ)⟩, ?_⟩
      show aeval θ P * (aeval θ Q)⁻¹ = _
      rw [div_eq_mul_inv]
    · rintro ⟨⟨_, p, q, hq0, hq1, rfl⟩, rfl⟩
      obtain ⟨P, hP⟩ := hpol p
      obtain ⟨Q, hQ⟩ := hpol q
      refine ⟨P, Q, ?_, ?_⟩
      · rw [hQ]; exact valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1₂ hx hq0
      · show _ = _
        rw [hP, hQ]; rfl
  letI aSS : Algebra (localPolyAtOrigin κ x) (localPolyAtOrigin κ₂ x) := (Subalgebra.inclusion hSS₂).toRingHom.toAlgebra
  have hess : EssentiallyEtale (localPolyAtOrigin κ x) (localPolyAtOrigin κ₂ x) :=
    StrictHenselisationInClosure.essentiallyEtale_localizedAdjoin (localPolyAtOrigin κ x) hSV hHR ((localPolyAtOrigin κ₂ x).val.toRingHom) Subtype.val_injective (fun a => rfl) himg
  have hlocS : IsLocalHom (algebraMap (localPolyAtOrigin κ x) (localPolyAtOrigin κ₂ x)) := by
    refine ⟨fun z hz => ?_⟩
    have h1 : V.valuation (z : E) = 1 := valuation_eq_one_of_isUnit_subalgebra V (localPolyAtOrigin_le_valuationSubring V hK1₂ hx) hz
    have hz0 : (z : E) ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    exact IsUnit.of_mul_eq_one (⟨(z : E)⁻¹, inv_mem_localPolyAtOrigin_of_valuation_eq_one V hK1 hx _ z.2 h1⟩ : localPolyAtOrigin κ x)
      (Subtype.ext (mul_inv_cancel₀ hz0))
  obtain ⟨h₂, hie₂⟩ := hS₂R₂
  letI aS₂R : Algebra (localPolyAtOrigin κ₂ x) R₂ := (Subalgebra.inclusion h₂).toRingHom.toAlgebra
  letI aSR : Algebra (localPolyAtOrigin κ x) R₂ := (Subalgebra.inclusion (hSS₂.trans h₂)).toRingHom.toAlgebra
  haveI : IsScalarTower (localPolyAtOrigin κ x) (localPolyAtOrigin κ₂ x) R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hie : LocalIndEtale (localPolyAtOrigin κ x) R₂ := localIndEtale_essentiallyEtale_trans_of_isLocalHom_first hess hlocS hie₂
  haveI : IsIntegrallyClosed R := isIntegrallyClosed_of_isHenselizationAtOrigin hR
  exact IndEtale.indEtale_cancellation_isLocalIndEtaleOver hSR hRR ⟨hSS₂.trans h₂, hie⟩ hloc

end Ind

end Foliation.AllRanks.Local.Slicing
