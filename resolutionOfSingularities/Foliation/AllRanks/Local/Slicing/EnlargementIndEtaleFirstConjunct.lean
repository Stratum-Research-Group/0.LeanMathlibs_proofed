import Foliation.AllRanks.Local.Slicing.IndEtaleTransitivityHensel
import Foliation.AllRanks.Local.GradedData.HenselizationIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Polynomial Algebra

section Aux

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_of_isIntegral_of_mul_eq {R : Subalgebra k E} [IsIntegrallyClosed R] {x a b : E} (ha : a ∈ R) (hb : b ∈ R)
    (hb0 : b ≠ 0) (hxb : x * b = a) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R E) := Subtype.val_injective
  let f : FractionRing R →ₐ[R] E := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hbR : (⟨b, hb⟩ : R) ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))
  let y : FractionRing R := IsLocalization.mk' (FractionRing R) (⟨a, ha⟩ : R) ⟨⟨b, hb⟩, hbR⟩
  have hfy : f y = x := by
    have h1 := congrArg f (IsLocalization.mk'_spec (FractionRing R) (⟨a, ha⟩ : R) ⟨⟨b, hb⟩, hbR⟩)
    rw [_root_.map_mul, AlgHom.commutes, AlgHom.commutes] at h1
    have h1' : f y * b = a := h1
    have : f y * b = x * b := h1'.trans hxb.symm
    exact mul_right_cancel₀ hb0 this
  have hy : IsIntegral R y := by
    rw [← hfy] at hint
    exact (isIntegral_algHom_iff f f.toRingHom.injective).1 hint
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing R)).1 hy
  have : x = r := by rw [← hfy, ← hr, AlgHom.commutes]; rfl
  rw [this]; exact r.2

theorem isIntegrallyClosed_inf_of_inv_mem {R : Subalgebra k E} [IsIntegrallyClosed R] (M : Subalgebra k E)
    (hM : ∀ z ∈ M, z⁻¹ ∈ M) : IsIntegrallyClosed (R ⊓ M : Subalgebra k E) := by
  refine GradedData.isIntegrallyClosed_of_div_integral (R ⊓ M) fun x a b ha hb hb0 hxb hint => ?_
  have hint' : IsIntegral R x := by
    letI : Algebra (R ⊓ M : Subalgebra k E) R := (Subalgebra.inclusion (inf_le_left : R ⊓ M ≤ R)).toRingHom.toAlgebra
    haveI : IsScalarTower (R ⊓ M : Subalgebra k E) R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact hint.tower_top
  refine ⟨mem_of_isIntegral_of_mul_eq ha.1 hb.1 hb0 hxb hint', ?_⟩
  have : x = a * b⁻¹ := by rw [← hxb]; field_simp
  rw [this]; exact M.mul_mem ha.2 (hM _ hb.2)

theorem isNoetherianRing_of_isLocalIndEtaleOver {B Q : Subalgebra k E} (h : IsLocalIndEtaleOver B Q) [IsLocalRing Q] [IsNoetherianRing Q] :
    IsNoetherianRing B := by
  classical
  obtain ⟨hle, hie⟩ := h
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap B Q) := hie.1
  haveI : IsLocalRing B := RingHom.domain_isLocalRing (algebraMap B Q)
  haveI : Module.FaithfullyFlat B Q := faithfullyFlatLocalIndEtaleOverEssentiallyEtale B B Q (essentiallyEtale_refl_of_isLocalRing B) hie hie.1
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian (I.map (algebraMap B Q)) : (I.map (algebraMap B Q)).FG)
  have hsub : ∀ f ∈ F, ∃ T : Finset Q, (T : Set Q) ⊆ algebraMap B Q '' I ∧ f ∈ Ideal.span (T : Set Q) := by
    intro f hf
    have : f ∈ I.map (algebraMap B Q) := by rw [← hF]; exact Submodule.subset_span hf
    exact Submodule.mem_span_finite_of_mem_span this
  choose T hT hfT using hsub
  let Tall : Finset Q := F.attach.biUnion fun f => T f.1 f.2
  have hTall : ∀ t ∈ Tall, ∃ a ∈ I, algebraMap B Q a = t := by
    intro t ht
    obtain ⟨f, -, hft⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨a, ha, hat⟩ := hT f.1 f.2 hft
    exact ⟨a, ha, hat⟩
  choose! pre hpreI hpre using hTall
  let G : Finset B := Tall.image pre
  have hGI : Ideal.span (G : Set B) ≤ I := by
    rw [Ideal.span_le]
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    exact hpreI t ht
  have hmap : (Ideal.span (G : Set B)).map (algebraMap B Q) = I.map (algebraMap B Q) := by
    apply le_antisymm (Ideal.map_mono hGI)
    rw [← hF, Submodule.span_le]
    intro f hf
    refine (Ideal.span_le.2 ?_) (hfT f hf)
    intro t ht
    have htT : t ∈ Tall := Finset.mem_biUnion.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, ht⟩
    rw [← hpre t htT]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_image_of_mem pre htT))
  have hIeq : Ideal.span (G : Set B) = I := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Q) (Ideal.span (G : Set B)), hmap,
      Ideal.comap_map_eq_self_of_faithfullyFlat (B := Q)]
  exact ⟨G, hIeq⟩

end Aux

section P1a

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}
variable {n ρ : ℕ} {C : RationalChart D} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ} {p0 : Fin C.c}
  {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂} {eps₂ : R₂ →ₐ[k] Ω}

set_option maxHeartbeats 2000000 in

theorem chartPresentationFacts_first_enlarge (hS : SlicingHypotheses n ρ D C X al cg p0) {A1 : Subalgebra k E} (hP : ChartPresentationFacts C A1)
    (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂)) (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) :
    IsLocalIndEtaleOver ((enlargeResidueField C κ₂ R₂ hR eps₂).R ⊓ ((IntermediateField.adjoin D.K
      ({z : E | z ^ (enlargeResidueField C κ₂ R₂ hR eps₂).chartRootOrder = 1} ∪ Set.range (chartBoundary (enlargeResidueField C κ₂ R₂ hR eps₂)))).restrictScalars
        k).toSubalgebra) (enlargeResidueField C κ₂ R₂ hR eps₂).R := by
  classical
  rw [chartBoundary_enlarge_eq_chartBoundary]
  have hac : IsAlgClosed E := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity.isAlgClosed
  have hrat := hS.isOfRationalType
  have hens := hrat.1.isHenselizationAtOrigin
  have hens₂ := hrat₂.1.isHenselizationAtOrigin
  haveI : IsLocalRing C.R := isLocalRing_of_isHenselizationAtOrigin hens
  haveI : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hens₂
  haveI : IsRegularLocalRing C.R := isRegularLocalRing_of_isHenselizationAtOrigin hens
  haveI hRn : IsIntegrallyClosed C.R := isIntegrallyClosed_of_isHenselizationAtOrigin hens
  obtain ⟨⟨hκ, hfin⟩, -⟩ := coeffField_finite_and_eps_extends_of_isFiniteResidueEnlargement hE
  have hind : IsLocalIndEtaleOver C.R R₂ := (enlarge_isLocalIndEtaleOver_and_derivation_mem C κ₂ R₂ hR eps₂ hac hrat hE hrat₂).1
  obtain ⟨V, hR₂V, hR₂dom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating R₂
  have hRV : ∀ z ∈ C.R, z ∈ V := fun z hz => hR₂V z (hR hz)
  have hRdom : ∀ z ∈ C.R, V.valuation z = 1 → z⁻¹ ∈ C.R := by
    intro z hz h1
    have hz0 : z ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
    have hu2 : IsUnitIn R₂ z := ⟨hR hz, hz0, hR₂dom z (hR hz) h1⟩
    exact ((isUnitIn_iff_of_isLocalIndEtaleOver hR hind hz).1 hu2).2.2

  set M : Subalgebra k E := ((IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪
    Set.range (chartBoundary C))).restrictScalars k).toSubalgebra with hMdef
  have hMinv : ∀ z ∈ M, z⁻¹ ∈ M := fun z hz =>
    (IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C))).inv_mem hz

  have hAf := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity.K_eq_fractions
  have hAR : ∀ a : D.A, (a : E) ∈ C.R := hrat.1.A_subset_R
  let L : Subfield E := Subfield.closure (C.R : Set E)
  have hOL : ∀ z ∈ C.R, z ∈ L := fun z hz => Subfield.subset_closure hz
  have hL : ∀ z ∈ L, ∃ a ∈ C.R, ∃ b ∈ C.R, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
    have hcl : Subring.closure (C.R : Set E) = C.R.toSubring := Subring.closure_eq C.R.toSubring
    rw [hcl] at hy hw
    by_cases hw0 : w = 0
    · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
    · exact ⟨y, hy, w, hw, hw0, rfl⟩
  have hKL : ∀ a ∈ D.K, a ∈ L := by
    intro a ha
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hAf a ha
    exact L.div_mem (hOL _ (hAR ⟨p, hp⟩)) (hOL _ (hAR ⟨q, hq⟩))
  let Lk : IntermediateField D.K E :=
    { carrier := L
      mul_mem' := L.mul_mem
      one_mem' := L.one_mem
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun a => hKL _ a.2
      inv_mem' := fun z hz => L.inv_mem hz }
  obtain ⟨-, ζ, hζκ, hζ⟩ := hrat.2.2.2.2
  have hmp : 0 < C.chartRootOrder := hrat.2.1.2.1
  haveI : NeZero C.chartRootOrder := ⟨hmp.ne'⟩
  have hML : ∀ z ∈ M, z ∈ L := by
    intro z hz
    have hle : IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C)) ≤ Lk := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | ⟨b, rfl⟩)
      · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (show w ^ C.chartRootOrder = 1 from hw)
        exact hOL _ (hens.1 _ (pow_mem hζκ i))
      · exact hOL _ (C.boundary b).2
    exact hle hz

  have hS₁eq : R₂ ⊓ M = C.R ⊓ M := by
    apply le_antisymm
    · rintro z ⟨hz2, hzM⟩
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hL z (hML z hzM)
      exact ⟨div_mem_of_isLocalIndEtaleOver hind ha hb hb0 hz2, hzM⟩
    · exact inf_le_inf_right _ hR
  show IsLocalIndEtaleOver (R₂ ⊓ M) R₂
  rw [hS₁eq]
  haveI : IsIntegrallyClosed (C.R ⊓ M : Subalgebra k E) := isIntegrallyClosed_inf_of_inv_mem M hMinv
  have hP1 : IsLocalIndEtaleOver (C.R ⊓ M) C.R := hP.1
  haveI : IsNoetherianRing (C.R ⊓ M : Subalgebra k E) := isNoetherianRing_of_isLocalIndEtaleOver hP1

  haveI := hfin
  obtain ⟨θ, hθ, hgen⟩ := exists_primitiveElement_aeval_of_charZero (IntermediateField.extendScalars hκ)
  have hθκ₂ : θ ∈ κ₂ := hθ
  have hθint : IsIntegral C.κ θ := by
    have := IsIntegral.of_finite C.κ (⟨θ, hθ⟩ : IntermediateField.extendScalars hκ)
    exact this.map (IsScalarTower.toAlgHom C.κ (IntermediateField.extendScalars hκ) E)
  have hκ₂unit : ∀ c ∈ κ₂, c ≠ 0 → V.valuation c = 1 := by
    intro c hc hc0
    have hu : IsUnit (⟨c, hens₂.1 c hc⟩ : R₂) :=
      IsUnit.of_mul_eq_one (⟨c⁻¹, hens₂.1 _ (κ₂.inv_mem hc)⟩ : R₂) (Subtype.ext (mul_inv_cancel₀ hc0))
    exact valuation_eq_one_of_isUnit_subalgebra V hR₂V hu
  have hκ₂P : ∀ P : Polynomial C.κ, aeval θ P ∈ κ₂ := by
    intro P
    rw [aeval_eq_sum_range]
    refine κ₂.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact κ₂.mul_mem (hκ (P.coeff i).2) (pow_mem hθκ₂ i)
  let jR : C.κ →+* C.R := coeffFieldToSubringHom hens.1
  have haevR : ∀ (P : Polynomial C.κ) (z : E), aeval z (P.map jR) = aeval z P := by
    intro P z; simp only [aeval_def, eval₂_map]; congr 1
  have hθHR : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V C.R θ := by
    refine Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic hRV ((minpoly.monic hθint).map jR) ?_ ?_
    · rw [haevR]; exact minpoly.aeval C.κ θ
    · rw [derivative_map, haevR]
      have hsep : (minpoly C.κ θ).Separable := (minpoly.irreducible hθint).separable
      exact hκ₂unit _ (hκ₂P _) (hsep.aeval_derivative_ne_zero (minpoly.aeval C.κ θ))
  have hθV : θ ∈ V := hθHR.mem hRV
  let Q₁ : Subalgebra k E := Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V C.R θ
  have hRQ₁ : C.R ≤ Q₁ := fun z hz => Foliation.Curves.LocalToGlobal.subset_unitDenominatorSubalgebra _ θ hz
  have hQ₁V : ∀ z ∈ Q₁, z ∈ V := fun z hz => Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_mem_unitDenominatorSubalgebra hRV hθV hz
  have hQ₁dom : ∀ z ∈ Q₁, V.valuation z = 1 → z⁻¹ ∈ Q₁ := fun z hz h1 => Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra hz h1

  have hQ₁ : IsLocalIndEtaleOver (C.R ⊓ M) Q₁ :=
    isLocalIndEtaleOver_trans_of_valuation hac htriv hP1 hRn hRQ₁ hRV hRdom hQ₁V hQ₁dom
      (fun z hz => ⟨θ, Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ θ, hθHR, hz⟩)

  have hQ₁n : IsIntegrallyClosed Q₁ := by
    letI : Algebra C.R Q₁ := (Subalgebra.inclusion hRQ₁).toRingHom.toAlgebra
    have hess : EssentiallyEtale C.R Q₁ :=
      StrictHenselisationInClosure.essentiallyEtale_localizedAdjoin C.R hRV hθHR Q₁.val.toRingHom Subtype.val_injective (fun a => rfl)
        (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.2⟩)
    exact essentiallyEtaleOverNormalIsNormal C.R Q₁ hess

  have hθR₂ : θ ∈ R₂ := hens₂.1 θ hθκ₂
  have hQ₁R₂ : Q₁ ≤ R₂ := by
    rintro _ ⟨P, P', hP', rfl⟩
    have hA := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset R₂ (fun s hs => hR hs) hθR₂
    rw [div_eq_mul_inv]
    exact R₂.mul_mem (hA P) (hR₂dom _ (hA P') hP')

  have hEq := eq_hensLocalPolyAtOrigin hens₂ V hac hR₂V hR₂dom htriv
  set x₂ : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → E := fun v => (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : R₂) : E) with hx₂
  have hK1₂ := valuation_eq_one_on_coeffField_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom
  have hxv₂ := valuation_var_lt_one_of_isHenselizationAtOrigin hens₂ V hR₂V hR₂dom
  have hpolQ : ∀ p : MvPolynomial (Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) κ₂, MvPolynomial.aeval x₂ p ∈ Q₁ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨P, hP⟩ := hgen a a.2
      rw [MvPolynomial.aeval_C]
      show (a : E) ∈ Q₁
      rw [hP, aeval_eq_sum_range]
      refine Q₁.sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact Q₁.mul_mem (hRQ₁ (hens.1 _ (P.coeff i).2)) (Q₁.pow_mem (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ θ) i)
    | add p q hp hq => rw [_root_.map_add]; exact Q₁.add_mem hp hq
    | mul_X p v hp =>
      rw [_root_.map_mul, MvPolynomial.aeval_X]
      refine Q₁.mul_mem hp (hRQ₁ ?_)
      rw [hx₂]; simp only; rw [vars_enlarge C κ₂ R₂ hR eps₂ v]; exact (C.vars v).2
  have hSQ : localPolyAtOrigin κ₂ x₂ ≤ Q₁ := by
    rintro _ ⟨p, q, hq0, hq1, rfl⟩
    rw [div_eq_mul_inv]
    exact Q₁.mul_mem (hpolQ p) (Foliation.Curves.LocalToGlobal.inv_mem_unitDenominatorSubalgebra (hpolQ q) (valuation_aeval_eq_one_of_constantCoeff_ne_zero V hK1₂ hxv₂ hq0))
  have hSQ' : localPolyAtOrigin (enlargeResidueField C κ₂ R₂ hR eps₂).κ
      (fun v => (((enlargeResidueField C κ₂ R₂ hR eps₂).vars v : (enlargeResidueField C κ₂ R₂ hR eps₂).R) : E)) ≤ Q₁ := hSQ

  refine isLocalIndEtaleOver_trans_of_valuation hac htriv hQ₁ hQ₁n hQ₁R₂ hQ₁V hQ₁dom hR₂V hR₂dom ?_
  intro z hz
  have hz' := hEq.le hz
  obtain ⟨η, hη, hzη⟩ := hz'
  have hηR₂ : η ∈ R₂ := hEq.ge (locV_le_henselizationAlongValuation hη (Foliation.Curves.LocalToGlobal.self_mem_unitDenominatorSubalgebra _ η))
  refine ⟨η, hηR₂, ?_, locV_mono_base hSQ' η hzη⟩
  haveI := hQ₁n
  refine Foliation.Curves.LocalToGlobal.isIntegralWithUnitMinpolyDerivative_of_monic hQ₁V ((minpoly.monic hη.1.1).map (Subalgebra.inclusion hSQ').toRingHom) ?_ ?_
  · rw [aeval_map_subalgebraInclusion hSQ']; exact minpoly.aeval _ η
  · rw [derivative_map, aeval_map_subalgebraInclusion hSQ']; exact hη.1.2

end P1a

end Foliation.AllRanks.Local.Slicing
