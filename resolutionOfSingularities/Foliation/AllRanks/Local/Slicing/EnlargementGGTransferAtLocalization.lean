import Foliation.AllRanks.Local.Slicing.EnlargementTowerTransfer
import Foliation.Algebra.SerreRegularityCriterion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Polynomial Algebra

section Self

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isLocalIndEtaleOver_self_of_isLocalRing (S : Subalgebra k E) [IsLocalRing S] : IsLocalIndEtaleOver S S := by
  refine ⟨le_rfl, ?_⟩
  letI := (Subalgebra.inclusion (le_refl S)).toRingHom.toAlgebra
  refine ⟨⟨fun z hz => ?_⟩, PUnit.{u + 1}, fun _ => ⊤, fun _ _ => ⟨PUnit.unit, le_rfl, le_rfl⟩,
    fun z => ⟨PUnit.unit, trivial⟩,
    fun _ => ⟨⟨fun z hz => ?_⟩, ?_⟩⟩
  · have e : algebraMap S S z = z := Subtype.ext rfl
    rwa [e] at hz
  · have e : ((⊤ : Subalgebra S S).val z) = (z : S) := rfl
    rw [e] at hz
    obtain ⟨u, hu⟩ := hz
    refine ⟨⟨⟨(u : S), trivial⟩, ⟨((u⁻¹ : Sˣ) : S), trivial⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, ?_⟩
    exact Subtype.ext hu
  · have e : S ≃ₐ[S] (⊤ : Subalgebra S S) :=
      { toFun := fun z => ⟨z, trivial⟩
        invFun := fun z => z.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext rfl }
    exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv (essentiallyEtale_refl_of_isLocalRing S) e

end Self

section Coord1

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

noncomputable def chartSigmaLogCoords (C : RationalChart D) (θ : Derivation k E E) : ChartCoordIndex C → E :=
  Sum.elim (fun j => θ (C.transcendenceBasis j))
    (Sum.elim (fun i => θ (C.xPrimeE i)) (Sum.elim (fun i => θ (C.sigmaE i) / C.sigmaE i) (fun p => θ (C.uE p))))

theorem chartSigmaLogCoords_add (C : RationalChart D) (θ η : Derivation k E E) : chartSigmaLogCoords C (θ + η) = chartSigmaLogCoords C θ + chartSigmaLogCoords C η := by
  funext ξ
  rcases ξ with j | i | i | p <;> simp [chartSigmaLogCoords, add_div]

theorem chartSigmaLogCoords_smul (C : RationalChart D) (e : E) (θ : Derivation k E E) : chartSigmaLogCoords C (e • θ) = e • chartSigmaLogCoords C θ := by
  funext ξ
  rcases ξ with j | i | i | p <;> simp [chartSigmaLogCoords, mul_div_assoc]

noncomputable def chartSigmaLogCoordsLinear (C : RationalChart D) : Derivation k E E →ₗ[E] (Fin (Fintype.card (ChartCoordIndex C)) → E) where
  toFun θ := fun n => chartSigmaLogCoords C θ ((Fintype.equivFin (ChartCoordIndex C)).symm n)
  map_add' θ η := by funext n; simp [chartSigmaLogCoords_add]
  map_smul' e θ := by funext n; simp [chartSigmaLogCoords_smul]

theorem chartSigmaLogCoordsLinear_forall_iff (C : RationalChart D) (θ : Derivation k E E) (P : E → Prop) :
    (∀ n, P (chartSigmaLogCoordsLinear C θ n)) ↔ ∀ ξ, P (chartSigmaLogCoords C θ ξ) := by
  constructor
  · intro h ξ
    have := h (Fintype.equivFin (ChartCoordIndex C) ξ)
    simpa [chartSigmaLogCoordsLinear] using this
  · intro h n
    exact h _

theorem mem_sigmaLogDerivations_iff_chartSigmaLogCoords (C : RationalChart D) {S : Subalgebra k E} (htt : ∀ j, C.transcendenceBasis j ∈ S) (hxp : ∀ i, C.xPrimeE i ∈ S)
    (hsg : ∀ i, C.sigmaE i ∈ S) (hu : ∀ p, C.uE p ∈ S) (hsg0 : ∀ i, C.sigmaE i ≠ 0)
    (hcdc : ∀ Dr : Derivation k E E, (∀ j, Dr (C.transcendenceBasis j) ∈ S) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ S) →
      ∀ z ∈ S, Dr z ∈ S)
    (θ : Derivation k E E) :
    IsLogDerivationOver S (fun i => C.sigmaE i) θ ↔ ∀ ξ, chartSigmaLogCoords C θ ξ ∈ S := by
  constructor
  · rintro ⟨h1, h2⟩ ξ
    rcases ξ with j | i | i | p
    · exact h1 _ (htt j)
    · exact h1 _ (hxp i)
    · obtain ⟨w, hw, he⟩ := h2 i
      show θ (C.sigmaE i) / C.sigmaE i ∈ S
      rw [he, mul_div_cancel_left₀ _ (hsg0 i)]; exact hw
    · exact h1 _ (hu p)
  · intro h
    have hsv : ∀ i, θ (C.sigmaE i) ∈ S := fun i => by
      have := S.mul_mem (hsg i) (h (.inr (.inr (.inl i))))
      simp only [chartSigmaLogCoords, Sum.elim_inr, Sum.elim_inl] at this
      rwa [mul_div_cancel₀ _ (hsg0 i)] at this
    refine ⟨hcdc θ (fun j => h (.inl j)) (fun v => ?_), fun i => ⟨_, h (.inr (.inr (.inl i))), ?_⟩⟩
    · rcases v with i | i | p
      · exact h (.inr (.inl i))
      · exact hsv i
      · exact h (.inr (.inr (.inr p)))
    · show θ (C.sigmaE i) = C.sigmaE i * (θ (C.sigmaE i) / C.sigmaE i)
      rw [mul_div_cancel₀ _ (hsg0 i)]

theorem derivation_mapsTo_localizationAt {A : Subalgebra k E} {q : Ideal A} (hq : q.IsPrime) (θ : Derivation k E E)
    (h : ∀ z ∈ A, θ z ∈ Statement.RationalCharts.localizationAt A q) : ∀ z ∈ Statement.RationalCharts.localizationAt A q, θ z ∈ Statement.RationalCharts.localizationAt A q := by
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff A q hq z).1 hz
  have hbinv : (b : E)⁻¹ ∈ Statement.RationalCharts.localizationAt A q := (mem_localizationAt_iff A q hq _).2 ⟨1, b, hb, by simp⟩
  have hle := le_localizationAt A q hq
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact (Statement.RationalCharts.localizationAt A q).mul_mem ((Statement.RationalCharts.localizationAt A q).pow_mem hbinv 2)
    ((Statement.RationalCharts.localizationAt A q).sub_mem ((Statement.RationalCharts.localizationAt A q).mul_mem (hle b.2) (h _ a.2)) ((Statement.RationalCharts.localizationAt A q).mul_mem (hle a.2) (h _ b.2)))

end Coord1

section GGRtt

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}
variable {n ρ : ℕ} {C : RationalChart D} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ} {p0 : Fin C.c}
  {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂} {eps₂ : R₂ →ₐ[k] Ω}

set_option maxHeartbeats 2000000 in

theorem isFreeStronglyGoodAtCentreLocalization_enlarge (hS : SlicingHypotheses n ρ D C X al cg p0) (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂))
    (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) (hG : IsFreeStronglyGoodAtCentreLocalization C) : IsFreeStronglyGoodAtCentreLocalization (enlargeResidueField C κ₂ R₂ hR eps₂) := by
  classical
  have hv := hS.satisfiesConditionsWithoutDensity
  have hac : IsAlgClosed E := hv.toIsValidWithoutGoodOrDensity.isAlgClosed
  have hrat := hS.isOfRationalType
  have hens := hrat.1.isHenselizationAtOrigin
  have hens₂ := hrat₂.1.isHenselizationAtOrigin
  haveI : IsLocalRing C.R := isLocalRing_of_isHenselizationAtOrigin hens
  haveI : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hens₂
  haveI hRreg : IsRegularLocalRing C.R := isRegularLocalRing_of_isHenselizationAtOrigin hens
  haveI hRn : IsIntegrallyClosed C.R := isIntegrallyClosed_of_isHenselizationAtOrigin hens
  have htt : (RingHom.ker C.toAmbient.toRingHom).IsPrime := RingHom.ker_isPrime _
  have htt₂ : (RingHom.ker eps₂.toRingHom).IsPrime := RingHom.ker_isPrime _
  set Rt := Statement.RationalCharts.localizationAt C.R (RingHom.ker C.toAmbient.toRingHom) with hRt
  set Rt₂ := Statement.RationalCharts.localizationAt R₂ (RingHom.ker eps₂.toRingHom) with hRt₂
  haveI : IsLocalRing Rt := isLocalRing_localizationAt C.R _ htt
  haveI : IsLocalRing Rt₂ := isLocalRing_localizationAt R₂ _ htt₂
  have hloc : letI := (Subalgebra.inclusion (le_localizationAt C.R _ htt)).toRingHom.toAlgebra
      IsLocalization.AtPrime Rt (RingHom.ker C.toAmbient.toRingHom) := isLocalization_localizationAt C.R _ htt
  haveI : IsNoetherianRing Rt := by
    letI := (Subalgebra.inclusion (le_localizationAt C.R _ htt)).toRingHom.toAlgebra
    haveI := hloc
    exact IsLocalization.isNoetherianRing (RingHom.ker C.toAmbient.toRingHom).primeCompl Rt inferInstance
  haveI hRtn : IsIntegrallyClosed Rt := isIntegrallyClosed_localizationAt C.R _ htt hRn
  haveI : IsRegularLocalRing Rt := by
    letI := (Subalgebra.inclusion (le_localizationAt C.R _ htt)).toRingHom.toAlgebra
    haveI := hloc
    haveI : IsRegularRing C.R := isRegularRing_of_isRegularLocalRing C.R
    haveI hreg : IsRegularLocalRing (Localization.AtPrime (RingHom.ker C.toAmbient.toRingHom)) :=
      IsRegularRing.isRegularLocalRing_localization (RingHom.ker C.toAmbient.toRingHom)
    let e := IsLocalization.algEquiv (RingHom.ker C.toAmbient.toRingHom).primeCompl
      (Localization.AtPrime (RingHom.ker C.toAmbient.toRingHom)) Rt
    exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  haveI : IsRegularLocalRing (chartLocalizationAtCentre C) := ‹IsRegularLocalRing Rt›
  haveI : IsLocalRing (chartLocalizationAtCentre (enlargeResidueField C κ₂ R₂ hR eps₂)) := ‹IsLocalRing Rt₂›
  have hind : IsLocalIndEtaleOver Rt Rt₂ := isLocalIndEtaleOver_localizationAt_enlarge hS hE hrat₂ Rt (isLocalIndEtaleOver_self_of_isLocalRing Rt)
  have hRtRt₂ : Rt ≤ Rt₂ := hind.1
  have hRRt : C.R ≤ Rt := le_localizationAt C.R _ htt
  have hR₂Rt₂ : R₂ ≤ Rt₂ := le_localizationAt R₂ _ htt₂
  have hn := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hv
  have hsg0 : ∀ i, C.sigmaE i ≠ 0 := fun i => sg_ne_zero C hrat.2.1 hn i

  obtain ⟨h1, hF1⟩ := hrat.1.κ_fin
  have hKalg : ∀ c ∈ C.κ, IsIntegral (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) c := by
    intro c hc
    haveI := hF1
    have := IsIntegral.of_finite (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (⟨c, hc⟩ : IntermediateField.extendScalars h1)
    exact this.map (IsScalarTower.toAlgHom (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (IntermediateField.extendScalars h1) E)
  obtain ⟨h0, hF0⟩ := hrat₂.1.κ_fin
  have h2 : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ κ₂ := h0
  have hF2 : FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) (IntermediateField.extendScalars h2) :=
    hF0
  have hKalg₂ : ∀ c ∈ κ₂, IsIntegral (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) c := by
    intro c hc
    haveI := hF2
    have := IsIntegral.of_finite (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (⟨c, hc⟩ : IntermediateField.extendScalars h2)
    exact this.map (IsScalarTower.toAlgHom (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (IntermediateField.extendScalars h2) E)
  have hcdc : ∀ (J : AddSubgroup E), (∀ r ∈ C.R, ∀ z ∈ J, r * z ∈ J) → ∀ Dr : Derivation k E E,
      (∀ j, Dr (C.transcendenceBasis j) ∈ J) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ J) → ∀ z ∈ C.R, Dr z ∈ J :=
    fun J hJ Dr htt' hy => chartDerivationCriterion_of_isHenselizationAtOrigin hac hens C.transcendenceBasis h1 hKalg J hJ Dr htt' hy
  have hcdc₂ : ∀ (J : AddSubgroup E), (∀ r ∈ R₂, ∀ z ∈ J, r * z ∈ J) → ∀ Dr : Derivation k E E,
      (∀ j, Dr (C.transcendenceBasis j) ∈ J) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ J) → ∀ z ∈ R₂, Dr z ∈ J := by
    intro J hJ Dr htt' hy
    exact chartDerivationCriterion_of_isHenselizationAtOrigin hac hens₂ C.transcendenceBasis h2 hKalg₂ J hJ Dr htt' (fun v => by
      rw [vars_enlarge C κ₂ R₂ hR eps₂ v]; exact hy v)
  have hk : ∀ c ∈ C.κ, c ∈ C.R := hens.1
  have httR : ∀ j, C.transcendenceBasis j ∈ C.R := fun j => hk _ (hrat.1.transcendenceBasis_mem j)
  have hcdcRt : ∀ Dr : Derivation k E E, (∀ j, Dr (C.transcendenceBasis j) ∈ Rt) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ Rt) →
      ∀ z ∈ Rt, Dr z ∈ Rt := fun Dr ht hy =>
    derivation_mapsTo_localizationAt htt Dr (hcdc Rt.toSubring.toAddSubgroup (fun r hr z hz => Rt.mul_mem (hRRt hr) hz) Dr ht hy)
  have hcdcRt₂ : ∀ Dr : Derivation k E E, (∀ j, Dr (C.transcendenceBasis j) ∈ Rt₂) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ Rt₂) →
      ∀ z ∈ Rt₂, Dr z ∈ Rt₂ := fun Dr ht hy =>
    derivation_mapsTo_localizationAt htt₂ Dr (hcdc₂ Rt₂.toSubring.toAddSubgroup (fun r hr z hz => Rt₂.mul_mem (hR₂Rt₂ hr) hz) Dr ht hy)
  obtain ⟨sb, hsb, hGG⟩ := hG
  have hsbE : (fun i => ((sb i : Rt) : E)) = fun i => C.sigmaE i := _root_.funext hsb
  have hΛ : ∀ θ, IsLogDerivationOver Rt (fun i => ((sb i : Rt) : E)) θ ↔ ∀ n, chartSigmaLogCoordsLinear C θ n ∈ Rt := fun θ => by
    rw [hsbE]
    exact (mem_sigmaLogDerivations_iff_chartSigmaLogCoords C (S := Rt) (fun j => hRRt (httR j)) (fun i => hRRt (C.monomialParam i).2) (fun i => hRRt (C.boundaryParam i).2)
      (fun p => hRRt (C.u p).2) hsg0 hcdcRt θ).trans (chartSigmaLogCoordsLinear_forall_iff C θ (· ∈ Rt)).symm
  have hΛ' : ∀ θ, IsLogDerivationOver Rt₂ (fun i => ((sb i : Rt) : E)) θ ↔ ∀ n, chartSigmaLogCoordsLinear C θ n ∈ Rt₂ := fun θ => by
    rw [hsbE]
    exact (mem_sigmaLogDerivations_iff_chartSigmaLogCoords C (S := Rt₂) (fun j => hRtRt₂ (hRRt (httR j))) (fun i => hRtRt₂ (hRRt (C.monomialParam i).2))
      (fun i => hRtRt₂ (hRRt (C.boundaryParam i).2)) (fun p => hRtRt₂ (hRRt (C.u p).2)) hsg0 hcdcRt₂ θ).trans
      (chartSigmaLogCoordsLinear_forall_iff C θ (· ∈ Rt₂)).symm
  have hinj : ∀ θ : Derivation k E E, chartSigmaLogCoordsLinear C θ = 0 → ∀ s ∈ Rt₂, θ s = 0 := by
    intro θ h0
    have hz : ∀ ξ, chartSigmaLogCoords C θ ξ = 0 := (chartSigmaLogCoordsLinear_forall_iff C θ (· = 0)).1 (fun n => by rw [h0]; rfl)
    have hR2 := hcdc₂ ⊥ (fun r _ z hz => by rw [AddSubgroup.mem_bot] at hz ⊢; rw [hz, mul_zero]) θ
      (fun j => by rw [AddSubgroup.mem_bot]; exact hz (.inl j)) (fun v => by
        rw [AddSubgroup.mem_bot]
        rcases v with i | i | p
        · exact hz (.inr (.inl i))
        · exact derivation_eq_zero_of_div_eq_zero (hsg0 i) (hz (.inr (.inr (.inl i))))
        · exact hz (.inr (.inr (.inr p))))
    intro s hs
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff R₂ _ htt₂ s).1 hs
    have ha0 := hR2 _ a.2
    have hb0 := hR2 _ b.2
    rw [AddSubgroup.mem_bot] at ha0 hb0
    rw [Derivation.leibniz_div, ha0, hb0]
    simp
  have hAf := hv.toIsValidWithoutGoodOrDensity.K_eq_fractions
  have hAR : ∀ a : D.A, (a : E) ∈ C.R := hrat.1.A_subset_R
  have huniq : ∀ θ : Derivation k E E, (∀ s ∈ Rt, θ s = 0) → θ = 0 := by
    intro θ hθ
    apply derivation_eq_zero_of_eq_zero_on_algebraic_base D.K hv.toIsValidWithoutGoodOrDensity.isAlgebraic θ
    intro a ha
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hAf a ha
    rw [Derivation.leibniz_div, hθ _ (hRRt (hAR ⟨p, hp⟩)), hθ _ (hRRt (hAR ⟨q, hq⟩))]
    simp
  let L : Subfield E := Subfield.closure (Rt : Set E)
  have hOL : ∀ z ∈ Rt, z ∈ L := fun z hz => Subfield.subset_closure hz
  have hL : ∀ z ∈ L, ∃ a ∈ Rt, ∃ b ∈ Rt, b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
    have hcl : Subring.closure (Rt : Set E) = Rt.toSubring := Subring.closure_eq Rt.toSubring
    rw [hcl] at hy hw
    by_cases hw0 : w = 0
    · exact ⟨0, Rt.zero_mem, 1, Rt.one_mem, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
    · exact ⟨y, hy, w, hw, hw0, rfl⟩
  have hKL : ∀ a ∈ D.K, a ∈ L := by
    intro a ha
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hAf a ha
    exact L.div_mem (hOL _ (hRRt (hAR ⟨p, hp⟩))) (hOL _ (hRRt (hAR ⟨q, hq⟩)))
  have hFEL : ∀ θ : Derivation k E E, (∃ Dd ∈ D.F, ∀ a : D.K, θ (a : E) = ((Dd a : D.K) : E)) →
      ∀ n, chartSigmaLogCoordsLinear C θ n ∈ L := by
    rintro θ ⟨Dd, -, hθ⟩
    have hθK : ∀ a ∈ D.K, θ a ∈ L := fun a ha => by rw [hθ ⟨a, ha⟩]; exact hKL _ (Dd ⟨a, ha⟩).2
    have hval : ∀ z ∈ C.R, θ z ∈ L := fun z hz =>
      derivation_mem_subfield_of_isIntegral D.K L hKL θ hθK (hOL z (hRRt hz)) (hv.toIsValidWithoutGoodOrDensity.isAlgebraic.isAlgebraic z).isIntegral
    refine (chartSigmaLogCoordsLinear_forall_iff C θ (· ∈ L)).2 fun ξ => ?_
    rcases ξ with j | i | i | p
    · exact hval _ (httR j)
    · exact hval _ (C.monomialParam i).2
    · exact L.div_mem (hval _ (C.boundaryParam i).2) (hOL _ (hRRt (C.boundaryParam i).2))
    · exact hval _ (C.u p).2
  have hbr := lie_mem_extendedFoliation_of_isAlgebraic D.K hv.toIsValidWithoutGoodOrDensity.isAlgebraic D.F hv.toIsValidWithoutGoodOrDensity.F_lie_closed
  let sb₂ : Fin D.numBoundary → Rt₂ := fun i => ⟨C.sigmaE i, hR₂Rt₂ (hR (C.boundaryParam i).2)⟩
  refine ⟨sb₂, fun i => rfl, ?_⟩
  exact gg_of_isLocalIndEtaleOver_coordinates (x := sb) (x' := sb₂) (fun i => (hsb i).symm) (chartSigmaLogCoordsLinear C) hRtRt₂ hind hΛ hΛ' hinj huniq L hOL hL
    hFEL hbr hGG

end GGRtt

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

theorem hypotheses_transfer_to_enlarge (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : SliceHypothesesTransferToEnlargement k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hS hP κ₂ R₂ hR eps₂ hE hrat₂
  have h1 := chartPresentationFacts_first_enlarge hS hP hE hrat₂
  obtain ⟨hP₂, hO1⟩ := chartPresentationFacts_enlarge hS hP hE hrat₂ h1
  exact ⟨slicingHypotheses_enlarge hS hE hrat₂, hP₂, hO1, isTowerChart_enlarge hS hE hrat₂, isFreeStronglyGoodAtCentreLocalization_enlarge hS hE hrat₂⟩

end Foliation.AllRanks.Local.Slicing
