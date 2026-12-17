import Foliation.AllRanks.Local.Slicing.EnlargementDerivationChartLayer

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing

section Coord

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

abbrev ChartCoordIndex (C : RationalChart D) : Type := Fin C.d ⊕ (Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c)

noncomputable def chartLogCoords (C : RationalChart D) (θ : Derivation k E E) : ChartCoordIndex C → E :=
  Sum.elim (fun j => θ (C.transcendenceBasis j))
    (Sum.elim (fun i => θ (C.xPrimeE i) / C.xPrimeE i) (Sum.elim (fun i => θ (C.sigmaE i) / C.sigmaE i) (fun p => θ (C.uE p))))

theorem chartLogCoords_add (C : RationalChart D) (θ η : Derivation k E E) : chartLogCoords C (θ + η) = chartLogCoords C θ + chartLogCoords C η := by
  funext ξ
  rcases ξ with j | i | i | p <;> simp [chartLogCoords, add_div]

theorem chartLogCoords_smul (C : RationalChart D) (e : E) (θ : Derivation k E E) : chartLogCoords C (e • θ) = e • chartLogCoords C θ := by
  funext ξ
  rcases ξ with j | i | i | p <;> simp [chartLogCoords, mul_div_assoc]

noncomputable def chartLogCoordsLinear (C : RationalChart D) : Derivation k E E →ₗ[E] (Fin (Fintype.card (ChartCoordIndex C)) → E) where
  toFun θ := fun n => chartLogCoords C θ ((Fintype.equivFin (ChartCoordIndex C)).symm n)
  map_add' θ η := by funext n; simp [chartLogCoords_add]
  map_smul' e θ := by funext n; simp [chartLogCoords_smul]

theorem chartLogCoordsLinear_forall_iff (C : RationalChart D) (θ : Derivation k E E) (P : E → Prop) :
    (∀ n, P (chartLogCoordsLinear C θ n)) ↔ ∀ ξ, P (chartLogCoords C θ ξ) := by
  constructor
  · intro h ξ
    have := h (Fintype.equivFin (ChartCoordIndex C) ξ)
    simpa [chartLogCoordsLinear] using this
  · intro h n
    exact h _

theorem mem_logDerivations_iff_chartLogCoords (C : RationalChart D) {S : Subalgebra k E} (htt : ∀ j, C.transcendenceBasis j ∈ S) (hxp : ∀ i, C.xPrimeE i ∈ S)
    (hsg : ∀ i, C.sigmaE i ∈ S) (hu : ∀ p, C.uE p ∈ S) (hxp0 : ∀ i, C.xPrimeE i ≠ 0) (hsg0 : ∀ i, C.sigmaE i ≠ 0)
    (hcdc : ∀ (J : AddSubgroup E), (∀ r ∈ S, ∀ z ∈ J, r * z ∈ J) → ∀ Dr : Derivation k E E,
      (∀ j, Dr (C.transcendenceBasis j) ∈ J) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ J) → ∀ z ∈ S, Dr z ∈ J)
    (θ : Derivation k E E) :
    IsLogDerivationOver S (fun i => ((C.boundary i : C.R) : E)) θ ↔ ∀ ξ, chartLogCoords C θ ξ ∈ S := by
  constructor
  · rintro ⟨h1, h2⟩ ξ
    rcases ξ with j | i | i | p
    · exact h1 _ (htt j)
    · obtain ⟨w, hw, he⟩ := h2 (.inl i)
      show θ (C.xPrimeE i) / C.xPrimeE i ∈ S
      have he' : θ (C.xPrimeE i) = C.xPrimeE i * w := he
      rw [he', mul_div_cancel_left₀ _ (hxp0 i)]; exact hw
    · obtain ⟨w, hw, he⟩ := h2 (.inr i)
      show θ (C.sigmaE i) / C.sigmaE i ∈ S
      have he' : θ (C.sigmaE i) = C.sigmaE i * w := he
      rw [he', mul_div_cancel_left₀ _ (hsg0 i)]; exact hw
    · exact h1 _ (hu p)
  · intro h
    have hxv : ∀ i, θ (C.xPrimeE i) ∈ S := fun i => by
      have := S.mul_mem (hxp i) (h (.inr (.inl i)))
      simp only [chartLogCoords, Sum.elim_inr, Sum.elim_inl] at this
      rwa [mul_div_cancel₀ _ (hxp0 i)] at this
    have hsv : ∀ i, θ (C.sigmaE i) ∈ S := fun i => by
      have := S.mul_mem (hsg i) (h (.inr (.inr (.inl i))))
      simp only [chartLogCoords, Sum.elim_inr, Sum.elim_inl] at this
      rwa [mul_div_cancel₀ _ (hsg0 i)] at this
    refine ⟨fun s hs => hcdc S.toSubring.toAddSubgroup (fun r hr z hz => S.mul_mem hr hz) θ
      (fun j => h (.inl j)) (fun v => ?_) s hs, fun b => ?_⟩
    · rcases v with i | i | p
      · exact hxv i
      · exact hsv i
      · exact h (.inr (.inr (.inr p)))
    · rcases b with i | i
      · refine ⟨_, h (.inr (.inl i)), ?_⟩
        show θ (C.xPrimeE i) = C.xPrimeE i * (θ (C.xPrimeE i) / C.xPrimeE i)
        rw [mul_div_cancel₀ _ (hxp0 i)]
      · refine ⟨_, h (.inr (.inr (.inl i))), ?_⟩
        show θ (C.sigmaE i) = C.sigmaE i * (θ (C.sigmaE i) / C.sigmaE i)
        rw [mul_div_cancel₀ _ (hsg0 i)]

theorem derivation_eq_zero_of_div_eq_zero {θ : Derivation k E E} {z : E} (hz : z ≠ 0) (h : θ z / z = 0) : θ z = 0 := by
  rcases div_eq_zero_iff.1 h with h | h
  · exact h
  · exact absurd h hz

theorem enlarge_isFreeStronglyGood_of_isFreeStronglyGood {n ρ : ℕ} (hv : D.IsValidWithoutDensity n ρ) (C : RationalChart D) (hrat : C.IsOfRationalType)
    {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂} {eps₂ : R₂ →ₐ[k] Ω}
    (hE : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂)) (hrat₂ : (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType) (hGG : C.IsFreeStronglyGood) :
    (enlargeResidueField C κ₂ R₂ hR eps₂).IsFreeStronglyGood := by
  have hac : IsAlgClosed E := hv.toIsValidWithoutGoodOrDensity.isAlgClosed
  have hb := enlarge_isLocalIndEtaleOver_and_derivation_mem C κ₂ R₂ hR eps₂ hac hrat hE hrat₂
  have hens := hrat.1.isHenselizationAtOrigin
  have hens₂ := hrat₂.1.isHenselizationAtOrigin
  haveI : IsRegularLocalRing C.R := isRegularLocalRing_of_isHenselizationAtOrigin hens
  haveI : IsLocalRing R₂ := isLocalRing_of_isHenselizationAtOrigin hens₂
  haveI : IsLocalRing (enlargeResidueField C κ₂ R₂ hR eps₂).R := isLocalRing_of_isHenselizationAtOrigin hens₂
  have hn := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hv
  have hxp0 : ∀ i, C.xPrimeE i ≠ 0 := fun i => xp_ne_zero C hrat.2.1 i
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
    fun J hJ Dr htt hy => chartDerivationCriterion_of_isHenselizationAtOrigin hac hens C.transcendenceBasis h1 hKalg J hJ Dr htt hy
  have hcdc₂ : ∀ (J : AddSubgroup E), (∀ r ∈ R₂, ∀ z ∈ J, r * z ∈ J) → ∀ Dr : Derivation k E E,
      (∀ j, Dr (C.transcendenceBasis j) ∈ J) → (∀ v, Dr ((C.vars v : C.R) : E) ∈ J) → ∀ z ∈ R₂, Dr z ∈ J := by
    intro J hJ Dr htt hy
    exact chartDerivationCriterion_of_isHenselizationAtOrigin hac hens₂ C.transcendenceBasis h2 hKalg₂ J hJ Dr htt (fun v => by
      rw [vars_enlarge C κ₂ R₂ hR eps₂ v]; exact hy v)
  have hk : ∀ c ∈ C.κ, c ∈ C.R := hens.1
  have htt : ∀ j, C.transcendenceBasis j ∈ C.R := fun j => hk _ (hrat.1.transcendenceBasis_mem j)
  have hΛ : ∀ θ, IsLogDerivationOver C.R (fun i => ((C.boundary i : C.R) : E)) θ ↔ ∀ n, chartLogCoordsLinear C θ n ∈ C.R := fun θ =>
    (mem_logDerivations_iff_chartLogCoords C htt (fun i => (C.monomialParam i).2) (fun i => (C.boundaryParam i).2) (fun p => (C.u p).2) hxp0 hsg0 hcdc θ).trans
      (chartLogCoordsLinear_forall_iff C θ (· ∈ C.R)).symm
  have hΛ' : ∀ θ, IsLogDerivationOver R₂ (fun i => ((C.boundary i : C.R) : E)) θ ↔ ∀ n, chartLogCoordsLinear C θ n ∈ R₂ := fun θ =>
    (mem_logDerivations_iff_chartLogCoords C (S := R₂) (fun j => hR (htt j)) (fun i => hR (C.monomialParam i).2) (fun i => hR (C.boundaryParam i).2)
      (fun p => hR (C.u p).2) hxp0 hsg0 hcdc₂ θ).trans (chartLogCoordsLinear_forall_iff C θ (· ∈ R₂)).symm
  have hinj : ∀ θ : Derivation k E E, chartLogCoordsLinear C θ = 0 → ∀ s ∈ R₂, θ s = 0 := by
    intro θ h0
    have hz : ∀ ξ, chartLogCoords C θ ξ = 0 := (chartLogCoordsLinear_forall_iff C θ (· = 0)).1 (fun n => by rw [h0]; rfl)
    have := hcdc₂ ⊥ (fun r _ z hz => by rw [AddSubgroup.mem_bot] at hz ⊢; rw [hz, mul_zero]) θ
      (fun j => by rw [AddSubgroup.mem_bot]; exact hz (.inl j)) (fun v => by
        rw [AddSubgroup.mem_bot]
        rcases v with i | i | p
        · exact derivation_eq_zero_of_div_eq_zero (hxp0 i) (hz (.inr (.inl i)))
        · exact derivation_eq_zero_of_div_eq_zero (hsg0 i) (hz (.inr (.inr (.inl i))))
        · exact hz (.inr (.inr (.inr p))))
    intro s hs
    have := this s hs
    rwa [AddSubgroup.mem_bot] at this
  have hAf := hv.toIsValidWithoutGoodOrDensity.K_eq_fractions
  have hAR : ∀ a : D.A, (a : E) ∈ C.R := hrat.1.A_subset_R
  have huniq : ∀ θ : Derivation k E E, (∀ s ∈ C.R, θ s = 0) → θ = 0 := by
    intro θ hθ
    apply derivation_eq_zero_of_eq_zero_on_algebraic_base D.K hv.toIsValidWithoutGoodOrDensity.isAlgebraic θ
    intro a ha
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hAf a ha
    rw [Derivation.leibniz_div, hθ _ (hAR ⟨p, hp⟩), hθ _ (hAR ⟨q, hq⟩)]
    simp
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
  have hFEL : ∀ θ : Derivation k E E, (∃ Dd ∈ D.F, ∀ a : D.K, θ (a : E) = ((Dd a : D.K) : E)) →
      ∀ n, chartLogCoordsLinear C θ n ∈ L := by
    rintro θ ⟨Dd, -, hθ⟩
    have hθK : ∀ a ∈ D.K, θ a ∈ L := fun a ha => by rw [hθ ⟨a, ha⟩]; exact hKL _ (Dd ⟨a, ha⟩).2
    have hval : ∀ z ∈ C.R, θ z ∈ L := fun z hz =>
      derivation_mem_subfield_of_isIntegral D.K L hKL θ hθK (hOL z hz) (hv.toIsValidWithoutGoodOrDensity.isAlgebraic.isAlgebraic z).isIntegral
    refine (chartLogCoordsLinear_forall_iff C θ (· ∈ L)).2 fun ξ => ?_
    rcases ξ with j | i | i | p
    · exact hval _ (htt j)
    · exact L.div_mem (hval _ (C.monomialParam i).2) (hOL _ (C.monomialParam i).2)
    · exact L.div_mem (hval _ (C.boundaryParam i).2) (hOL _ (C.boundaryParam i).2)
    · exact hval _ (C.u p).2
  have hbr := lie_mem_extendedFoliation_of_isAlgebraic D.K hv.toIsValidWithoutGoodOrDensity.isAlgebraic D.F hv.toIsValidWithoutGoodOrDensity.F_lie_closed
  exact gg_of_isLocalIndEtaleOver_coordinates (x := C.boundary) (x' := (enlargeResidueField C κ₂ R₂ hR eps₂).boundary) (fun i => by rcases i with i | i <;> rfl)
    (chartLogCoordsLinear C) hR hb.1 hΛ hΛ' hinj huniq L hOL hL hFEL hbr hGG

end Coord

end Foliation.AllRanks.Local.Slicing
