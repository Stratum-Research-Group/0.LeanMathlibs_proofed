import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.HomogeneousSingularLocusIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalizationQuotientEquiv
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing MvPolynomial

universe u

section

variable {P : Type u} [CommRing P] (I : Ideal P) (d : P)
variable (Q : Ideal (Localization.Away (Ideal.Quotient.mk I d))) [hQ : Q.IsPrime]

theorem exists_localizationAtPrime_awayQuotient_equiv_quotient :
    ∃ Φ : Localization.AtPrime Q ≃+*
      Localization.AtPrime (Q.comap (toAwayQuotient I d)) ⧸ I.map (algebraMap P (Localization.AtPrime (Q.comap (toAwayQuotient I d)))),
      ∀ a : P, Φ (algebraMap _ (Localization.AtPrime Q) (toAwayQuotient I d a)) =
        Ideal.Quotient.mk _ (algebraMap P (Localization.AtPrime (Q.comap (toAwayQuotient I d))) a) := by
  classical
  set 𝔓 := Q.comap (toAwayQuotient I d) with h𝔓
  set L := Localization.AtPrime 𝔓
  set J := I.map (algebraMap P L)
  set T := L ⧸ J
  set S := Localization.Away (Ideal.Quotient.mk I d)
  have hdS : IsUnit (toAwayQuotient I d d) := IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I d)
  have hd𝔓 : d ∉ 𝔓 := fun h => hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h hdS)
  have hunit𝔓 : ∀ a : P, a ∉ 𝔓 → IsUnit (algebraMap P L a) := fun a ha =>
    IsLocalization.map_units L (⟨a, ha⟩ : 𝔓.primeCompl)
  let g0 : P →+* T := (Ideal.Quotient.mk J).comp (algebraMap P L)
  have hg0 : ∀ a, g0 a = Ideal.Quotient.mk J (algebraMap P L a) := fun _ => rfl
  have hg0I : I ≤ RingHom.ker g0 := fun a ha => by
    rw [RingHom.mem_ker, hg0, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let g1 : P ⧸ I →+* T := Ideal.Quotient.lift I g0 hg0I
  have hg1 : ∀ a, g1 (Ideal.Quotient.mk I a) = g0 a := fun a => Ideal.Quotient.lift_mk _ _ _
  have hg1d : IsUnit (g1 (Ideal.Quotient.mk I d)) := by
    rw [hg1, hg0]; exact (hunit𝔓 d hd𝔓).map (Ideal.Quotient.mk J)
  let g2 : S →+* T := IsLocalization.Away.lift (Ideal.Quotient.mk I d) hg1d
  have hg2' : ∀ z, g2 (algebraMap (P ⧸ I) S z) = g1 z := fun z => IsLocalization.Away.lift_eq _ _ _
  have hg2 : ∀ a : P, g2 (toAwayQuotient I d a) = g0 a := fun a => by
    have e : toAwayQuotient I d a = algebraMap (P ⧸ I) S (Ideal.Quotient.mk I a) := rfl
    rw [e, hg2', hg1]
  have hmk : ∀ s : Submonoid.powers (Ideal.Quotient.mk I d), IsUnit (IsLocalization.mk' S (1 : P ⧸ I) s) := fun s =>
    IsUnit.of_mul_eq_one (algebraMap (P ⧸ I) S (s : P ⧸ I)) (by rw [IsLocalization.mk'_spec, map_one])
  have hg2u : ∀ z : Q.primeCompl, IsUnit (g2 z) := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk I d)) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    dsimp only at hz ⊢
    have e1 : IsLocalization.mk' S (Ideal.Quotient.mk I a) s = toAwayQuotient I d a * IsLocalization.mk' S (1 : P ⧸ I) s := by
      rw [IsLocalization.mk'_eq_mul_mk'_one]; rfl
    have ha : a ∉ 𝔓 := by
      intro ha
      apply hz
      rw [e1]
      exact Ideal.mul_mem_right _ _ ha
    rw [e1, map_mul, hg2, hg0]
    exact ((hunit𝔓 a ha).map (Ideal.Quotient.mk J)).mul ((hmk s).map g2)
  let g3 : Localization.AtPrime Q →+* T := IsLocalization.lift (M := Q.primeCompl) hg2u
  have hg3 : ∀ z, g3 (algebraMap S (Localization.AtPrime Q) z) = g2 z := fun z => IsLocalization.lift_eq _ _
  let h0 : P →+* Localization.AtPrime Q := (algebraMap S (Localization.AtPrime Q)).comp (toAwayQuotient I d)
  have hh0 : ∀ a, h0 a = algebraMap S (Localization.AtPrime Q) (toAwayQuotient I d a) := fun _ => rfl
  have hh0u : ∀ s : 𝔓.primeCompl, IsUnit (h0 s) := fun s => by
    rw [hh0]; exact IsLocalization.map_units (Localization.AtPrime Q) (⟨toAwayQuotient I d s, s.2⟩ : Q.primeCompl)
  let h1 : L →+* Localization.AtPrime Q := IsLocalization.lift (M := 𝔓.primeCompl) hh0u
  have hh1 : ∀ a, h1 (algebraMap P L a) = h0 a := fun a => IsLocalization.lift_eq _ _
  have hh1I : J ≤ RingHom.ker h1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, hh1, hh0]
    have : toAwayQuotient I d a = 0 := by
      show algebraMap (P ⧸ I) S (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    rw [this, map_zero]
  let h2 : T →+* Localization.AtPrime Q := Ideal.Quotient.lift J h1 hh1I
  have hh2 : ∀ x, h2 (Ideal.Quotient.mk J x) = h1 x := fun x => Ideal.Quotient.lift_mk _ _ _
  have e1 : g3.comp h2 = RingHom.id T := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext 𝔓.primeCompl
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hh2, hh1, hh0, hg3, hg2, hg0]
    rfl
  have e2 : h2.comp g3 = RingHom.id (Localization.AtPrime Q) := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I d))
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hg3, hg2', hg1, hg0, hh2, hh1, hh0]
    rfl
  let Φ : Localization.AtPrime Q ≃+* T := RingEquiv.ofRingHom g3 h2 e1 e2
  have hΦ : ∀ z, Φ z = g3 z := fun _ => rfl
  exact ⟨Φ, fun a => by rw [hΦ, hg3, hg2, hg0]⟩

end

section

variable {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Surjective g) (Q : Ideal S)
  [hQ : Q.IsPrime]

include hg in
theorem exists_localizationAtPrime_equiv_quotient_ker_map :
    ∃ Φ : Localization.AtPrime Q ≃+*
      Localization.AtPrime (Q.comap g) ⧸ (RingHom.ker g).map (algebraMap R (Localization.AtPrime (Q.comap g))),
      ∀ a : R, Φ (algebraMap S (Localization.AtPrime Q) (g a)) =
        Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime (Q.comap g)) a) := by
  classical
  set 𝔓 := Q.comap g
  set L := Localization.AtPrime 𝔓
  set J := (RingHom.ker g).map (algebraMap R L)
  set T := L ⧸ J
  have hunit𝔓 : ∀ a : R, a ∉ 𝔓 → IsUnit (algebraMap R L a) := fun a ha =>
    IsLocalization.map_units L (⟨a, ha⟩ : 𝔓.primeCompl)
  let g0 : R →+* T := (Ideal.Quotient.mk J).comp (algebraMap R L)
  have hg0 : ∀ a, g0 a = Ideal.Quotient.mk J (algebraMap R L a) := fun _ => rfl
  have hg0I : RingHom.ker g ≤ RingHom.ker g0 := fun a ha => by
    rw [RingHom.mem_ker, hg0, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let g1 : S →+* T := RingHom.liftOfSurjective g hg ⟨g0, hg0I⟩
  have hg1 : ∀ a, g1 (g a) = g0 a := fun a => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hg1u : ∀ z : Q.primeCompl, IsUnit (g1 z) := by
    rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := hg z
    have ha : a ∉ 𝔓 := hz
    show IsUnit (g1 (g a))
    rw [hg1, hg0]; exact (hunit𝔓 a ha).map _
  let g3 : Localization.AtPrime Q →+* T := IsLocalization.lift (M := Q.primeCompl) hg1u
  have hg3 : ∀ z, g3 (algebraMap S (Localization.AtPrime Q) z) = g1 z := fun z => IsLocalization.lift_eq _ _
  let h0 : R →+* Localization.AtPrime Q := (algebraMap S (Localization.AtPrime Q)).comp g
  have hh0u : ∀ s : 𝔓.primeCompl, IsUnit (h0 s) := fun s =>
    IsLocalization.map_units (Localization.AtPrime Q) (⟨g s, s.2⟩ : Q.primeCompl)
  let h1 : L →+* Localization.AtPrime Q := IsLocalization.lift (M := 𝔓.primeCompl) hh0u
  have hh1 : ∀ a, h1 (algebraMap R L a) = h0 a := fun a => IsLocalization.lift_eq _ _
  have hh1I : J ≤ RingHom.ker h1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, hh1]
    show algebraMap S _ (g a) = 0
    rw [RingHom.mem_ker.1 ha, map_zero]
  let h2 : T →+* Localization.AtPrime Q := Ideal.Quotient.lift J h1 hh1I
  have hh2 : ∀ x, h2 (Ideal.Quotient.mk J x) = h1 x := fun x => Ideal.Quotient.lift_mk _ _ _
  have e1 : g3.comp h2 = RingHom.id T := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext 𝔓.primeCompl
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hh2, hh1]
    have : h0 a = algebraMap S _ (g a) := rfl
    rw [this, hg3, hg1, hg0]
    rfl
  have e2 : h2.comp g3 = RingHom.id (Localization.AtPrime Q) := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    refine RingHom.ext fun z => ?_
    obtain ⟨a, rfl⟩ := hg z
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hg3, hg1, hg0, hh2, hh1]
    rfl
  let Φ : Localization.AtPrime Q ≃+* T := RingEquiv.ofRingHom g3 h2 e1 e2
  have hΦ : ∀ z, Φ z = g3 z := fun _ => rfl
  exact ⟨Φ, fun a => by rw [hΦ, hg3, hg1, hg0]⟩

include hg in
theorem exists_localizationAtPrime_equiv_of_ker_map_eq_bot
    (hbot : (RingHom.ker g).map (algebraMap R (Localization.AtPrime (Q.comap g))) = ⊥) :
    ∃ Φ : Localization.AtPrime Q ≃+* Localization.AtPrime (Q.comap g),
      ∀ a : R, Φ (algebraMap S (Localization.AtPrime Q) (g a)) = algebraMap R (Localization.AtPrime (Q.comap g)) a := by
  obtain ⟨E1, hE1⟩ := exists_localizationAtPrime_equiv_quotient_ker_map g hg Q
  refine ⟨E1.trans ((Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot _)), fun a => ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hE1, Ideal.quotEquivOfEq_mk, RingEquiv.quotientBot_mk]

end

theorem isPartRegularSystemOfParameters_map_ringEquiv {R R' : Type*} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (e : R ≃+* R')
    {s : ℕ} (a : Fin s → R) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters a) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun i => e (a i)) := by
  have hmax : ∀ x : R, e x ∈ maximalIdeal R' ↔ x ∈ maximalIdeal R := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_map_iff]
  have hsq : ∀ x : R, e x ∈ maximalIdeal R' ^ 2 → x ∈ maximalIdeal R ^ 2 := fun x hx => by
    have hle : (maximalIdeal R').map (e.symm : R' →+* R) ≤ maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap]
      rw [← hmax]
      simpa using hz
    have hle2 : (maximalIdeal R' ^ 2).map (e.symm : R' →+* R) ≤ maximalIdeal R ^ 2 := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hle 2
    have := hle2 (Ideal.mem_map_of_mem (e.symm : R' →+* R) hx)
    simpa using this
  refine ⟨fun i => (hmax _).2 (h.1 i), fun c hc i => ?_⟩
  have hc' : e (∑ j, e.symm (c j) * a j) ∈ maximalIdeal R' ^ 2 := by
    simpa [map_sum, map_mul] using hc
  have := h.2 (fun j => e.symm (c j)) (hsq _ hc') i
  have h2 := (hmax (e.symm (c i))).2 this
  simpa using h2

theorem decompose_map_eq_weightedHomogeneousComponent {σ R D ι κ' : Type*} [CommSemiring R] [CommRing D] [CommSemiring κ'] [Algebra κ' D]
    [AddCommMonoid ι] [DecidableEq ι] (𝒟 : ι → Submodule κ' D) [GradedAlgebra 𝒟] (w : σ → ι)
    (θ : MvPolynomial σ R →+ D) (hθ : ∀ (e : ι) (y : MvPolynomial σ R), IsWeightedHomogeneous w y e → θ y ∈ 𝒟 e)
    (y : MvPolynomial σ R) (l : ι) :
    (DirectSum.decompose 𝒟 (θ y) l : D) = θ (weightedHomogeneousComponent w l y) := by
  classical
  have hfin : (Function.support fun d => weightedHomogeneousComponent w d y).Finite :=
    weightedHomogeneousComponent_finsupp y
  have hsum : y = ∑ d ∈ insert l hfin.toFinset, weightedHomogeneousComponent w d y := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent (w := w) y]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Set.mem_insert_of_mem _ hd
  conv_lhs => rw [hsum, map_sum, DirectSum.decompose_sum]
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single l]
  · exact DirectSum.decompose_of_mem_same 𝒟 (hθ _ _ (weightedHomogeneousComponent_isWeightedHomogeneous l y))
  · intro d _ hd
    exact DirectSum.decompose_of_mem_ne 𝒟 (hθ _ _ (weightedHomogeneousComponent_isWeightedHomogeneous d y)) hd
  · intro hl; exact absurd (Finset.mem_insert_self _ _) hl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
