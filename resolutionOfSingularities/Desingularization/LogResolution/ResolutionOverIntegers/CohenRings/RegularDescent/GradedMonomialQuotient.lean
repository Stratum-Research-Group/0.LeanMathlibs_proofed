import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.Coaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousIdealColon
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedMonomialKernel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAtPrimeMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAwayQuotientEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.SMulRegularLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionSpanMap
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousLocalTilt
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction MvPolynomial AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {κ : Type u} [Field κ] {σ : Type} [Finite σ] {M : Type} [AddCommGroup M] [DecidableEq M] (w : σ → M)

set_option maxHeartbeats 800000 in
theorem exists_isWeightedHomogeneous_ker_generators {C : Type u} [CommRing C] [Algebra κ C] (ρ : C →+* AddMonoidAlgebra C M) (ψ : MvPolynomial σ κ →ₐ[κ] C)
    (hψ : Function.Surjective ψ) (he : (mapCoeffRingHom ψ.toRingHom).comp (weightCoaction w) = ρ.comp ψ.toRingHom)
    {O : Type u} [CommRing O] [IsRegularLocalRing O] {r : ℕ} (x : Fin r → O) (hxm : spanRange x = maximalIdeal O)
    (hdim : ringKrullDim O = r) (α : Fin r → ℕ) (hα : ∃ i, α i ≠ 0) (yO : O) (hyO : yO = ∏ i, x i ^ α i)
    [Algebra κ (O ⧸ Ideal.span {yO})] [IsLocalRing (O ⧸ Ideal.span {yO})] (CM : C →ₐ[κ] O ⧸ Ideal.span {yO})
    (hloc : ∀ m, ∃ a b, IsUnit (CM b) ∧ m * CM b = CM a) (hk : ∀ c, CM c = 0 → ∃ v, IsUnit (CM v) ∧ v * c = 0)
    (ιX : Fin r → σ) (hιX : Function.Injective ιX) (hX : ∀ i, CM (ψ (X (ιX i))) = Ideal.Quotient.mk _ (x i)) :
    ∃ (k : ℕ) (f : Fin k → MvPolynomial σ κ) (s : MvPolynomial σ κ) (ls : M),
      (∀ j, ∃ l, IsWeightedHomogeneous w (f j) l) ∧ (∀ j, ψ (f j) = 0) ∧ IsWeightedHomogeneous w s ls ∧
      IsUnit (CM (ψ s)) ∧ (∀ G, ψ G = 0 → s * G ∈ spanRange f ⊔ Ideal.span {∏ i, X (ιX i) ^ α i}) ∧
      ∀ G, G * ∏ i, X (ιX i) ^ α i ∈ spanRange f → s * G ∈ spanRange f := by
  classical
  set z : Ideal (MvPolynomial σ κ) := (maximalIdeal _).comap (CM.comp ψ).toRingHom with hz
  have hzu : ∀ G, G ∉ z ↔ IsUnit (CM (ψ G)) := fun G => by simp [hz, Ideal.mem_comap]
  let π : Localization.AtPrime z →ₐ[κ] O ⧸ Ideal.span {yO} :=
    IsLocalization.liftAlgHom (M := z.primeCompl) (f := CM.comp ψ) fun y => (hzu y.1).1 y.2
  have hπ : ∀ G, π (algebraMap _ _ G) = CM (ψ G) := fun G => IsLocalization.lift_eq _ G
  have hπs : Function.Surjective π := fun m => by
    obtain ⟨a, b, hb, hab⟩ := hloc m
    obtain ⟨a, rfl⟩ := hψ a
    obtain ⟨b, rfl⟩ := hψ b
    have hb' : b ∈ z.primeCompl := (hzu b).2 hb
    refine ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, hb.mul_right_cancel ?_⟩
    have := congrArg π (IsLocalization.mk'_spec (Localization.AtPrime z) a ⟨b, hb'⟩)
    rw [map_mul, hπ, hπ] at this
    exact this.trans hab.symm
  have hJ := isHomogeneous_ker_of_comp_eq w he
  obtain ⟨K, S, hSh, hS⟩ := exists_isWeightedHomogeneous_eq_spanRange w hJ
  have hker : RingHom.ker π.toRingHom = spanRange fun i => algebraMap _ (Localization.AtPrime z) (S i) := by
    rw [← map_spanRange, ← hS]
    refine le_antisymm (fun c hc => ?_) (Ideal.map_le_iff_le_comap.2 fun G hG => ?_)
    · obtain ⟨⟨G, t⟩, rfl⟩ := IsLocalization.mk'_surjective z.primeCompl c
      have h0 : CM (ψ G) = 0 := by
        rw [← hπ, ← IsLocalization.mk'_spec _ G t, map_mul, show π _ = 0 from hc, zero_mul]
      obtain ⟨v, hv, hv0⟩ := hk _ h0
      obtain ⟨v, rfl⟩ := hψ v
      rw [IsLocalization.mk'_mem_iff, ← Ideal.unit_mul_mem_iff_mem _
        (IsLocalization.map_units _ (⟨v, (hzu v).2 hv⟩ : z.primeCompl)), ← map_mul]
      exact Ideal.mem_map_of_mem _ (show ψ _ = 0 by rw [map_mul, hv0])
    · show π _ = 0
      rw [hπ, show ψ G = 0 from hG, map_zero]
  obtain ⟨k, f, hf, h1, h2⟩ := exists_ker_eq_sup_span_monomial_isSMulRegular z x hxm hdim α hα yO hyO π hπs ιX hιX (fun i => by rw [hπ, hX]) S hker
  obtain ⟨s0, hs0, h3, h4⟩ := exists_mul_mem_of_ker_localizationAtPrime_eq_sup z π.toRingHom f _ h1 h2
  have hfh : ∀ j, ∃ l, IsWeightedHomogeneous w (f j) l := fun j => by obtain ⟨i, hi⟩ := hf j; rw [hi]; exact hSh i
  have hF := isHomogeneous_spanRange w f hfh
  have hW : (Ideal.span {(∏ i, X (ιX i) ^ α i : MvPolynomial σ κ)}).IsHomogeneous (weightedHomogeneousSubmodule κ w) :=
    isHomogeneous_span_of_isWeightedHomogeneous w (by
      rintro _ rfl
      exact ⟨_, IsWeightedHomogeneous.prod _ _ _ fun i _ => (isWeightedHomogeneous_X κ w (ιX i)).pow (α i)⟩)
  obtain ⟨s1, h5, hs1, l1, hl1⟩ := exists_isWeightedHomogeneous_mem_not_mem w (isHomogeneous_colon w (hF.sup hW) hJ) z fun h =>
    hs0 (h (mem_colon_iff.2 fun G hG => h3 G (by show π _ = 0; rw [hπ, show ψ G = 0 from hG, map_zero])))
  obtain ⟨s2, h6, hs2, l2, hl2⟩ := exists_isWeightedHomogeneous_mem_not_mem w (isHomogeneous_colon w hF (isHomogeneous_colon w hF hW)) z
    fun h => hs0 (h (mem_colon_iff.2 fun G hG => h4 G (mem_colon_iff.1 hG _ (Ideal.mem_span_singleton_self _))))
  refine ⟨k, f, s1 * s2, l1 + l2, hfh, fun j => ?_, hl1.mul hl2, ?_, fun G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨i, hi⟩ := hf j
    rw [hi]; exact (show S i ∈ RingHom.ker ψ.toRingHom from hS ▸ Ideal.subset_span ⟨i, rfl⟩)
  · rw [map_mul, map_mul]; exact ((hzu _).1 hs1).mul ((hzu _).1 hs2)
  · rw [mul_comm s1, mul_assoc]; exact Ideal.mul_mem_left _ _ (mem_colon_iff.1 h5 G hG)
  · rw [mul_assoc]
    refine Ideal.mul_mem_left _ _ (mem_colon_iff.1 h6 G (mem_colon_iff.2 fun H hH => ?_))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hH
    rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ hG

set_option maxHeartbeats 800000 in
theorem exists_gradedAlgebra_quotient_monomial_equiv {E : Type u} [CommRing E] (ρ : E →+* AddMonoidAlgebra E M) (Θ : MvPolynomial σ κ →+* E)
    (he : (mapCoeffRingHom Θ).comp (weightCoaction w) = ρ.comp Θ) {r : ℕ} (α : Fin r → ℕ) (ιX : Fin r → σ) {k : ℕ}
    (f : Fin k → MvPolynomial σ κ) (s : MvPolynomial σ κ) (ls : M) (hf : ∀ j, ∃ l, IsWeightedHomogeneous w (f j) l)
    (hs : IsWeightedHomogeneous w s ls) (h0 : ∀ j, Θ (f j) = 0) (hw : Θ (∏ i, X (ιX i) ^ α i) = 0) (hu : IsUnit (Θ s))
    (hsurj : ∀ e, ∃ (G : MvPolynomial σ κ) (m : ℕ), Θ G = e * Θ s ^ m)
    (hker : ∀ G, Θ G = 0 → ∃ m : ℕ, s ^ m * G ∈ spanRange f ⊔ Ideal.span {∏ i, X (ιX i) ^ α i})
    (h2 : ∀ G, G * ∏ i, X (ιX i) ^ α i ∈ spanRange f → s * G ∈ spanRange f) :
    ∃ (Rb : Type u) (_ : CommRing Rb) (_ : Algebra κ Rb) (_ : Algebra.FiniteType κ Rb) (ℬ : M → Submodule κ Rb)
      (_ : GradedAlgebra ℬ) (Xb : Fin r → Rb) (eb : Rb ⧸ Ideal.span {CompletedCoordinateChart.monomial Xb α} ≃+* E),
      IsSMulRegular Rb (CompletedCoordinateChart.monomial Xb α) ∧ (∀ i, Xb i ∈ ℬ (w (ιX i))) ∧
      (∀ i, eb (Ideal.Quotient.mk _ (Xb i)) = Θ (X (ιX i))) ∧
      (∀ G l, IsWeightedHomogeneous w G l → ∃ b ∈ ℬ l, eb (Ideal.Quotient.mk _ b) = Θ G) ∧
      ∀ l, ∀ b ∈ ℬ l, ρ (eb (Ideal.Quotient.mk _ b)) = single l (eb (Ideal.Quotient.mk _ b)) := by
  classical
  obtain ⟨eb0, heb0⟩ := exists_ringEquiv_localizationAway_quotient_of_ker f _ s Θ h0 hw hu hsurj hker
  have hI := mapCoeffRingHom_mk_apply_eq_zero_of_mem_span (weightCoaction (κ := κ) w) (s := Set.range f) (by
    rintro _ ⟨j, rfl⟩; obtain ⟨l, hl⟩ := hf j; exact ⟨l, weightCoaction_eq_single_of_isWeightedHomogeneous w hl⟩)
  set ρq := quotientCoaction (weightCoaction (κ := κ) w) (spanRange f) hI
  have hq : ∀ {G l}, IsWeightedHomogeneous w G l → ρq (Ideal.Quotient.mk _ G) = single l (Ideal.Quotient.mk _ G) :=
    fun hG => apply_map_eq_single_of_comp_eq _ (quotientCoaction_comp_mk _ _ hI) (weightCoaction_eq_single_of_isWeightedHomogeneous w hG)
  set L := Localization.Away (Ideal.Quotient.mk (spanRange f) s)
  set ρB := localizationCoaction ρq _ ls (hq hs) L
  have hB : ∀ {G l}, IsWeightedHomogeneous w G l → ρB (algebraMap _ L (Ideal.Quotient.mk _ G)) =
      single l (algebraMap _ L (Ideal.Quotient.mk (spanRange f) G)) :=
    fun hG => apply_map_eq_single_of_comp_eq _ (localizationCoaction_comp_algebraMap _ _ _ _ L) (hq hG)
  have hC : ∀ c, ρB (algebraMap κ L c) = single 0 (algebraMap κ L c) := fun c => hB (isWeightedHomogeneous_C w c)
  have hco : IsCoaction ρB := isCoaction_localizationCoaction _ _ _ _ _ (isCoaction_quotientCoaction _ _ _ ⟨counit_comp_weightCoaction w, mapCoeffRingHom_weightCoaction_comp_eq_comul_comp w⟩)
  set Xb : Fin r → L := fun i => algebraMap _ _ (Ideal.Quotient.mk (spanRange f) (X (ιX i))) with hXb
  have hxmon : CompletedCoordinateChart.monomial Xb α = algebraMap _ L (Ideal.Quotient.mk (spanRange f) (∏ i, X (ιX i) ^ α i)) := by
    rw [CompletedCoordinateChart.monomial, map_prod, map_prod]; simp only [map_pow, hXb]
  set eb := (Ideal.quotEquivOfEq (show Ideal.span {CompletedCoordinateChart.monomial Xb α} = _ by rw [hxmon])).trans eb0 with heb
  have hE : ∀ G, eb (Ideal.Quotient.mk _ (algebraMap _ L (Ideal.Quotient.mk (spanRange f) G))) = Θ G := fun G => by
    rw [heb, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, heb0]
  refine ⟨L, inferInstance, inferInstance, inferInstance, gradeSubmodule hC, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightGradingCoaction.gradedAlgebra hco hC, Xb, eb, ?_,
    fun i => hB (isWeightedHomogeneous_X κ w _), fun i => hE _, fun G l hG => ⟨_, hB hG, hE G⟩, fun l b hb => ?_⟩
  · rw [hxmon]; exact isSMulRegular_localizationAway_quotient_of_dvd f _ s s dvd_rfl h2
  · set Φ : L →+* E := eb.toRingHom.comp (Ideal.Quotient.mk _)
    have hΦ : (Φ.comp (algebraMap _ L)).comp (Ideal.Quotient.mk (spanRange f)) = Θ := RingHom.ext hE
    refine apply_map_eq_single_of_comp_eq Φ ?_ hb
    refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (spanRange f) s))
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun G => ?_))
    show ρ (Φ _) = mapCoeffRingHom Φ (ρB _)
    rw [localizationCoaction_algebraMap, quotientCoaction_mk, mapCoeffRingHom_mapCoeffRingHom, mapCoeffRingHom_mapCoeffRingHom, hΦ]
    exact (congrArg ρ (hE G)).trans (RingHom.congr_fun he G).symm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousLocalTilt
