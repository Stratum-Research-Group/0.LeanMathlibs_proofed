import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LogCoordinatesOfRadical
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open scoped BigOperators
universe u

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] {M : ℕ}

theorem radicalIn_spanIn_algebraMap_eq_prod_pow (R : Subalgebra Λ K) [IsLocalRing R] [IsNoetherianRing R] (hpt : IsChartPoint R) (w : Fin M → K₁)
    (hw : AlgebraicIndependent K w) (P : Ideal (JouanolouTrick.adjoinCoords R w)) [hP : P.IsPrime]
    (hPm : ∀ (a : K) (ha : a ∈ R), (⟨algebraMap K K₁ a, algebraMap_mem_adjoinCoords R w ha⟩ : JouanolouTrick.adjoinCoords R w) ∈ P ↔
      (⟨a, ha⟩ : R) ∈ maximalIdeal R)
    {r : ℕ} (x : Fin r → R) (hp : ∀ i, Prime (x i)) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i) (g : K)
    (hrad : radicalIn R (spanIn R {g}) = radicalIn R {((∏ i, x i ^ α i : R) : K)})
    (x₁ : Fin r → localizationAt (JouanolouTrick.adjoinCoords R w) P) (hx₁ : ∀ i, (x₁ i : K₁) = algebraMap K K₁ (x i))
    (hp₁ : ∀ i, Prime (x₁ i)) :
    radicalIn (localizationAt (JouanolouTrick.adjoinCoords R w) P) (spanIn (localizationAt (JouanolouTrick.adjoinCoords R w) P) {algebraMap K K₁ g}) =
      radicalIn (localizationAt (JouanolouTrick.adjoinCoords R w) P)
        (spanIn (localizationAt (JouanolouTrick.adjoinCoords R w) P) {((∏ i, x₁ i ^ α i : localizationAt (JouanolouTrick.adjoinCoords R w) P) : K₁)}) := by
  rw [radicalIn_spanIn, radicalIn_spanIn]
  have hX : ((∏ i, x₁ i ^ α i : localizationAt (JouanolouTrick.adjoinCoords R w) P) : K₁) =
      algebraMap K K₁ ((∏ i, x i ^ α i : R) : K) := by
    push_cast
    simp [hx₁]
  ext f
  constructor
  · rintro ⟨hf, n, hn⟩
    obtain ⟨s, hs⟩ := SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hn
    let fR : localizationAt (JouanolouTrick.adjoinCoords R w) P := ⟨f, hf⟩
    have hdiv : ∀ i, x₁ i ∣ fR := by
      intro i
      obtain ⟨c, hc, t, hct⟩ := exists_not_dvd_mul_eq_mul_of_radicalIn_eq R hpt x hp α hα g hrad i
      have hct' := congrArg (algebraMap K K₁) hct
      rw [map_mul, map_mul] at hct'
      have h1 : x₁ i ∣ (⟨algebraMap K K₁ c, algebraMap_mem_localizationAt_adjoinCoords R w P c.2⟩ : localizationAt (JouanolouTrick.adjoinCoords R w) P) * fR ^ n := by
        refine ⟨s * ⟨algebraMap K K₁ t, algebraMap_mem_localizationAt_adjoinCoords R w P t.2⟩, Subtype.ext ?_⟩
        simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
        rw [show ((fR : K₁)) = f from rfl, hs, hx₁]
        linear_combination (s : K₁) * hct'
      rcases (hp₁ i).dvd_or_dvd h1 with h2 | h2
      · exfalso
        obtain ⟨q, hq⟩ := h2
        have hq' := congrArg Subtype.val hq
        simp only [Subalgebra.coe_mul] at hq'
        rw [hx₁] at hq'
        exact algebraMap_ne_mul_of_not_dvd R w hw P hPm (x i) c (hp i) hc q q.2 hq'
      · exact (hp₁ i).dvd_of_dvd_pow h2
    refine ⟨hf, ∑ i, α i, ?_⟩
    have hd : (∏ i, x₁ i ^ α i) ∣ fR ^ (∑ i, α i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (hdiv i) _)
    obtain ⟨t, ht⟩ := hd
    refine SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2 ⟨t, ?_⟩
    have := congrArg Subtype.val ht
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow] at this
    rw [show ((fR : K₁)) = f from rfl] at this
    rw [this, mul_comm]
  · rintro ⟨hf, n, hn⟩
    obtain ⟨s, hs⟩ := SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hn
    have hX0 : ((∏ i, x i ^ α i : R) : K) ∈ radicalIn R {((∏ i, x i ^ α i : R) : K)} :=
      ⟨(∏ i, x i ^ α i : R).2, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [← hrad, radicalIn_spanIn] at hX0
    obtain ⟨-, m, hm⟩ := hX0
    obtain ⟨t, ht⟩ := SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hm
    refine ⟨hf, n * m, SncPrincipalIffRegularMonomial.mem_spanIn_singleton.2
      ⟨s ^ m * ⟨algebraMap K K₁ t, algebraMap_mem_localizationAt_adjoinCoords R w P t.2⟩, ?_⟩⟩
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
    rw [pow_mul, hs, mul_pow, hX, ← map_pow, ht, map_mul]
    ring

end

theorem sncPrincipalOfPolynomialExtension (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : SncPrincipalOfPolynomialExtension Λ := by
  intro K _ _ _ K₁ _ _ _ _ _ M w R πR hw hpt hC0 hg0 R₁ hR₁ hdom
  obtain ⟨C, hC⟩ := hC0
  obtain ⟨g, hg⟩ := hg0
  have hreg : IsRegularLocalRing R := isRegularLocalRingOfSnc_of_isNoetherianRing Λ K (fun _ => πR) R hpt ⟨C, hC⟩
  obtain ⟨x, hxS, -, α, hα, hradR⟩ := exists_extendsToRegularSystem_of_logCoordinates R C hC
  have hp : ∀ i, Prime (x i) := (SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x (isRegularLocalRing_and_isPartOfRegularSystemOfParameters x hxS).2).1
  have hrad : radicalIn R (spanIn R {g}) = radicalIn R {((∏ i, x i ^ α i : R) : K)} := hg ▸ hradR
  change R₁ ∈ spec (JouanolouTrick.adjoinCoords R w) at hR₁
  obtain ⟨P, hP, rfl⟩ := hR₁
  have : P.IsPrime := hP
  have hloc : IsLocalRing (localizationAt (JouanolouTrick.adjoinCoords R w) P) :=
    NormalAffineChart.isLocalSubalgebra_iff.1 (NormalAffineChart.mem_spec_iff.1 ⟨P, hP, rfl⟩).1
  have hPm : ∀ (a : K) (ha : a ∈ R), (⟨algebraMap K K₁ a, algebraMap_mem_adjoinCoords R w ha⟩ : JouanolouTrick.adjoinCoords R w) ∈ P ↔
      (⟨a, ha⟩ : R) ∈ maximalIdeal R := by
    intro a ha
    rw [NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP, SncPrincipalIffRegularMonomial.mem_maximalIdeal_iff_mem_nonUnitsIn]
    show ¬ IsUnitIn _ (algebraMap K K₁ a) ↔ a ∈ nonUnitsIn R
    constructor
    · intro hU
      refine ⟨ha, fun hu => hU ⟨algebraMap_mem_localizationAt_adjoinCoords R w P ha, (map_ne_zero _).2 hu.2.1, ?_⟩⟩
      rw [← map_inv₀]; exact algebraMap_mem_localizationAt_adjoinCoords R w P hu.2.2
    · intro hN hU
      have h2 := hdom.2 hN
      apply h2.2
      refine ⟨h2.1, fun h0 => hU.2.1 (by rw [h0, map_zero]), ?_⟩
      show algebraMap K K₁ a⁻¹ ∈ localizationAt (JouanolouTrick.adjoinCoords R w) P
      rw [map_inv₀]; exact hU.2.2
  obtain ⟨hnoeth, hS₁⟩ := isNoetherianRing_and_extendsToRegularSystem_localizationAt R w hw P hPm x hxS
  obtain ⟨hreg₁, hpart₁⟩ := isRegularLocalRing_and_isPartOfRegularSystemOfParameters _ hS₁
  have hp₁ := (SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters _ hpart₁).1
  let x₁ : Fin C.r → localizationAt (JouanolouTrick.adjoinCoords R w) P := fun i => ⟨algebraMap K K₁ (x i), algebraMap_mem_localizationAt_adjoinCoords R w P (x i).2⟩
  let π' : Set K₁ := spanIn (localizationAt (JouanolouTrick.adjoinCoords R w) P) {((∏ l, x₁ l ^ α l : localizationAt (JouanolouTrick.adjoinCoords R w) P) : K₁)}
  obtain ⟨⟨C', hC'⟩, -⟩ := SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial (fun _ => π') _ C.r x₁ α hpart₁ hα rfl
  have hL1 := spanIn_image_spanIn_singleton R (localizationAt (JouanolouTrick.adjoinCoords R w) P) (fun a ha => algebraMap_mem_localizationAt_adjoinCoords R w P ha) g
  have hradE := radicalIn_spanIn_algebraMap_eq_prod_pow R hpt w hw P hPm x hp α hα g hrad x₁ (fun i => rfl) hp₁
  have hπ' : π' ⊆ localizationAt (JouanolouTrick.adjoinCoords R w) P := SncPrincipalIffRegularMonomial.spanIn_subset (by
    rintro _ rfl; exact (∏ l, x₁ l ^ α l : localizationAt (JouanolouTrick.adjoinCoords R w) P).2)
  obtain ⟨C₁, hC₁⟩ := exists_logCoordinates_of_radicalIn_eq (localizationAt (JouanolouTrick.adjoinCoords R w) P) (π₁ := spanIn (localizationAt (JouanolouTrick.adjoinCoords R w) P)
    (algebraMap K K₁ '' πR)) C' hπ' (by rw [hg, hL1]; exact hradE) hC'
  exact ⟨⟨C₁, hC₁⟩, algebraMap K K₁ g, by rw [hg, hL1]⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
