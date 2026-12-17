import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialIdealLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBoundaryRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonomialMaximalIdeal
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {r : ℕ} (R : Subalgebra Λ K)
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}

def unitFaceSet (R : Subalgebra Λ K) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Set (Fin r → ℤ) :=
  {q | q ∈ Q ∧ IsUnitIn R (unitMonomial e q)}

theorem isFace_unitFaceSet (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) : IsFace Q (unitFaceSet R Q e) := by
  refine ⟨fun q h => h.1, ⟨Q.zero_mem, ?_⟩, fun x hx y hy => ⟨Q.add_mem hx.1 hy.1, ?_⟩, ?_⟩
  · rw [MonomialIdealExpansion.unitMonomial_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  · rw [MonomialIdealExpansion.unitMonomial_add]; exact isUnitIn_mul _ hx.2 hy.2
  · intro x hx y hy h
    exact ⟨hx, isUnitIn_left_of_mul _ (hQR x hx) (hQR y hy) (by rw [← MonomialIdealExpansion.unitMonomial_add]; exact h.2)⟩

variable {r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (s : (Fin r' → ℤ) →+ (Fin r → ℤ))
  (hs : ∀ x, φ (s x) = x) (hker : ∀ x, φ x = 0 ↔ ∃ f₁ ∈ unitFaceSet R Q e, ∃ f₂ ∈ unitFaceSet R Q e, x = f₁ - f₂)
include hker

theorem isUnitIn_unitMonomial_of_eq_zero {x : Fin r → ℤ} (hx : φ x = 0) : IsUnitIn R (unitMonomial e x) := by
  obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := (hker x).1 hx
  have : unitMonomial e (f₁ - f₂) = unitMonomial e f₁ * (unitMonomial e f₂)⁻¹ := by
    rw [unitMonomial_eq_monomialUnit, unitMonomial_eq_monomialUnit, unitMonomial_eq_monomialUnit, monomialUnit_sub, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [this]; exact isUnitIn_mul _ h₁.2 (isUnitIn_inv _ h₂.2)

include hs in
theorem exists_unitMonomial_pulledMonomials_eq_mul {q : Fin r → ℤ} : ∃ u, IsUnitIn R u ∧ unitMonomial (pulledMonomials e s) (φ q) = u * unitMonomial e q := by
  refine ⟨unitMonomial e (s (φ q) - q), isUnitIn_unitMonomial_of_eq_zero R φ hker (by rw [map_sub, hs, sub_self]), ?_⟩
  rw [unitMonomial_pulledMonomials, mul_comm, ← MonomialIdealExpansion.unitMonomial_add]; congr 1; abel

theorem eq_zero_iff_mem_unitFaceSet (hF : IsFace Q (unitFaceSet R Q e)) {q : Fin r → ℤ} (hq : q ∈ Q) : φ q = 0 ↔ q ∈ unitFaceSet R Q e := by
  constructor
  · intro h
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := (hker q).1 h
    exact hF.face q hq f₂ h₂.1 (by rw [he, sub_add_cancel]; exact h₁)
  · intro h; exact (hker q).2 ⟨q, h, 0, hF.zero, by simp⟩

include hs in
theorem nonUnitMonomialIdeal_pulledMonomials_map_eq (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) (hF : IsFace Q (unitFaceSet R Q e)) :
    nonUnitMonomialIdeal R (pulledMonomials e s) (Q.map φ) = MonomialIdealExpansion.monomialIdeal R e {q | q ∈ Q ∧ q ∉ unitFaceSet R Q e} := by
  unfold nonUnitMonomialIdeal MonomialIdealExpansion.monomialIdeal
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨a, ha, ha0, hx⟩
    obtain ⟨q, hqQ, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul R φ s hs hker (q := q)
    have hx' : x = (⟨u, hu.1⟩ : R) * ⟨unitMonomial e q, hQR q hqQ⟩ := by
      apply Subtype.ext; rw [Subalgebra.coe_mul]; exact hx.trans hce
    rw [SetLike.mem_coe, hx']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span
      ⟨q, ⟨hqQ, fun h => ha0 ((eq_zero_iff_mem_unitFaceSet R φ hker hF hqQ).2 h)⟩, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ⟨q, ⟨hqQ, hqF⟩, hx⟩
    obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul R φ s hs hker (q := q)
    have hmem : unitMonomial (pulledMonomials e s) (φ q) ∈ R := by rw [hce]; exact R.mul_mem hu.1 (hQR q hqQ)
    have hx' : x = (⟨u⁻¹, hu.2.2⟩ : R) * ⟨unitMonomial (pulledMonomials e s) (φ q), hmem⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hx]
      show unitMonomial e q = u⁻¹ * unitMonomial (pulledMonomials e s) (φ q)
      rw [hce, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    rw [SetLike.mem_coe, hx']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ q, AddSubmonoid.mem_map_of_mem φ hqQ,
      fun h => hqF ((eq_zero_iff_mem_unitFaceSet R φ hker hF hqQ).1 h), rfl⟩)

end

theorem nonUnitsIn_eq_spanIn_of_maximalIdeal_eq {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K) [IsLocalRing R]
    (M : Set K) (hM : M ⊆ R) {c : ℕ} (y : Fin c → R)
    (h : Ideal.span {x : R | (x : K) ∈ M} ⊔ Ideal.span (Set.range y) = maximalIdeal R) :
    nonUnitsIn R = spanIn R (M ∪ Set.range fun i => (y i : K)) := by
  have hT : (M ∪ Set.range fun i => (y i : K)) = Subtype.val '' ({x : R | (x : K) ∈ M} ∪ Set.range y) := by
    ext f; constructor
    · rintro (hf | ⟨i, rfl⟩)
      · exact ⟨⟨f, hM hf⟩, Or.inl hf, rfl⟩
      · exact ⟨y i, Or.inr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨x, hx | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl hx
      · exact Or.inr ⟨i, rfl⟩
  rw [hT, MonomialIdealExpansion.spanIn_image, Ideal.span_union, h]
  ext f; constructor
  · rintro ⟨hf, hu⟩
    refine ⟨⟨f, hf⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, ← MonomialIdealExpansion.isUnitIn_iff_isUnit]; exact hu
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, ← MonomialIdealExpansion.isUnitIn_iff_isUnit] at hx
    exact ⟨x.2, hx⟩

end MonomialMaximalIdeal

universe u
section
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialMaximalIdeal

theorem toricChartIsLogRegular_of_boundaryQuotientIsRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : FlatToricBoundaryHypothesesOfToricChart.{u}) (hD : ToricChartKrullDimEq.{u})
    (hR : ToricChartBoundaryQuotientIsRegular.{u}) (hDF : RingKrullDimEqAddClosedFiberOfFlat.{u}) : ToricChartIsLogRegular Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ π A r Q e α hpu T hrad R' hR' hb
  obtain ⟨P, hP, rfl⟩ := id hR'
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  obtain ⟨z, hz, hBoundaryPrime, φ, hloc, hflat, hcomp⟩ := existsFlatLocalMapToToricChart Λ p κ red ee m sb t ph hB K A Q e α T _ hR' hb
  letI := algebraMonoidAlgebra T.T.toToricFPair
  have H := hC p Q T.S T.T z hBoundaryPrime
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
  haveI : IsLocalRing (localizationAt A P) := IsLocalization.AtPrime.isLocalRing (localizationAt A P) P
  haveI : IsNoetherianRing A := T.noeth
  haveI : IsNoetherianRing (localizationAt A P) := IsLocalization.isNoetherianRing P.primeCompl _ T.noeth
  haveI : IsNoetherianRing T.S := T.T.noeth
  haveI : IsNoetherianRing (LocalizationAt z) := IsLocalization.isNoetherianRing z.primeCompl _ T.T.noeth
  haveI := MonomialIdealExpansion.isLocalRing_localizationQuotient H
  have hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z T.T.definingElement) q := by
    intro q
    rw [hcomp ⟨unitMonomial e q, T.emem q q.2⟩ (hQR q q.2) _ (T.echi q), MonomialIdealExpansion.monomial_localizationQuotient, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction.algebraMonoidAlgebra_single T.T.toToricFPair q]
  have hap := exists_sub_mem_maximalIdeal_sq T P z hBoundaryPrime φ hcomp
  have hmax := map_maximalIdeal_eq φ hap
  have hU : unitFace ULiftInt.{u} Q T.S z = unitFaceSet (localizationAt A P) Q e := Set.ext fun q =>
    ⟨fun h => ⟨h.1, (MonomialIdealExpansion.isUnitIn_unitMonomial_iff_mem_unitFace H _ e φ hQR hchi ⟨q, h.1⟩).2 h⟩,
     fun h => (MonomialIdealExpansion.isUnitIn_unitMonomial_iff_mem_unitFace H _ e φ hQR hchi ⟨q, h.1⟩).1 h.2⟩
  have hN : nonUnitExponents ULiftInt.{u} Q T.S z = {q | q ∈ Q ∧ q ∉ unitFaceSet (localizationAt A P) Q e} := by
    ext q; rw [nonUnitExponents, hU]; rfl
  have hF := isFace_unitFaceSet (localizationAt A P) hQR
  obtain ⟨r', φl, s, hs, hker, hr'⟩ := exists_splitSurjective_ker_eq_face_sub T.toric hF
  have hQ' := isToric_map_of_ker_eq_face_sub T.toric hF φl s hs hker
  have hMo := toricChartMonomialProperties_of_flatToricBoundaryHypotheses Λ hC p κ red ee m sb t ph hB K A Q e α hpu T (localizationAt A P) hR'
  obtain ⟨-, c', y', hmx, hdq⟩ := hR p Q T.S T.T z hBoundaryPrime
  have hdim := hD p Q T.S T.T z hBoundaryPrime
  have hFFm : Ideal.span {algebraMap T.S (LocalizationAt z) T.T.definingElement} ≤ maximalIdeal (LocalizationAt z) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalizationAt z) z _).2 H.FFz
  have hJ : MonomialIdealExpansion.monomialIdeal (localizationAt A P) e (nonUnitExponents ULiftInt.{u} Q T.S z) ≤ maximalIdeal (localizationAt A P) := by
    rw [MonomialIdealExpansion.monomialIdeal, Ideal.span_le]
    rintro x ⟨q, hq, hx⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, ← MonomialIdealExpansion.isUnitIn_iff_isUnit, hx]
    rw [hN] at hq; exact fun h => hq.2 ⟨hq.1, h⟩
  have hy'm : ∀ i, Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.definingElement}) (y' i) ∈
      maximalIdeal (LocalizationQuotient z T.T.definingElement) := by
    intro i
    have h1 : y' i ∈ maximalIdeal (LocalizationAt z) := by rw [← hmx]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_quotient_mk_iff _ hFFm]
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h1)
  obtain ⟨yR, hyR⟩ := exists_sup_span_eq_maximalIdeal_of_flat φ hap hflat _ hJ _ hy'm
    (by rw [MonomialIdealExpansion.map_monomialIdeal _ e φ hQR hchi (fun q (hq : q ∈ nonUnitExponents ULiftInt.{u} Q T.S z) => hq.1)]; exact maximalIdeal_le_monomialIdeal_sup_span H y' hmx)
  have hmono := nonUnitMonomialIdeal_pulledMonomials_map_eq (localizationAt A P) φl s hs hker hQR hF
  rw [← hN] at hmono
  have hmem : ∀ a ∈ Q.map φl, unitMonomial (pulledMonomials e s) a ∈ localizationAt A P := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := q)
    rw [hce]; exact (localizationAt A P).mul_mem hu.1 (hQR q hq)
  have hrad' := hrad (localizationAt A P) hR'
  have step : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ w, IsUnitIn (localizationAt A P) w → unitMonomial e q₁ = w * unitMonomial e q₂ →
      ∃ b ∈ unitFaceSet (localizationAt A P) Q e, q₁ + b - q₂ ∈ Q := by
    intro q₁ hq₁ q₂ hq₂ w hw h
    have hEi : IsMonoidIdeal Q {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
      refine ⟨fun x hx => hx.1, fun x hx y hy => ⟨Q.add_mem hx.1 hy, ?_⟩⟩
      have := Q.add_mem hx.2 hy
      rwa [show x + y - q₂ = x - q₂ + y by abel]
    have hm : unitMonomial e q₁ ∈ monomialSpanOfSet (localizationAt A P) e {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
      rw [h]; exact mul_mem_spanIn _ hw.1 ⟨q₂, ⟨hq₂, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩
    obtain ⟨b, hbQ, hbU, hbE⟩ := (hMo.2.2.2.1 _ hEi q₁ hq₁).1 hm
    exact ⟨b, ⟨hbQ, hbU⟩, hbE.2⟩
  refine ⟨LogCoordinates.mk r' c' (pulledMonomials e s) (Q.map φl) (fun i => (yR i : K))
    hQ'.1 hQ'.2.1 hQ'.2.2 hmem (fun i => (yR i).2) ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · refine nonUnitsIn_eq_spanIn_of_maximalIdeal_eq (localizationAt A P) _ (fun f hf => ?_) yR ?_
    · obtain ⟨a, ha, -, rfl⟩ := hf; exact hmem a ha
    · show nonUnitMonomialIdeal (localizationAt A P) (pulledMonomials e s) (Q.map φl) ⊔ _ = _
      rw [hmono]; exact hyR
  · show ringKrullDim (localizationAt A P ⧸ nonUnitMonomialIdeal (localizationAt A P) (pulledMonomials e s) (Q.map φl)) = _
    rw [hmono, ringKrullDim_quotient_eq_of_map_maximalIdeal_eq hDF φ hflat hmax _ hJ, MonomialIdealExpansion.map_monomialIdeal _ e φ hQR hchi (fun q (hq : q ∈ nonUnitExponents ULiftInt.{u} Q T.S z) => hq.1), ringKrullDim_quotient_monomialIdeal_eq H]
    exact hdq
  · rw [ringKrullDim_eq_of_map_maximalIdeal_eq hDF φ hflat hmax, hdim, hdq, hU, ← hr']
    norm_cast
  · intro m hm hm0 hπ
    have hα : unitMonomial e α ∈ radicalIn (localizationAt A P) (π (localizationAt A P)) := by
      rw [hrad']
      exact ⟨hQR α T.αint.1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨N, hN⟩ := exists_pow_div_mem_of_mem_radicalIn (localizationAt A P) hm hm0 hπ hα
    obtain ⟨q, hq, u, hu, rfl⟩ := hMo.2.2.1 m hm hm0 ⟨N, by rwa [unitMonomial_nsmul]⟩
    obtain ⟨w, hw, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := q)
    refine ⟨φl q, AddSubmonoid.mem_map_of_mem φl hq, u * w⁻¹, isUnitIn_mul _ hu (isUnitIn_inv _ hw), ?_⟩
    show u * unitMonomial e q = u * w⁻¹ * unitMonomial (pulledMonomials e s) (φl q)
    rw [hce, mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ hw.2.1, one_mul]
  · intro a ha b hb u hu h
    obtain ⟨qa, hqa, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨qb, hqb, rfl⟩ := AddSubmonoid.mem_map.1 hb
    obtain ⟨ua, hua, ha'⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := qa)
    obtain ⟨ub, hub, hb'⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := qb)
    have h' : unitMonomial (pulledMonomials e s) (φl qa) = u * unitMonomial (pulledMonomials e s) (φl qb) := h
    have e1 : unitMonomial e qa = (ua⁻¹ * u * ub) * unitMonomial e qb := by
      calc unitMonomial e qa = ua⁻¹ * (ua * unitMonomial e qa) := by rw [← mul_assoc, inv_mul_cancel₀ hua.2.1, one_mul]
        _ = ua⁻¹ * (u * (ub * unitMonomial e qb)) := by rw [← ha', h', hb']
        _ = (ua⁻¹ * u * ub) * unitMonomial e qb := by ring
    have e2 : unitMonomial e qb = (ub⁻¹ * u⁻¹ * ua) * unitMonomial e qa := by
      calc unitMonomial e qb = ub⁻¹ * (u⁻¹ * (u * (ub * unitMonomial e qb))) := by
            rw [← mul_assoc u⁻¹, inv_mul_cancel₀ hu.2.1, one_mul, ← mul_assoc, inv_mul_cancel₀ hub.2.1, one_mul]
        _ = ub⁻¹ * (u⁻¹ * (ua * unitMonomial e qa)) := by rw [← hb', ← h', ha']
        _ = (ub⁻¹ * u⁻¹ * ua) * unitMonomial e qa := by ring
    obtain ⟨b₁, hb₁, hx⟩ := step qa hqa qb hqb _ (isUnitIn_mul _ (isUnitIn_mul _ (isUnitIn_inv _ hua) hu) hub) e1
    obtain ⟨b₂, hb₂, hy⟩ := step qb hqb qa hqa _ (isUnitIn_mul _ (isUnitIn_mul _ (isUnitIn_inv _ hub) (isUnitIn_inv _ hu)) hua) e2
    have hsum : (qa + b₁ - qb) + (qb + b₂ - qa) ∈ unitFaceSet (localizationAt A P) Q e := by
      rw [show (qa + b₁ - qb) + (qb + b₂ - qa) = b₁ + b₂ by abel]; exact hF.add _ hb₁ _ hb₂
    have hxF := hF.face _ hx _ hy hsum
    have h0 : φl (qa - qb) = 0 := (hker _).2 ⟨_, hxF, b₁, hb₁, by abel⟩
    rwa [map_sub, sub_eq_zero] at h0
  · refine ⟨φl α, AddSubmonoid.mem_map_of_mem φl T.αint.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
      obtain ⟨n, hn⟩ := T.αint.2 q hq
      refine ⟨n, ?_⟩
      have := AddSubmonoid.mem_map_of_mem φl hn
      rwa [map_sub, map_nsmul] at this
    · obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := α)
      show radicalIn (localizationAt A P) (π (localizationAt A P)) = radicalIn (localizationAt A P) {unitMonomial (pulledMonomials e s) (φl α)}
      rw [hrad', hce, radicalIn_unit_mul _ hu]
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := q)
    exact ⟨q, hq, u, hu, hce⟩

theorem toricChartIsLogRegular_of_regularOfFlatFormallyEtale (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hL : FlatOfFlatModRegularElement.{u}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hDF : RingKrullDimEqAddClosedFiberOfFlat.{u}) : ToricChartIsLogRegular Λ :=
  toricChartIsLogRegular_of_boundaryQuotientIsRegular Λ (flatToricBoundaryHypothesesOfToricChart_of_flat_regular hL hE) (toricChartKrullDimEq_of_flat_of_formallyEtale hL hE hDF) (toricChartBoundaryQuotientIsRegular_of_formallyEtale hE) hDF
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
