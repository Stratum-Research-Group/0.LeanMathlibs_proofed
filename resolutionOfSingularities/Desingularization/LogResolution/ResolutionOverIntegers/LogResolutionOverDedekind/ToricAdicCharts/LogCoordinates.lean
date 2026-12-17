import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MaximalIdealSquare
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace LogCoordinates
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialMaximalIdeal Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

theorem exists_logCoordinates_boundaryIdealWithDivisors {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {ee m₀ : ℕ} {sb : Fin ee → Λ} {t : Fin m₀ → Λ} {ph : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red sb t ph)
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K))
    (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ)
    (T : ToricAdicChart p A Q e α β) (hBd : IsBoundaryCompatibleChart π D A e α β) (P : Ideal A) (hP : P.IsPrime)
    (hb : unitMonomial e α ∈ nonUnitsIn (localizationAt A P)) {r' : ℕ} (φl : (Fin r → ℤ) →+ (Fin r' → ℤ))
    (s : (Fin r' → ℤ) →+ (Fin r → ℤ)) (hs : ∀ x, φl (s x) = x)
    (hker : ∀ x, φl x = 0 ↔ ∃ f₁ ∈ unitFaceSet (localizationAt A P) Q e, ∃ f₂ ∈ unitFaceSet (localizationAt A P) Q e, x = f₁ - f₂)
    (hr' : r' = rankModSpan (unitFaceSet (localizationAt A P) Q e)) :
    ∃ C : LogCoordinates (localizationAt A P) (boundaryIdealWithDivisors π D (localizationAt A P)),
      ((∀ b, b ∈ Q.map φl ↔ ∀ i, 0 ≤ b i) → ∀ b, b ∈ C.Q ↔ ∀ i, 0 ≤ b i) ∧
      ∀ a ∈ C.Q, ∃ q ∈ Q, ∃ u, IsUnitIn (localizationAt A P) u ∧ unitMonomial C.e a = u * unitMonomial e q := by
  have hR' : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  obtain ⟨z, hz, ⟨hpz, hαz⟩, φ, hloc, hflat, hcomp⟩ := existsFlatLocalBoundaryMap Λ p κ red ee m₀ sb t ph hB K A Q e α β T _ hR' hb
  have hBoundaryPrime : IsBoundaryPrime T.T z := ⟨hpz, hαz⟩
  letI := algebraMonoidAlgebra T.T.toToricFPair
  have H := boundaryPrimeFlatToricHypotheses p Q T.S T.T z hBoundaryPrime
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
  haveI : IsLocalRing (localizationAt A P) := IsLocalization.AtPrime.isLocalRing (localizationAt A P) P
  haveI : IsNoetherianRing A := T.noeth
  haveI : IsNoetherianRing (localizationAt A P) := IsLocalization.isNoetherianRing P.primeCompl _ T.noeth
  haveI : IsNoetherianRing T.S := T.T.noeth
  haveI : IsNoetherianRing (LocalizationAt z) := IsLocalization.isNoetherianRing z.primeCompl _ T.T.noeth
  haveI := MonomialIdealExpansion.isLocalRing_localizationQuotient H
  have hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z T.T.boundaryEquation) q := by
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
  have hQ' := isToric_map_of_ker_eq_face_sub T.toric hF φl s hs hker
  obtain ⟨-, c', y', hmx, hdq⟩ := boundaryStratumRegular p Q T.S T.T z hBoundaryPrime
  have hdim := boundaryKrullDimFormula p Q T.S T.T z hBoundaryPrime
  have hFFm : Ideal.span {algebraMap T.S (LocalizationAt z) T.T.boundaryEquation} ≤ maximalIdeal (LocalizationAt z) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalizationAt z) z _).2 H.FFz
  have hJ : MonomialIdealExpansion.monomialIdeal (localizationAt A P) e (nonUnitExponents ULiftInt.{u} Q T.S z) ≤ maximalIdeal (localizationAt A P) := by
    rw [MonomialIdealExpansion.monomialIdeal, Ideal.span_le]
    rintro x ⟨q, hq, hx⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, ← MonomialIdealExpansion.isUnitIn_iff_isUnit, hx]
    rw [hN] at hq; exact fun h => hq.2 ⟨hq.1, h⟩
  have hy'm : ∀ i, Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.boundaryEquation}) (y' i) ∈
      maximalIdeal (LocalizationQuotient z T.T.boundaryEquation) := by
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
  have hrad' := (hBd (localizationAt A P) hR').2
  have step : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ w, IsUnitIn (localizationAt A P) w → unitMonomial e q₁ = w * unitMonomial e q₂ →
      ∃ b ∈ unitFaceSet (localizationAt A P) Q e, q₁ + b - q₂ ∈ Q := by
    intro q₁ hq₁ q₂ hq₂ w hw h
    have hEi : IsMonoidIdeal Q {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
      refine ⟨fun x hx => hx.1, fun x hx y hy => ⟨Q.add_mem hx.1 hy, ?_⟩⟩
      have := Q.add_mem hx.2 hy
      rwa [show x + y - q₂ = x - q₂ + y by abel]
    have hm : unitMonomial e q₁ ∈ monomialSpanOfSet (localizationAt A P) e {x | x ∈ Q ∧ x - q₂ ∈ Q} := by
      rw [h]; exact mul_mem_spanIn _ hw.1 ⟨q₂, ⟨hq₂, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩
    obtain ⟨b, hbQ, hbU, hbE⟩ := (MonomialIdealExpansion.unitMonomial_mem_monomialSpanOfSet_iff_at_boundary H _ e φ hflat hQR hchi _ hEi q₁ hq₁).1 hm
    exact ⟨b, ⟨hbQ, hbU⟩, hbE.2⟩
  refine ⟨LogCoordinates.mk r' c' (pulledMonomials e s) (Q.map φl) (fun i => (yR i : K))
    hQ'.1 hQ'.2.1 hQ'.2.2 hmem (fun i => (yR i).2) ?_ ?_ ?_ ?_ ?_ ?_, fun h => h, ?_⟩
  · refine nonUnitsIn_eq_spanIn_of_maximalIdeal_eq (localizationAt A P) _ (fun f hf => ?_) yR ?_
    · obtain ⟨a, ha, -, rfl⟩ := hf; exact hmem a ha
    · show nonUnitMonomialIdeal (localizationAt A P) (pulledMonomials e s) (Q.map φl) ⊔ _ = _
      rw [hmono]; exact hyR
  · show ringKrullDim (localizationAt A P ⧸ nonUnitMonomialIdeal (localizationAt A P) (pulledMonomials e s) (Q.map φl)) = _
    rw [hmono, ringKrullDim_quotient_eq_of_map_maximalIdeal_eq Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat φ hflat hmax _ hJ, MonomialIdealExpansion.map_monomialIdeal _ e φ hQR hchi (fun q (hq : q ∈ nonUnitExponents ULiftInt.{u} Q T.S z) => hq.1),
      ringKrullDim_quotient_monomialIdeal_eq H]
    exact hdq
  · rw [ringKrullDim_eq_of_map_maximalIdeal_eq Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat φ hflat hmax, hdim, hdq, hU, ← hr']
    norm_cast
  · intro m hm hm0 hπ
    have hβ : unitMonomial e β ∈ radicalIn (localizationAt A P) (boundaryIdealWithDivisors π D (localizationAt A P)) := by
      rw [hrad']
      exact ⟨hQR β T.βint.1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨N, hN⟩ := exists_pow_div_mem_of_mem_radicalIn (localizationAt A P) hm hm0 hπ hβ
    obtain ⟨q, hq, u, hu, rfl⟩ := MonomialIdealExpansion.exists_eq_unit_mul_unitMonomial_at_boundary H _ e φ hflat hQR hchi T.βint.1 m hm hm0 ⟨N, by rwa [unitMonomial_nsmul]⟩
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
  · refine ⟨φl β, AddSubmonoid.mem_map_of_mem φl T.βint.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
      obtain ⟨n, hn⟩ := T.βint.2 q hq
      refine ⟨n, ?_⟩
      have := AddSubmonoid.mem_map_of_mem φl hn
      rwa [map_sub, map_nsmul] at this
    · obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := β)
      show radicalIn (localizationAt A P) (boundaryIdealWithDivisors π D (localizationAt A P)) = radicalIn (localizationAt A P) {unitMonomial (pulledMonomials e s) (φl β)}
      rw [hrad', hce, radicalIn_unit_mul _ hu]
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha
    obtain ⟨u, hu, hce⟩ := exists_unitMonomial_pulledMonomials_eq_mul (localizationAt A P) φl s hs hker (q := q)
    exact ⟨q, hq, u, hu, hce⟩

end LogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
