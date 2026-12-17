import Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.ConductorDerivative
import Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.PrimitiveElementCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.CenteredAtMaximalIdeal
section
section

open Polynomial IntermediateField

variable {O B K L C : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
  [CommRing B] [IsDomain B] [Field K] [Field L] [Field C] [IsAlgClosed C]
  [Algebra O B] [Module.Finite O B] [Algebra O K] [IsFractionRing O K] [Algebra B L]
  [IsFractionRing B L] [Algebra K L] [Algebra O L] [IsScalarTower O K L] [IsScalarTower O B L]
  [Algebra K C]

omit [IsDomain O] [IsIntegrallyClosed O] [IsFractionRing O K] [IsAlgClosed C] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.valuation_lt_one_iff_mem_maximalIdeal (V : ValuationSubring C) (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (hm : ∀ x ∈ IsLocalRing.maximalIdeal O, V.valuation (algebraMap K C (algebraMap O K x)) < 1)
    (x : O) : V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O := by
  refine ⟨fun h => ?_, hm x⟩
  by_contra hx
  have hu : IsUnit x := by
    by_contra h'
    exact hx ((IsLocalRing.mem_maximalIdeal x).mpr h')
  obtain ⟨u, rfl⟩ := hu
  have h1 : V.valuation (algebraMap K C (algebraMap O K (u : O))) *
      V.valuation (algebraMap K C (algebraMap O K (↑u⁻¹ : O))) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one]
  have h2 : V.valuation (algebraMap K C (algebraMap O K (↑u⁻¹ : O))) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (hV _)
  have h3 : (1 : _) ≤ V.valuation (algebraMap K C (algebraMap O K (u : O))) :=
    calc (1 : _) = _ := h1.symm
      _ ≤ V.valuation (algebraMap K C (algebraMap O K (u : O))) * 1 := by gcongr
      _ = _ := mul_one _
  exact absurd (lt_of_le_of_lt h3 h) (lt_irrefl _)

omit [IsDomain O] [IsIntegrallyClosed O] [IsDomain B] [IsFractionRing O K] [IsFractionRing B L]
  [IsAlgClosed C] [Algebra K C] [IsScalarTower O K L] [IsScalarTower O B L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_mem_sub_one_mem_of_ne (q : Ideal B) [hq : q.IsMaximal] :
    ∃ a ∈ q, ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap O B) = IsLocalRing.maximalIdeal O →
      Q ≠ q → a - 1 ∈ Q := by
  classical
  have hfin := Algebra.QuasiFinite.finite_primesOver (R := O) (S := B)
    (IsLocalRing.maximalIdeal O)
  let s := hfin.toFinset.filter (· ≠ q)
  have htop : q ⊔ ⨅ Q ∈ s, Q = ⊤ := Ideal.sup_iInf_eq_top fun Q hQ => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Ideal.primesOver,
      Set.mem_ofPred_eq] at hQ
    obtain ⟨⟨hQp, hQl⟩, hne⟩ := hQ
    have hQm : Q.IsMaximal := by
      have : (Q.comap (algebraMap O B)).IsMaximal := by
        rw [← Ideal.under_def, ← Ideal.over_def Q (IsLocalRing.maximalIdeal O)]
        infer_instance
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q this
    by_contra hc
    have h1 : q ≤ q ⊔ Q := le_sup_left
    have h2 := hq.eq_of_le hc h1
    have h3 : Q ≤ q := h2 ▸ le_sup_right
    exact hne (hQm.eq_of_le hq.ne_top h3)
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : B) ∈ _)
  refine ⟨x, hx, fun Q hQ hc hne => ?_⟩
  have hQs : Q ∈ s := by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Ideal.primesOver,
      Set.mem_ofPred_eq]
    exact ⟨⟨hQ, ⟨by rw [Ideal.under_def, hc]⟩⟩, hne⟩
  have hyQ : y ∈ Q := by
    simp only [Submodule.mem_iInf] at hy
    exact hy Q hQs
  have : x - 1 = -y := by rw [← hxy]; ring
  rw [this]
  exact Q.neg_mem hyQ

omit [IsDomain B] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.exists_isCenteredAt (V : ValuationSubring C)
    (hV : ∀ x : O, algebraMap K C (algebraMap O K x) ∈ V)
    (hloc : ∀ x : O, V.valuation (algebraMap K C (algebraMap O K x)) < 1 ↔
      x ∈ IsLocalRing.maximalIdeal O)
    (q : Ideal B) (hqc : q.comap (algebraMap O B) = IsLocalRing.maximalIdeal O) (a : B) (ha : a ∈ q)
    (hother : ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap O B) = IsLocalRing.maximalIdeal O →
      Q ≠ q → a - 1 ∈ Q)
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ ε : L →ₐ[K] C, _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.IsCenteredAt V q ε := by
  classical
  have hint : IsIntegral O (algebraMap B L a) :=
    (Algebra.IsIntegral.isIntegral (R := O) a).map (IsScalarTower.toAlgHom O B L)
  have hintK : IsIntegral K (algebraMap B L a) := hint.tower_top
  have hp : minpoly K (algebraMap B L a) = (minpoly O a).map (algebraMap O K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      minpoly.algebraMap_eq (IsFractionRing.injective B L)]
  have hf0 : (minpoly O a).coeff 0 ∈ IsLocalRing.maximalIdeal O := by
    rw [← hqc, Ideal.mem_comap]
    obtain ⟨g, hg⟩ := X_dvd_sub_C (p := minpoly O a)
    have h1 : aeval a (minpoly O a - Polynomial.C ((minpoly O a).coeff 0)) = a * aeval a g := by
      rw [hg, map_mul, aeval_X]
    rw [map_sub, minpoly.aeval, aeval_C, zero_sub] at h1
    have h2 : algebraMap O B ((minpoly O a).coeff 0) = -(a * aeval a g) := by
      rw [← h1, neg_neg]
    rw [h2]
    exact q.neg_mem (q.mul_mem_right _ ha)
  set P := (minpoly K (algebraMap B L a)).map (algebraMap K C) with hP
  have hPm : P.Monic := (minpoly.monic hintK).map _
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hc0 : P.coeff 0 = (-1) ^ P.natDegree * P.roots.prod :=
    hsplit.coeff_zero_eq_prod_roots_of_monic hPm
  have hv0 : V.valuation (P.coeff 0) < 1 := by
    rw [hP, coeff_map, hp, coeff_map]
    exact (hloc _).mpr hf0
  have hvprod : V.valuation P.roots.prod < 1 := by
    rw [hc0, map_mul, map_pow, Valuation.map_neg, Valuation.map_one, one_pow, one_mul] at hv0
    exact hv0
  obtain ⟨r, hr, hvr⟩ : ∃ r ∈ P.roots, V.valuation r < 1 := by
    by_contra hcon
    push Not at hcon
    have : 1 ≤ V.valuation P.roots.prod := by
      rw [map_multiset_prod]
      exact Multiset.one_le_prod_of_one_le fun x hx => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
        exact hcon r hr
    exact absurd (lt_of_le_of_lt this hvprod) (lt_irrefl _)
  have hra : r ∈ (minpoly K (algebraMap B L a)).aroots C := hr
  let φ := (algHomAdjoinIntegralEquiv K hintK).symm ⟨r, hra⟩
  let F := K⟮algebraMap B L a⟯
  let _ : Algebra F C := (φ : F →+* C).toAlgebra
  letI : Module.IsTorsionFree F C := DivisionSemiring.to_moduleIsTorsionFree
  let g : L →ₐ[F] C := IsAlgClosed.lift
  let g' : L →ₐ[K] C :=
    { (g : L →+* C) with
      commutes' := fun k => by
        change g (algebraMap K L k) = algebraMap K C k
        rw [IsScalarTower.algebraMap_apply K F L, g.commutes]
        exact φ.commutes k }
  have hg' : g' (algebraMap B L a) = r := by
    have e : algebraMap B L a = algebraMap F L (AdjoinSimple.gen K (algebraMap B L a)) := rfl
    change g (algebraMap B L a) = r
    rw [e, g.commutes]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen K hintK ⟨r, hra⟩
  refine ⟨g', _root_.Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.isCenteredAt_of_valuation_lt_one V hV hloc q a hother g' ?_⟩
  rw [hg']
  exact hvr

end
end

end Desingularization.LogResolution.ExistenceOfResolution.CenteredEmbeddings.CenteredAtMaximalIdeal
