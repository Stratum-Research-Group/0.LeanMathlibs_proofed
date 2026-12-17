import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialValuation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialValuation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
universe u
section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime] {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ} {A : Subalgebra Λ K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem monomialMaxIdeal_localizationAt_isPrime (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κd redd sbd td phd) (hpu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {P : Ideal A} (hP : P.IsPrime) : (monomialMaxIdeal (localizationAt A P) e Q).IsPrime where
  ne_top' := by
    intro h
    have : (1 : localizationAt A P) ∈ monomialMaxIdeal (localizationAt A P) e Q := by rw [h]; trivial
    exact one_notMem_nonunitMonomialIdeal_localizationAt hP e Q this
  mem_or_mem' := by
    intro x y hxy
    exact mem_or_mem_of_mul_mem_nonunitMonomialIdeal hM hB hpu T ⟨P, hP, rfl⟩ x.2 y.2 hxy

theorem sub_mem_span_of_isUnitIn_unitMonomial_sub (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κd redd sbd td phd) (hpu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {R : Subalgebra Λ K} (hR : R ∈ spec A) {q q₀ : Fin r → ℤ} (hq : q ∈ Q) (hq₀ : q₀ ∈ Q)
    (hu : IsUnitIn R (unitMonomial e (q - q₀))) :
    q - q₀ ∈ Submodule.span ℤ {x | x ∈ Q ∧ IsUnitIn R (unitMonomial e x)} := by
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => unitMonomial_mem_of_mem_spec hM hB hpu T hR hq
  have hF := isFace_setOf_isUnitIn_unitMonomial R e Q hQR
  obtain ⟨-, -, -, hd, -⟩ := hM p κd redd eed md sbd td phd hB K A Q e α hpu T R hR
  have step : ∀ a b : Fin r → ℤ, a ∈ Q → b ∈ Q → IsUnitIn R (unitMonomial e (a - b)) →
      ∃ c ∈ Q, IsUnitIn R (unitMonomial e c) ∧ ∃ m ∈ Q, a + c = b + m := by
    intro a b ha hb hab
    have hE : IsMonoidIdeal Q {x | ∃ m ∈ Q, x = b + m} :=
      ⟨by rintro _ ⟨m, hm, rfl⟩; exact Q.add_mem hb hm,
       by rintro _ ⟨m, hm, rfl⟩ c hc; exact ⟨m + c, Q.add_mem hm hc, by abel⟩⟩
    have hmem : unitMonomial e a ∈ monomialSpanOfSet R e {x | ∃ m ∈ Q, x = b + m} := by
      have : unitMonomial e a = unitMonomial e (a - b) * unitMonomial e b := by rw [← unitMonomial_add]; congr 1; abel
      rw [this]
      exact mul_mem_spanIn hab.1 (Submodule.subset_span ⟨b, ⟨0, Q.zero_mem, by simp⟩, rfl⟩)
    obtain ⟨c, hc, hcu, m, hm, hm'⟩ := (hd _ hE a ha).1 hmem
    exact ⟨c, hc, hcu, m, hm, hm'⟩
  obtain ⟨c, hc, hcu, m, hm, h1⟩ := step q q₀ hq hq₀ hu
  have hu' : IsUnitIn R (unitMonomial e (q₀ - q)) := by
    rw [show q₀ - q = -(q - q₀) by abel, unitMonomial_neg]
    exact ⟨hu.2.2, inv_ne_zero hu.2.1, by rw [inv_inv]; exact hu.1⟩
  obtain ⟨c', hc', hcu', m', hm', h2⟩ := step q₀ q hq₀ hq hu'
  have hsum : m + m' ∈ {x | x ∈ Q ∧ IsUnitIn R (unitMonomial e x)} := by
    have : m + m' = c + c' := by
      linear_combination -h1 - h2
    rw [this]; exact hF.add_mem ⟨hc, hcu⟩ ⟨hc', hcu'⟩
  have hmF := ((hF.add m hm m' hm').1 hsum).1
  have : q - q₀ = m - c := by
    linear_combination h1
  rw [this]
  exact Submodule.sub_mem _ (Submodule.subset_span hmF) (Submodule.subset_span ⟨hc, hcu⟩)

end

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ} {A A' : Subalgebra Λ K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

variable (hA' : A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P : Ideal A} (hP : P.IsPrime) {P' : Ideal A'} (hP' : P'.IsPrime) (hRR' : localizationAt A P ≤ localizationAt A' P')

variable (T : SubalgebraToricChart p A Q e α) (hQQ' : Q ≤ Q')

include hA' hP' T hQQ' in
theorem isUnitIn_unitMonomial_iff_mem_unitFace {q : Fin r → ℤ} (hq : q ∈ Q) :
    IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (unitMonomial e q) ↔ q ∈ unitFaceOfLocalization A' P' e Q' := by
  have := isUnitIn_localizationAt_contractIdeal_iff hA' hP' (a := ⟨unitMonomial e q, (T).emem _ hq⟩)
  simp only at this
  rw [this]
  exact ⟨fun h => ⟨hQQ' hq, h⟩, fun h => h.2⟩

include hA' hP' T hQQ' in
theorem isUnitIn_unitMonomial_of_mem_span_unitFace {w : Fin r → ℤ} (hw : w ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'}) :
    IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (unitMonomial e w) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_sub_of_mem_span ((faceOf_unitExponents hA').inter_of_le hQQ') hw
  have hua := (isUnitIn_unitMonomial_iff_mem_unitFace hA' hP' T hQQ' ha.1).2 ha.2
  have hub := (isUnitIn_unitMonomial_iff_mem_unitFace hA' hP' T hQQ' hb.1).2 hb.2
  rw [unitMonomial_sub, div_eq_mul_inv]
  have hub' : IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (unitMonomial e b)⁻¹ :=
    ⟨hub.2.2, inv_ne_zero hub.2.1, by rw [inv_inv]; exact hub.1⟩
  exact (isUnitIn_mul_iff hua.1 hub'.1).2 ⟨hua, hub'⟩

include hA' hP' T hQQ' in
theorem nonunitMonomialIdeal_contractIdeal_subset : nonunitMonomialIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q ⊆ nonunitMonomialIdeal (localizationAt A' P') e Q' := by
  intro x hx
  apply spanIn_mono _ (spanIn_subset_of_le (localizationAt_contractIdeal_le_localizationAt hA' hP') hx)
  rintro f ⟨q, hq, rfl, hn⟩
  refine ⟨q, hQQ' hq, rfl, le_localizationAt A' P' (unitMonomial_mem_of_eq_adjoin hA' (hQQ' hq)), fun hu => hn.2 ?_⟩
  exact (isUnitIn_unitMonomial_iff_mem_unitFace hA' hP' T hQQ' hq).2 ⟨hQQ' hq, hu⟩

end


section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ} {A A' : Subalgebra Λ K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (hA' : A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P' : Ideal A'} (hP' : P'.IsPrime) (T : SubalgebraToricChart p A Q e α) (hQQ' : Q ≤ Q')
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))
  (sec : (Fin dd → ℤ) →ₗ[ℤ] Submodule.span ℤ (unitFaceOfLocalization A' P' e Q'))
  (hker : ∀ g, κ g = 0 ↔ (g : Fin r → ℤ) ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'})
  (hκs : ∀ v, κ (sec v) = v)

include hA' hP' T hQQ' hker hκs in
theorem unitMonomial_sub_section_mem_localizationAt (g : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q')) :
    unitMonomial e ((g : Fin r → ℤ) - (sec (κ g) : Fin r → ℤ)) ∈ localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := by
  have h0 : κ (g - sec (κ g)) = 0 := by rw [map_sub, hκs, sub_self]
  have := (hker _).1 h0
  simp only [Submodule.coe_sub] at this
  exact (isUnitIn_unitMonomial_of_mem_span_unitFace hA' hP' T hQQ' this).1

noncomputable def faceExponentMap (x : Fin r → ℤ) : Fin dd → ℤ := by
  classical
  exact if h : x ∈ unitFaceOfLocalization A' P' e Q' then κ (toSpan h) else 0

noncomputable def faceUnitOfExponent (x : Fin r → ℤ) : localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') := by
  classical
  exact if h : x ∈ unitFaceOfLocalization A' P' e Q' then ⟨unitMonomial e (x - (sec (κ (toSpan h)) : Fin r → ℤ)),
    unitMonomial_sub_section_mem_localizationAt hA' hP' T hQQ' κ sec hker hκs (toSpan h)⟩ else 0

noncomputable abbrev constantRingHom : A →+* AddMonoidAlgebra (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') ⧸
    monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q) (Fin dd → ℤ) :=
  constantMap _ (le_localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P'))

noncomputable abbrev faceCharacter : Multiplicative Q' →* AddMonoidAlgebra (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') ⧸
    monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q) (Fin dd → ℤ) :=
  faceCharacterHom _ e κ sec (unitMonomial_sub_section_mem_localizationAt hA' hP' T hQQ' κ sec hker hκs) (faceOf_unitExponents hA')

open Classical in
theorem coeff_constantRingHom_mul_faceCharacter (a : A) (q : Q') (v : Fin dd → ℤ) :
    (constantRingHom (dd := dd) hA' (P' := P') (Q := Q) (e := e) a * faceCharacter hA' hP' T hQQ' κ sec hker hκs (Multiplicative.ofAdd q)).coeff v
      = if (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q' ∧ faceExponentMap κ (q : Fin r → ℤ) = v then
          Ideal.Quotient.mk _ (Subalgebra.inclusion (le_localizationAt A _) a * faceUnitOfExponent hA' hP' T hQQ' κ sec hker hκs (q : Fin r → ℤ))
        else 0 := by
  classical
  show (constantMap _ (le_localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) a *
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.faceCharacter _ e κ sec (unitMonomial_sub_section_mem_localizationAt hA' hP' T hQQ' κ sec hker hκs) (q : Fin r → ℤ)).coeff v = _
  by_cases h : (q : Fin r → ℤ) ∈ unitFaceOfLocalization A' P' e Q'
  · rw [faceCharacter_of_mem _ _ _ _ _ h, quotientSingleHom_apply, AddMonoidAlgebra.single_mul_single, zero_add,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [faceExponentMap, faceUnitOfExponent, dif_pos h, h, true_and, map_mul, UnitFace.unitResidue]
    rfl
  · rw [faceCharacter_of_not_mem _ _ _ _ _ h, mul_zero, AddMonoidAlgebra.coeff_zero]
    simp [h]

include hA' hP' T hQQ' in
theorem faceCharacter_ofAdd_eq_constantRingHom (q : Fin r → ℤ) (hq : q ∈ Q) :
    faceCharacter hA' hP' T hQQ' κ sec hker hκs (Multiplicative.ofAdd ⟨q, hQQ' hq⟩) =
      constantRingHom (dd := dd) hA' (P' := P') (Q := Q) (e := e) ⟨unitMonomial e q, (T).emem _ hq⟩ := by
  show Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.faceCharacter _ e κ sec (unitMonomial_sub_section_mem_localizationAt hA' hP' T hQQ' κ sec hker hκs) q = _
  rw [quotientSingleHom_apply]
  by_cases h : q ∈ unitFaceOfLocalization A' P' e Q'
  · rw [faceCharacter_of_mem _ _ _ _ _ h]
    have hk : κ (toSpan h) = 0 := (hker _).2 (Submodule.subset_span ⟨hq, h⟩)
    congr 1
    unfold UnitFace.unitResidue
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_inclusion]
    show unitMonomial e (q - (sec (κ (toSpan h)) : Fin r → ℤ)) = unitMonomial e q
    rw [hk, map_zero, ZeroMemClass.coe_zero, sub_zero]
  · rw [faceCharacter_of_not_mem _ _ _ _ _ h]
    symm
    rw [AddMonoidAlgebra.single_eq_zero, Ideal.Quotient.eq_zero_iff_mem, mem_monomialMaxIdeal_iff]
    refine Submodule.subset_span ⟨q, hq, rfl, le_localizationAt A _ ((T).emem _ hq), fun hu => h ?_⟩
    exact (isUnitIn_unitMonomial_iff_mem_unitFace hA' hP' T hQQ' hq).1 hu

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialValuation
