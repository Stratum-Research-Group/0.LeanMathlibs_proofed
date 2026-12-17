import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

namespace MonomialIdealExpansion

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {r : ℕ}

theorem unitMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem unitMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

noncomputable def coeffPushforward {O : Type*} [CommRing O] (R : Subalgebra Λ K) (φ : R →+* O) (h : (Fin r → ℤ) → K)
    (q : Fin r → ℤ) : O := by
  classical
  exact if hq : h q ∈ R then φ ⟨h q, hq⟩ else 0

theorem coeffPushforward_of_mem {O : Type*} [CommRing O] (R : Subalgebra Λ K) (φ : R →+* O) (h : (Fin r → ℤ) → K)
    (q : Fin r → ℤ) (hq : h q ∈ R) : coeffPushforward R φ h q = φ ⟨h q, hq⟩ := by
  unfold coeffPushforward
  rw [dif_pos hq]

section
variable {Q : AddSubmonoid (Fin r → ℤ)} {pz : ULiftInt.{u}} {S : Type u} [CommRing S]
  [Algebra (AddMonoidAlgebra ULiftInt.{u} Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem monomialOrZero_of_mem (q : Fin r → ℤ) (hq : q ∈ Q) : monomialOrZero ULiftInt.{u} Q (LocalizationQuotient z FF) q = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) ⟨q, hq⟩ := by
  unfold monomialOrZero
  rw [dif_pos hq]

theorem exists_expansion_map_eq_sum (R : Subalgebra Λ K) (e : Fin r → Kˣ) (φ : R →+* LocalizationQuotient z FF) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q) (s : Finset (Fin r → ℤ))
    (h : (Fin r → ℤ) → K) (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ))) (hR : ∀ q ∈ s, h q ∈ R) :
    ∃ y : R, (y : K) = ∑ q ∈ s, unitMonomial e q * h q ∧
      φ y = ∑ q ∈ s, monomialOrZero ULiftInt.{u} Q (LocalizationQuotient z FF) q * coeffPushforward R φ h q := by
  classical
  refine ⟨∑ q ∈ s, (if hq : q ∈ Q ∧ h q ∈ R then (⟨unitMonomial e q, hQR q hq.1⟩ : R) * ⟨h q, hq.2⟩ else 0), ?_, ?_⟩
  · rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [dif_pos ⟨hsQ hq, hR q hq⟩]
    rfl
  · rw [map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [dif_pos ⟨hsQ hq, hR q hq⟩, map_mul, monomialOrZero_of_mem q (hsQ hq), coeffPushforward_of_mem R φ h q (hR q hq)]
    congr 1
    exact hchi ⟨q, hsQ hq⟩

variable (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (R : Subalgebra Λ K) [IsLocalRing R] (e : Fin r → Kˣ)
  (φ : R →+* LocalizationQuotient z FF) [IsLocalHom φ] (hf : φ.Flat) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
  (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q)

include H hchi in
theorem isAntichainModFace_of_isMonomialAntichain {s : Finset (Fin r → ℤ)} (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ))) (hs : IsMonomialAntichain R e s) :
    IsAntichainModFace Q (unitFace ULiftInt.{u} Q S z) s := by
  rintro q hq q' hq' ⟨b, hb, f, hf, hqf⟩
  apply hs q hq q' hq'
  have hu : IsUnitIn R (unitMonomial e f) := (isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨f, hf.fst⟩).2 hf
  have h1 : unitMonomial e q' * unitMonomial e f = unitMonomial e b * unitMonomial e q := by
    rw [← unitMonomial_add, ← unitMonomial_add, hqf, add_comm]
  have hK : unitMonomial e q' / unitMonomial e q = unitMonomial e b * (unitMonomial e f)⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_div_iff (unitMonomial_ne_zero e q) (unitMonomial_ne_zero e f), h1]
  rw [hK]
  exact R.mul_mem (hQR b hb) hu.2.2

include H hf hchi in
theorem coeffPushforward_notMem_monomialIdeal {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K} (hE : IsReducedMonomialExpansion R e Q s h) :
    ∀ q ∈ s, coeffPushforward R φ h q ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z) := by
  intro q hq hm
  rw [coeffPushforward_of_mem R φ h q (hE.2.2 q hq).1] at hm
  exact (hE.2.2 q hq).2 ((mem_nonunitMonomialIdeal_iff_map_mem H R e φ hf hQR hchi ⟨h q, (hE.2.2 q hq).1⟩).2 hm)

include H hf hchi in
theorem sum_mem_monomialSpanOfSet_iff_at_boundary : ∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E) := by
  intro E hE s h hEx
  have hA := quotientMonomialIdealProperties ULiftInt.{u} Q pz S z FF H
  obtain ⟨y, hy, hφy⟩ := exists_expansion_map_eq_sum R e φ hQR hchi s h hEx.1 (fun q hq => (hEx.2.2 q hq).1)
  rw [← hy, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1, hφy,
    hA.2.2.2 E hE s _ hEx.1 (isAntichainModFace_of_isMonomialAntichain H R e φ hQR hchi hEx.1 hEx.2.1) (coeffPushforward_notMem_monomialIdeal H R e φ hf hQR hchi hEx)]
  refine forall₂_congr fun q hq => ?_
  rw [show unitMonomial e q = ((⟨unitMonomial e q, hQR q (hEx.1 hq)⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1,
    monomialOrZero_of_mem q (hEx.1 hq)]
  exact Iff.of_eq (congrArg (· ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) E) (hchi ⟨q, hEx.1 hq⟩)).symm

include H hf hchi in
theorem unitMonomial_mem_monomialSpanOfSet_iff_at_boundary : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q,
    (unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) := by
  intro E hE q hq
  have hA := quotientMonomialIdealProperties ULiftInt.{u} Q pz S z FF H
  rw [show unitMonomial e q = ((⟨unitMonomial e q, hQR q hq⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1,
    hchi ⟨q, hq⟩, hA.2.1 E hE ⟨q, hq⟩]
  constructor
  · rintro ⟨f, hfu, hqf⟩
    exact ⟨f, hfu.fst, (isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨f, hfu.fst⟩).2 hfu, hqf⟩
  · rintro ⟨b, hb, hu, hqb⟩
    exact ⟨b, (isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨b, hb⟩).1 hu, hqb⟩

theorem mem_of_mem_monomialSpanOfSet (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) {E : Set (Fin r → ℤ)} (hE : E ⊆ Q) {x : K}
    (hx : x ∈ monomialSpanOfSet R e E) : x ∈ R := by
  rw [monomialSpanOfSet_eq_image_val_monomialIdeal R e hQR hE] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

include H hf hchi in
theorem monomialSpanOfSet_inter_and_colon_at_boundary : ∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialSpanOfSet R e E ∩ monomialSpanOfSet R e E' = monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ unitMonomial e q * f ∈ monomialSpanOfSet R e E} = monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E} := by
  intro E E' hE hE'
  have hA := (quotientMonomialIdealProperties ULiftInt.{u} Q pz S z FF H).2.2.1 E E' hE hE'
  have hEE : E ∩ E' ⊆ Q := fun q hq => hE.1 hq.1
  have hB : ∀ q : Fin r → ℤ, {b | b ∈ Q ∧ q + b ∈ E} ⊆ (Q : Set (Fin r → ℤ)) := fun _ b hb => hb.1
  constructor
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have hx := mem_of_mem_monomialSpanOfSet R e hQR hE.1 h1
      rw [show x = ((⟨x, hx⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1] at h1
      rw [show x = ((⟨x, hx⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE'.1] at h2
      rw [show x = ((⟨x, hx⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hEE, ← hA.1]
      exact ⟨h1, h2⟩
    · intro h
      have hx := mem_of_mem_monomialSpanOfSet R e hQR hEE h
      rw [show x = ((⟨x, hx⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hEE, ← hA.1] at h
      exact ⟨(mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1 ⟨x, hx⟩).2 h.1, (mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE'.1 ⟨x, hx⟩).2 h.2⟩
  · intro q hq
    ext f
    constructor
    · rintro ⟨hfR, hqf⟩
      rw [show unitMonomial e q * f = ((⟨unitMonomial e q, hQR q hq⟩ * ⟨f, hfR⟩ : R) : K) from rfl,
        mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1, map_mul, hchi ⟨q, hq⟩] at hqf
      rw [show f = ((⟨f, hfR⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi (hB q)]
      exact (hA.2 ⟨q, hq⟩ _).1 hqf
    · intro h
      have hfR := mem_of_mem_monomialSpanOfSet R e hQR (hB q) h
      rw [show f = ((⟨f, hfR⟩ : R) : K) from rfl, mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi (hB q)] at h
      refine ⟨hfR, ?_⟩
      rw [show unitMonomial e q * f = ((⟨unitMonomial e q, hQR q hq⟩ * ⟨f, hfR⟩ : R) : K) from rfl,
        mem_monomialSpanOfSet_iff_map_mem H R e φ hf hQR hchi hE.1, map_mul, hchi ⟨q, hq⟩]
      exact (hA.2 ⟨q, hq⟩ _).2 h

include H hf hchi in
theorem exists_eq_unit_mul_unitMonomial_at_boundary {α : Fin r → ℤ} (hα : α ∈ Q) : ∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) →
    ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q := by
  rintro m hm hm0 ⟨n, hn⟩
  have hB := quotientIsDomainWithMonomialValuations ULiftInt.{u} Q pz S z FF H
  have := hB.1
  have := isLocalRing_localizationQuotient H
  have hnα : n • α ∈ Q := AddSubmonoid.nsmul_mem _ hα n
  have hprod : (⟨m, hm⟩ : R) * ⟨_, hn⟩ = ⟨unitMonomial e (n • α), hQR _ hnα⟩ :=
    Subtype.ext (show m * (unitMonomial e (n • α) / m) = unitMonomial e (n • α) by field_simp)
  obtain ⟨q, w, hw⟩ := hB.2.2.2 (φ ⟨m, hm⟩) (φ ⟨_, hn⟩) ⟨n • α, hnα⟩
    (by rw [← map_mul, hprod]; exact hchi ⟨n • α, hnα⟩)
  have hmem : (⟨m, hm⟩ : R) ∈ Ideal.span {(⟨unitMonomial e q, hQR q q.2⟩ : R)} := by
    apply mem_of_map_mem_map_of_flat φ hf
    rw [Ideal.map_span, Set.image_singleton, hchi, hw]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hne : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q ≠ 0 := by
    rw [← hchi]
    intro h0
    have h1 := injective_of_flat φ hf (h0.trans (map_zero φ).symm)
    exact unitMonomial_ne_zero e q (congrArg Subtype.val h1)
  have hcu : IsUnit (φ c) := by
    have h1 : φ c * φ ⟨unitMonomial e q, hQR q q.2⟩ = (w : LocalizationQuotient z FF) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q := by
      rw [← map_mul, hc, hw]
    rw [hchi] at h1
    rw [mul_right_cancel₀ hne h1]
    exact w.isUnit
  refine ⟨q, q.2, c, (isUnitIn_iff_isUnit R c).2 ((isUnit_map_iff φ c).1 hcu), ?_⟩
  exact (congrArg Subtype.val hc).symm

include H hf hchi in
theorem exists_valuation_at_boundary : ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) := by
  intro lam h0 hU hN
  have := isLocalRing_localizationQuotient H
  have hB := quotientIsDomainWithMonomialValuations ULiftInt.{u} Q pz S z FF H
  obtain ⟨vl, hmul, htop, hexp⟩ := hB.2.2.1 lam h0
    (fun q hq => hU q hq.fst ((isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨q, hq.fst⟩).2 hq))
    (fun q hq => hN q hq.1 ⟨hQR q hq.1, fun hu => hq.2 ((isUnitIn_unitMonomial_iff_mem_unitFace H R e φ hQR hchi ⟨q, hq.1⟩).1 hu)⟩)
  classical
  refine ⟨fun x => if hx : x ∈ R then vl (φ ⟨x, hx⟩) else ⊤, ?_, ?_, ?_⟩
  · intro f hfR g hgR
    simp only [dif_pos hfR, dif_pos hgR, dif_pos (R.mul_mem hfR hgR), dif_pos (R.add_mem hfR hgR)]
    have e1 : (⟨f * g, R.mul_mem hfR hgR⟩ : R) = ⟨f, hfR⟩ * ⟨g, hgR⟩ := rfl
    have e2 : (⟨f + g, R.add_mem hfR hgR⟩ : R) = ⟨f, hfR⟩ + ⟨g, hgR⟩ := rfl
    rw [e1, e2, map_mul, map_add]
    exact hmul _ _
  · intro f hfR
    simp only [dif_pos hfR]
    rw [htop]
    constructor
    · intro h
      exact congrArg Subtype.val (injective_of_flat φ hf (h.trans (map_zero φ).symm))
    · intro h
      have h' : (⟨f, hfR⟩ : R) = 0 := Subtype.ext h
      rw [h', map_zero]
  · intro s h hEx
    obtain ⟨y, hy, hφy⟩ := exists_expansion_map_eq_sum R e φ hQR hchi s h hEx.1 (fun q hq => (hEx.2.2 q hq).1)
    rw [← hy]
    simp only [dif_pos y.2]
    rw [show (⟨(y : K), y.2⟩ : R) = y from rfl, hφy]
    exact hexp s _ hEx.1 (isAntichainModFace_of_isMonomialAntichain H R e φ hQR hchi hEx.1 hEx.2.1) (coeffPushforward_notMem_monomialIdeal H R e φ hf hQR hchi hEx)

end
end MonomialIdealExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
