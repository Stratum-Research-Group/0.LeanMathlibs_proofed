import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.AffineChartMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.StableBlowupLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AffineChartMonomials

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

theorem image_spanIn_singleton (ι : K →ₐ[Λ] K') {R : Subalgebra Λ K} {R' : Subalgebra Λ K'} (hRR : ∀ x ∈ R, ι x ∈ R')
    (x : K) : spanIn R' (ι '' spanIn R {x}) = spanIn R' {ι x} := by
  apply le_antisymm
  · show Submodule.span R' (ι '' spanIn R {x}) ≤ Submodule.span R' {ι x}
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hy
    rw [map_mul]
    exact mem_spanIn_singleton_iff.2 ⟨ι r, hRR r hr, rfl⟩
  · show Submodule.span R' {ι x} ≤ Submodule.span R' (ι '' spanIn R {x})
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul x).symm⟩, rfl⟩

end

theorem exists_zariskiChart_logLift_of_embedding (Λ : Type u) [CommRing Λ] (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] (ι : K →ₐ[Λ] K') (j j' : ℕ) (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j')
    (p : ℕ) [hpF : Fact p.Prime] (U : PointSpace Λ K) (U' : PointSpace Λ K')
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U')
    (R : Subalgebra Λ K) (R' : Subalgebra Λ K')
    (hR : R ∈ spec c.A) (hR' : R' ∈ spec c'.A) (hdom : Dominates (R'.comap ι) R) (hAR' : ∀ a ∈ c.A, ι a ∈ R')
    (h1 : (1 : K') ∉ pullback F'.X F'.π R') (hπeq : pullback F'.X F'.π R' = spanIn R' (ι '' pullback F.X F.π R))
    (hmono : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K'), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ι ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K') ^ a l) * w) :
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C)
      (Lr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C), R' ∈ spec c''.A ∧
      (∀ a ∈ c.A, ι a ∈ c''.A) ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : ι a ∈ c''.A) (s : c.S),
        Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨_, ha'⟩) ∧
      c'.A ≤ c''.A ∧ c'.n = c''.n ∧ ∀ (a : K') (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S),
        Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ → Ideal.Quotient.mk _ (Lr.Φ s) = c''.fch.ι ⟨a, ha'⟩ := by
  classical
  have hpp : p.Prime := hpF.out
  obtain ⟨q', hq', hR'eq⟩ := hR'
  subst hR'eq
  have : IsLocalRing (localizationAt c'.A q') := isLocalRing_localizationAt hq'
  choose! a w hwR hwU ha0 hxw using hmono
  set β : Fin c'.n → ℕ := fun l => ∑ i ∈ c.C.xs, c.C.α i * a i l with hβ
  set y' : Fin c'.n → K' := fun l => ((c'.xA l : c'.A) : K') with hy'
  set X2 : K' := ((∏ l, c'.xA l ^ c'.C.α l : c'.A) : K') with hX2
  set Xa : K' := ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hXa
  set W : K' := ∏ i ∈ c.C.xs, w i ^ c.C.α i with hW
  have hXaW : Xa = (∏ l, y' l ^ β l) * W := by
    have : Xa = ∏ i, (ι ((c.xA i : c.A) : K)) ^ c.C.α i := by simp [Xa, map_prod, map_pow]
    rw [this]
    exact prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a y' w _ hxw
  have hWU : IsUnitIn (localizationAt c'.A q') W := isUnitIn_prod _ _ (fun i hi => isUnitIn_pow (hwU i hi) _)
  have hRR' : ∀ x ∈ R, ι x ∈ localizationAt c'.A q' := fun x hx => hdom.1 hx
  have hπR' := c'.pi _ ⟨q', hq', rfl⟩
  have hspan : spanIn (localizationAt c'.A q') {X2} = spanIn (localizationAt c'.A q') {Xa} := by
    rw [← hπR', hπeq, c.pi R hR, image_spanIn_singleton ι hRR']
  have hXaM : Xa ∈ spanIn (localizationAt c'.A q') {X2} := by
    rw [hspan]; exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul _).symm⟩
  have hX2M : X2 ∈ spanIn (localizationAt c'.A q') {Xa} := by
    rw [← hspan]; exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul _).symm⟩
  obtain ⟨r0, hr0, e0⟩ := mem_spanIn_singleton_iff.1 hXaM
  obtain ⟨r3, hr3, e3⟩ := mem_spanIn_singleton_iff.1 hX2M
  set r1 : K' := W⁻¹ * r0 with hr1def
  set r2 : K' := r3 * W with hr2def
  have hr1 : r1 ∈ localizationAt c'.A q' := mul_mem hWU.2.2 hr0
  have hr2 : r2 ∈ localizationAt c'.A q' := mul_mem hr3 hWU.1
  have e1 : (∏ l, y' l ^ β l) = r1 * X2 := by
    rw [hr1def, mul_assoc, ← e0, hXaW, mul_comm _ W, ← mul_assoc, inv_mul_cancel₀ hWU.2.1, one_mul]
  have e2 : X2 = r2 * (∏ l, y' l ^ β l) := by
    rw [e3, hXaW, hr2def]; ring
  have h1' : (1 : K') ∉ spanIn (localizationAt c'.A q') {X2} := by rw [← hπR']; exact h1
  have hXaN : ¬ IsUnitIn (localizationAt c'.A q') Xa := fun hu => h1' (mem_spanIn_singleton_iff.2
    ⟨Xa⁻¹ * r0, mul_mem hu.2.2 hr0, by rw [mul_assoc, ← e0, inv_mul_cancel₀ hu.2.1]⟩)
  have hX1N : ¬ IsUnitIn (localizationAt c'.A q') (∏ l, y' l ^ β l) := fun hu =>
    hXaN (by rw [hXaW]; exact isUnitIn_mul hu hWU)
  have hβα : ∀ l, β l ≠ 0 → c'.C.α l ≠ 0 := by
    intro l hl
    obtain ⟨i, hi, hil⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hail : a i l ≠ 0 := fun h => hil (by rw [h, mul_zero])
    have hlx : l ∈ c'.C.xs := by
      by_contra hn; exact hail (ha0 i hi l hn)
    have := c'.C.α_pos l hlx
    omega
  have hX2def : X2 = ∏ l, y' l ^ c'.C.α l := by simp [X2, y']
  obtain ⟨tA, htA⟩ := c.chart.1
  let T1 : Finset K' := tA.image ι ∪ c.C.xs.image w ∪ c.C.xs.image (fun i => (w i)⁻¹) ∪ {r1, r2}
  have hT1mem : ∀ x, x ∈ T1 ↔ (((∃ a ∈ tA, ι a = x) ∨ (∃ i ∈ c.C.xs, w i = x)) ∨
      (∃ i ∈ c.C.xs, (w i)⁻¹ = x)) ∨ (x = r1 ∨ x = r2) := by
    intro x
    simp only [T1, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  have hT1R : Algebra.adjoin Λ (T1 : Set K') ≤ localizationAt c'.A q' := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases (hT1mem x).1 hx with ((⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl | rfl
    · exact hAR' b (htA ▸ Algebra.subset_adjoin hb)
    · exact hwR i hi
    · exact (hwU i hi).2.2
    · exact hr1
    · exact hr2
  obtain ⟨f, hfA, hfU, hTf⟩ := exists_isUnitIn_le_adjoinInv_of_fg (A := c'.A) ⟨q', hq', rfl⟩ ⟨T1, rfl⟩ hT1R
  have hT1A1 : ∀ x, x ∈ T1 → x ∈ adjoinInv c'.A f := fun x hx => hTf (Algebra.subset_adjoin hx)
  have hAA1 : ∀ x ∈ c.A, ι x ∈ adjoinInv c'.A f := by
    intro x hx
    rw [← htA] at hx
    have hm : (Algebra.adjoin Λ (tA : Set K)).map ι ≤ adjoinInv c'.A f := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨b, hb, rfl⟩
      exact hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inl (Or.inl ⟨b, hb, rfl⟩))))
    exact hm ⟨x, hx, rfl⟩
  have hwA1 : ∀ i ∈ c.C.xs, w i ∈ adjoinInv c'.A f := fun i hi =>
    hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
  have hwiA1 : ∀ i ∈ c.C.xs, (w i)⁻¹ ∈ adjoinInv c'.A f := fun i hi =>
    hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inr ⟨i, hi, rfl⟩)))
  have hr1A1 : r1 ∈ adjoinInv c'.A f := hT1A1 _ ((hT1mem _).2 (Or.inr (Or.inl rfl)))
  have hr2A1 : r2 ∈ adjoinInv c'.A f := hT1A1 _ ((hT1mem _).2 (Or.inr (Or.inr rfl)))
  have hf0 : f ≠ 0 := hfU.2.1
  have hA1c := isNormalAffineChart_adjoinInv_and_spec_eq c'.chart hfA hf0
  have hR'A1 : localizationAt c'.A q' ∈ spec (adjoinInv c'.A f) := by rw [hA1c.2]; exact ⟨⟨q', hq', rfl⟩, hfU⟩
  obtain ⟨q1, hq1, hR'1⟩ := hR'A1
  have hA1sub : spec (adjoinInv c'.A f) ⊆ spec c'.A := fun R2 hR2 => by rw [hA1c.2] at hR2; exact hR2.1
  let alg1 : Algebra c'.A (adjoinInv c'.A f) := adjoinInvAlgebra c'.A f
  have : IsLocalization.Away (⟨f, hfA⟩ : c'.A) (adjoinInv c'.A f) := isLocalization_away_adjoinInv hfA hf0
  obtain ⟨S1, _, C1, E1, θ1, hC1xs, hC1α, hC1t, hC1FF, hE1⟩ :=
    exists_chartOfAffine_localizationAway c'.C c'.fch (⟨f, hfA⟩ : c'.A) (adjoinInv c'.A f)
  let yA : Fin c'.n → adjoinInv c'.A f := fun l => algebraMap c'.A (adjoinInv c'.A f) (c'.xA l)
  have hyAK : ∀ l, ((yA l : adjoinInv c'.A f) : K') = y' l := fun l => rfl
  have hyA : ∀ l, E1.ι (yA l) = Ideal.Quotient.mk _ (C1.coord l) := fun l => by
    rw [hC1t]; exact hE1 _ _ (c'.hx l).symm
  have hX2' : algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l) = ∏ l, yA l ^ C1.α l := by
    rw [hC1α, map_prod]; simp only [map_pow, yA]
  let jA : c.A →+* adjoinInv c'.A f :=
    (ι.toRingHom.comp c.A.val.toRingHom).codRestrict (adjoinInv c'.A f) (fun x => hAA1 _ x.2)
  have hWA1 : W ∈ adjoinInv c'.A f := Subalgebra.prod_mem _ (fun i hi => Subalgebra.pow_mem _ (hwA1 i hi) _)
  have hj : (Ideal.span {∏ i, c.xA i ^ c.C.α i}).map jA ≤
      Ideal.span {algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l)} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
    refine ⟨⟨r1 * W, mul_mem hr1A1 hWA1⟩, Subtype.ext ?_⟩
    show Xa = X2 * (r1 * W)
    rw [hXaW, e1]; ring
  obtain ⟨φ0, hφ0⟩ := exists_quotient_ringHom_compatible c.C C1 c.fch E1 jA hj
  choose lift hlift using fun z : S1 ⧸ Ideal.span {C1.definingEquation p} => Ideal.Quotient.mk_surjective z
  have hwunit : ∀ i (hi : i ∈ c.C.xs), IsUnit (E1.ι ⟨w i, hwA1 i hi⟩) := by
    intro i hi
    have hw0 : w i ≠ 0 := (hwU i hi).2.1
    have : (⟨w i, hwA1 i hi⟩ : adjoinInv c'.A f) * ⟨(w i)⁻¹, hwiA1 i hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hw0)
    exact (isUnit_iff_exists_inv.2 ⟨_, this⟩).map _
  let ũ : Fin c.n → S1 := fun i => if hi : i ∈ c.C.xs then lift (E1.ι ⟨w i, hwA1 i hi⟩) else 1
  have hũ : ∀ i, IsUnit (ũ i) := by
    intro i
    by_cases hi : i ∈ c.C.xs
    · refine isUnit_of_isUnit_mk_definingEquation C1 ?_
      simp only [ũ, dif_pos hi, hlift]; exact hwunit i hi
    · simp only [ũ, dif_neg hi]; exact isUnit_one
  let val : Fin c.n → S1 := fun i => if i ∈ c.C.xs then (∏ l, C1.coord l ^ a i l) * ũ i else lift (φ0 (c.C.coord i))
  have hval : ∀ i, Ideal.Quotient.mk _ (val i) = φ0 (c.C.coord i) := by
    intro i
    by_cases hi : i ∈ c.C.xs
    · simp only [val, if_pos hi, ũ, dif_pos hi, map_mul, map_prod, map_pow, hlift]
      rw [hφ0 (c.xA i) (c.C.coord i) (c.hx i).symm]
      have hji : jA (c.xA i) = (∏ l, yA l ^ a i l) * ⟨w i, hwA1 i hi⟩ := Subtype.ext (by
        push_cast [hyAK]
        exact hxw i hi)
      rw [hji, map_mul, map_prod E1.ι]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_pow, hyA l]
    · simp only [val, if_neg hi, hlift]
  obtain ⟨Φ1, hΦ1c, hΦ1t⟩ := exists_ringHom_lift_of_quotient_map c.C C1 φ0 val hval
  have hΦ1 : ∀ (a0 : c.A) (s : c.S), Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s = c.fch.ι a0 →
      Ideal.Quotient.mk _ (Φ1 s) = E1.ι (jA a0) := fun a0 s hs => by
    rw [← hφ0 a0 s hs, ← hΦ1c]; rfl
  have hΦt : ∀ i ∈ c.C.xs, Φ1 (c.C.coord i) = (∏ l, C1.coord l ^ a i l) * ũ i := fun i hi => by
    rw [hΦ1t]; simp only [val, if_pos hi]
  have hFF0 : Φ1 (c.C.definingEquation p) ∈ Ideal.span {C1.definingEquation p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hΦ1 0 _ (by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _), map_zero, map_zero]
  obtain ⟨v1, hv1⟩ := Ideal.mem_span_singleton'.1 hFF0
  obtain ⟨l0, hl0β, hl0q⟩ := exists_ne_zero_mem_of_not_isUnitIn_prod_pow hq1 yA β (by rw [← hR'1]; exact hX1N)
  have hl0x : l0 ∈ C1.xs := by
    rw [hC1xs]; by_contra hn; exact hβα l0 hl0β (c'.C.α_zero l0 hn)
  have hα0 : 1 ≤ C1.α l0 := C1.α_pos l0 hl0x
  have htl : ∀ γ : Fin c'.n → ℕ, 1 ≤ γ l0 → (∏ l, C1.coord l ^ γ l) ∈ Ideal.span {C1.coord l0} := fun γ hγ => by
    rw [Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun l => C1.coord l ^ γ l) (Finset.mem_univ l0))
  let U1 := ∏ i ∈ c.C.xs, ũ i ^ c.C.α i
  have hU1 : IsUnit U1 := IsUnit.prod_iff.2 fun i _ => (hũ i).pow _
  have hmon1 : Φ1 c.C.monomial = (∏ l, C1.coord l ^ β l) * U1 := by
    have := prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a (fun l => C1.coord l) ũ (fun i => Φ1 (c.C.coord i)) hΦt
    show Φ1 (∏ i, c.C.coord i ^ c.C.α i) = _
    rw [map_prod]; simp only [map_pow]; exact this
  have hpv : (p : S1) * (1 - v1) ∈ Ideal.span {C1.coord l0} := by
    have h3 : Φ1 (c.C.definingEquation p) = (p : S1) - Φ1 c.C.monomial * Φ1 c.C.g := by
      rw [definingEquation_eq, map_sub, map_mul, map_natCast]
    have h4 : C1.definingEquation p = (p : S1) - (∏ l, C1.coord l ^ C1.α l) * C1.g := definingEquation_eq C1
    rw [hmon1] at h3
    have e : (p : S1) * (1 - v1) = (∏ l, C1.coord l ^ β l) * (U1 * Φ1 c.C.g) -
        v1 * ((∏ l, C1.coord l ^ C1.α l) * C1.g) := by
      linear_combination (-1 : S1) * hv1 + (-1 : S1) * h3 + v1 * h4
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (htl β (Nat.one_le_iff_ne_zero.2 hl0β)))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (htl C1.α hα0)))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (mem_span_coord_of_natCast_mul_mem C1 l0 hpv)
  obtain ⟨aa, yy, hyy⟩ := (E1.modπ 1).1 v1
  rw [pow_one] at hyy
  let Zexp : Fin c'.n → ℕ := fun l => if l = l0 then C1.α l - 1 else C1.α l
  have hZt : C1.coord l0 * ∏ l, C1.coord l ^ Zexp l = C1.monomial := mul_prod_pow_ite_sub_one (fun l => C1.coord l) C1.α l0 hα0
  have hZA : yA l0 * ∏ l, yA l ^ Zexp l = ∏ l, yA l ^ C1.α l := mul_prod_pow_ite_sub_one yA C1.α l0 hα0
  have hZι : E1.ι (∏ l, yA l ^ Zexp l) = Ideal.Quotient.mk _ (∏ l, C1.coord l ^ Zexp l) := by
    rw [map_prod E1.ι, map_prod (Ideal.Quotient.mk (Ideal.span {C1.definingEquation p}))]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_pow E1.ι, map_pow (Ideal.Quotient.mk (Ideal.span {C1.definingEquation p})), hyA l]
  have hmem : (1 - aa) * ∏ l, yA l ^ Zexp l ∈
      (Ideal.span {algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l)}) ^ 1 := by
    refine (E1.modπ 1).2 _ ⟨d + yy * ∏ l, C1.coord l ^ Zexp l, ?_⟩
    rw [map_mul, map_sub, map_one, hZι, pow_one]
    have e : (1 : S1 ⧸ Ideal.span {C1.definingEquation p}) - E1.ι aa =
        Ideal.Quotient.mk _ (1 - v1) + Ideal.Quotient.mk _ (C1.monomial * yy) := by
      rw [← hyy, map_sub, map_one]; ring
    rw [e, ← hd, ← map_add, ← map_mul, ← hZt]
    congr 1; ring
  rw [pow_one, Ideal.mem_span_singleton'] at hmem
  obtain ⟨cc, hcc⟩ := hmem
  have hX2ne := generator_ne_zero C1 E1
  have hZAne : (∏ l, yA l ^ Zexp l) ≠ 0 := by
    intro h0; apply hX2ne; rw [hX2', ← hZA, h0, mul_zero]
  have h1aa : 1 - aa = cc * yA l0 := by
    apply mul_right_cancel₀ hZAne
    rw [← hcc, hX2', ← hZA]; ring
  have haa : aa ∉ q1 := by
    intro haq
    have h1q : (1 : adjoinInv c'.A f) ∈ q1 := by
      have e : (1 : adjoinInv c'.A f) = (1 - aa) + aa := by ring
      rw [e, h1aa]; exact q1.add_mem (q1.mul_mem_left _ hl0q) haq
    exact hq1.ne_top ((Ideal.eq_top_iff_one _).2 h1q)
  have e1A : ∏ l, yA l ^ β l =
      ⟨r1, hr1A1⟩ * algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l) := Subtype.ext (by
    push_cast [hyAK]; exact e1.trans (congrArg _ hX2def))
  have e2A : algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l) =
      ⟨r2, hr2A1⟩ * ∏ l, yA l ^ β l := Subtype.ext (by
    push_cast [hyAK]; exact hX2def.symm.trans e2)
  have hexp : ∀ l, yA l ∈ q1 → β l = c'.C.α l := fun l hl => by
    have := exponent_eq_of_associated_monomial C1 E1 yA hyA hX2' β (fun l hl => by rw [hC1α]; exact hβα l hl) ⟨r1, hr1A1⟩ ⟨r2, hr2A1⟩
      e1A e2A q1 hq1 l hl
    rwa [hC1α] at this
  let bad : Finset (Fin c'.n) := Finset.univ.filter (fun l => β l ≠ c'.C.α l)
  have hbadq : ∀ l ∈ bad, yA l ∉ q1 := fun l hl hq => (Finset.mem_filter.1 hl).2 (hexp l hq)
  let aa' : adjoinInv c'.A f := aa * ∏ l ∈ bad, yA l
  have haa' : aa' ∉ q1 := fun h => (hq1.mem_or_mem h).elim haa (fun h2 => by
    obtain ⟨l, hl, hlq⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hq1)).1 h2
    exact hbadq l hl hlq)
  have haa'0 : ((aa' : adjoinInv c'.A f) : K') ≠ 0 := coe_ne_zero_of_not_mem haa'
  have hA2c := isNormalAffineChart_adjoinInv_and_spec_eq hA1c.1 aa'.2 haa'0
  let alg2 : Algebra (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa' : K')) := adjoinInvAlgebra (adjoinInv c'.A f) (aa' : K')
  have : IsLocalization.Away aa' (adjoinInv (adjoinInv c'.A f) (aa' : K')) := isLocalization_away_adjoinInv aa'.2 haa'0
  obtain ⟨S2, _, C2, E2, θ2, hC2xs, hC2α, hC2t, hC2FF, hE2⟩ :=
    exists_chartOfAffine_localizationAway C1 E1 aa' (adjoinInv (adjoinInv c'.A f) (aa' : K'))
  have hA2sub : spec (adjoinInv (adjoinInv c'.A f) (aa' : K')) ⊆ spec (adjoinInv c'.A f) := fun R2 hR2 => by
    rw [hA2c.2] at hR2; exact hR2.1
  have haa'U : IsUnit (algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa' : K')) aa') :=
    IsLocalization.Away.algebraMap_isUnit aa'
  have hunit : ∀ (x : adjoinInv c'.A f) (s : S1), x ∣ aa' → Ideal.Quotient.mk _ s = E1.ι x → IsUnit (θ2 s) := by
    intro x s hx hs
    refine isUnit_of_isUnit_mk_definingEquation C2 ?_
    rw [← hE2 x s hs]
    exact (isUnit_of_dvd_unit (map_dvd _ hx) haa'U).map _
  have hbadU : ∀ l ∈ bad, IsUnit (C2.coord l) := fun l hl => by
    rw [hC2t]
    exact hunit (yA l) (C1.coord l) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hl) aa) (hyA l).symm
  obtain ⟨h2, hh2⟩ := Ideal.Quotient.mk_surjective (E1.ι aa)
  have hC2xα : C2.monomial = θ2 C1.monomial := by
    simp only [StrictLogChart.monomial, map_prod, map_pow, hC2t, hC2α]
  have hv2 : IsUnit (θ2 v1) := by
    have hh2U : IsUnit (θ2 h2) := hunit aa h2 (dvd_mul_right _ _) hh2
    have h1 : v1 - (h2 + C1.monomial * yy) ∈ Ideal.span {C1.definingEquation p} := by
      rw [← Ideal.Quotient.eq, map_add, hh2, ← hyy]; ring
    have h2' : θ2 v1 - θ2 h2 ∈ C2.completionIdeal := by
      have e : θ2 v1 - θ2 h2 = θ2 (v1 - (h2 + C1.monomial * yy)) + C2.monomial * θ2 yy := by
        rw [hC2xα]; simp only [map_sub, map_add, map_mul]; ring
      rw [e]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      obtain ⟨d2, hd2⟩ := Ideal.mem_span_singleton'.1 h1
      rw [← hd2, map_mul, ← hC2FF]
      exact Ideal.mul_mem_left _ _ (definingEquation_mem_completionIdeal _)
    apply isUnit_of_isUnit_mk_of_le_jacobson (completionIdeal_le_jacobson_bot C2)
    rw [Ideal.Quotient.eq.2 h2']
    exact hh2U.map _
  have hspanE : Ideal.span {(algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa' : K'))
      (algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l)))} =
      Ideal.span {(∏ l, algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa' : K')) (yA l) ^ C2.α l)} := by
    rw [hX2', map_prod]; simp only [map_pow, hC2α]
  let c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) U' :=
    { n := c'.n
      S := S2
      C := C2
      A := adjoinInv (adjoinInv c'.A f) (aa' : K')
      chart := hA2c.1
      sub := fun R2 hR2 => c'.sub (hA1sub (hA2sub hR2))
      xA := fun l => algebraMap (adjoinInv c'.A f) _ (yA l)
      fch := ChartIdealCongruence.congrIdeal E2 hspanE
      hx := fun l => by
        show E2.ι _ = _
        rw [hC2t]; exact hE2 _ _ (hyA l).symm
      pi := fun R2 hR2 => by
        rw [c'.pi R2 (hA1sub (hA2sub hR2))]
        have e : ((∏ l, algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa' : K')) (yA l) ^ C2.α l :
            adjoinInv (adjoinInv c'.A f) (aa' : K')) : K') = ((∏ l, c'.xA l ^ c'.C.α l : c'.A) : K') := by
          push_cast
          exact Finset.prod_congr rfl fun l _ => by rw [hC2α, hC1α]; rfl
        rw [e] }
  obtain ⟨w2, hw2⟩ := exists_prod_pow_eq_mul_unit (fun l => C2.coord l) β C2.α (fun l hl => hbadU l
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hC2α, hC1α] at hl⟩))
  let L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C :=
    { Φ := θ2.comp Φ1
      a := fun i l => if i ∈ c.C.xs then a i l else 0
      a_zero := fun i l hl => by
        split_ifs with hi
        · exact ha0 i hi l (by rw [← hC1xs, ← hC2xs]; exact hl)
        · rfl
      u := fun i => θ2 (ũ i)
      u_unit := fun i => (hũ i).map _
      hx := fun i hi => by
        show θ2 (Φ1 (c.C.coord i)) = _
        rw [hΦt i hi, map_mul, map_prod]
        simp only [map_pow, if_pos hi]
        congr 1
        exact Finset.prod_congr rfl fun l _ => by rw [hC2t]
      v := θ2 v1
      v_unit := hv2
      map_equation_eq_unit_mul := by
        show θ2 (Φ1 (c.C.definingEquation p)) = _
        rw [← hv1, map_mul, hC2FF]
      wπ := ↑w2 * θ2 U1
      wπ_unit := w2.isUnit.mul (hU1.map _)
      hπ := by
        show θ2 (Φ1 c.C.monomial) = _
        rw [hmon1, map_mul, map_prod]
        simp only [map_pow, ← hC2t]
        rw [hw2, mul_assoc] }
  let Lr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C :=
    { Φ := θ2.comp θ1
      a := fun i l => if i = l ∧ i ∈ c'.C.xs then 1 else 0
      a_zero := fun i l hl => by
        split_ifs with h
        · exact absurd (by rw [← h.1]; show i ∈ C2.xs; rw [hC2xs, hC1xs]; exact h.2) hl
        · rfl
      u := fun _ => 1
      u_unit := fun _ => isUnit_one
      hx := fun i hi => by
        show θ2 (θ1 (c'.C.coord i)) = _
        rw [mul_one, Finset.prod_eq_single i (fun b _ hb => by rw [if_neg (fun h => hb h.1.symm), pow_zero])
          (fun h => absurd (Finset.mem_univ i) h), if_pos ⟨rfl, hi⟩, pow_one]
        show _ = C2.coord i
        rw [hC2t, hC1t]
      v := 1
      v_unit := isUnit_one
      map_equation_eq_unit_mul := by
        show θ2 (θ1 (c'.C.definingEquation p)) = _
        rw [one_mul, ← hC1FF, ← hC2FF]
      wπ := 1
      wπ_unit := isUnit_one
      hπ := by
        show θ2 (θ1 (∏ i, c'.C.coord i ^ c'.C.α i)) = _
        rw [mul_one, map_prod, map_prod]
        simp only [map_pow, ← hC1t, ← hC2t]
        exact Finset.prod_congr rfl fun l _ => by rw [hC2α, hC1α] }
  refine ⟨c'', L, Lr, ?_, fun x hx => le_adjoinInv _ _ (hAA1 x hx), fun x hx hx' s hs => ?_,
    (le_adjoinInv _ _).trans (le_adjoinInv _ _), rfl, fun x hx hx' s hs => ?_⟩
  · show localizationAt c'.A q' ∈ spec (adjoinInv (adjoinInv c'.A f) (aa' : K'))
    rw [hA2c.2, hR'1]
    exact ⟨⟨q1, hq1, rfl⟩, isUnitIn_localizationAt_of_not_mem haa'⟩
  · show Ideal.Quotient.mk _ (θ2 (Φ1 s)) = E2.ι _
    rw [← hE2 _ _ (hΦ1 ⟨x, hx⟩ s hs)]
    rfl
  · show Ideal.Quotient.mk _ (θ2 (θ1 s)) = E2.ι _
    rw [← hE2 _ _ (hE1 ⟨x, hx⟩ s hs).symm]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.AffineChartMonomials
