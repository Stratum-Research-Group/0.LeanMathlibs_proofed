import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAwayCofactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.AdicLimitCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedMonomialCofactor

structure ZariskiLogChart {k K : Type u} [CommRing k] [Field K] [Algebra k K] (p : ℕ) (π : IdealSheaf k K) where
  n : ℕ
  S : Type u
  [instCommRing : CommRing S]
  C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S
  A : Subalgebra k K
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A
  xA : Fin n → A
  fch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C A (Ideal.span {∏ i, xA i ^ C.α i})
  hx : ∀ i ∈ C.xs, fch.ι (xA i) = Ideal.Quotient.mk _ (C.coord i)
  pi : ∀ R ∈ spec A, π R = spanIn R {(((∏ i, xA i ^ C.α i : A)) : K)}

attribute [instance] ZariskiLogChart.instCommRing

theorem exists_zariskiChart_logLift_of_adicCompletionNoetherian (hCN : AdicCompletionNoetherian.{u}) (k : Type u) [CommRing k] (K : Type u) [Field K] [Algebra k K]
    (j : ℕ) (F : EquivariantBoundaryVariety k K j) (U' : PointSpace k K)
    (c : ZariskiLogChart F.p (pullback F.X F.π)) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U') (R R' : Subalgebra k K)
    (hR : R ∈ spec c.A) (hR' : R' ∈ spec c'.A) (hRR' : R ≤ R') (hdomu : ∀ x ∈ R, x ∈ R' → (IsUnitIn R' x → IsUnitIn R x))
    (E : Finset K) (hE : (E : Set K) ⊆ R') (hAR' : c.A ≤ R') (h1 : (1 : K) ∉ pullback F.X F.π R')
    (hmono : ∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K) ^ a l) * w) :
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift F.p c.C c''.C) (hle : c.A ≤ c''.A),
      R' ∈ spec c''.A ∧ (∀ x ∈ E, x ∈ c''.A) ∧ (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι (Subalgebra.inclusion hle a)) ∧
      (c.C.g = 0 → c'.C.g = 0 → c''.C.g = 0) ∧
      ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
        (∀ i, c''.C.α i = c'.C.α (finCongr h i)) ∧
        ∀ i, ((c''.xA i : c''.A) : K) = ((c'.xA (finCongr h i) : c'.A) : K) := by
  classical
  haveI hpF : Fact F.p.Prime := ⟨F.p_prime⟩
  obtain ⟨q', hq', hR'eq⟩ := hR'
  subst hR'eq
  haveI : IsLocalRing (localizationAt c'.A q') := isLocalRing_localizationAt hq'
  choose! a w hwR hwU ha0 hxw using hmono
  set β : Fin c'.n → ℕ := fun l => ∑ i ∈ c.C.xs, c.C.α i * a i l with hβ
  set y' : Fin c'.n → K := fun l => ((c'.xA l : c'.A) : K) with hy'
  set X2 : K := ((∏ l, c'.xA l ^ c'.C.α l : c'.A) : K) with hX2
  set Xa : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hXa
  set W : K := ∏ i ∈ c.C.xs, w i ^ c.C.α i with hW
  have hXaW : Xa = (∏ l, y' l ^ β l) * W := by
    have : Xa = ∏ i, ((c.xA i : c.A) : K) ^ c.C.α i := by simp [Xa]
    rw [this]
    exact prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a y' w _ hxw
  have hWU : IsUnitIn (localizationAt c'.A q') W := isUnitIn_prod _ _ (fun i hi => isUnitIn_pow (hwU i hi) _)
  have hdom : Dominates (localizationAt c'.A q') R :=
    ⟨hRR', fun x hx => ⟨hRR' hx.1, fun hu => hx.2 (hdomu x hx.1 (hRR' hx.1) hu)⟩⟩
  have hπR := c.pi R hR
  have hπR' := c'.pi _ ⟨q', hq', rfl⟩
  have hβα : ∀ l, β l ≠ 0 → c'.C.α l ≠ 0 := by
    intro l hl
    obtain ⟨i, hi, hil⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hail : a i l ≠ 0 := fun h => hil (by rw [h, mul_zero])
    have hlx : l ∈ c'.C.xs := by
      by_contra hn; exact hail (ha0 i hi l hn)
    have := c'.C.α_pos l hlx
    omega
  have hX2def : X2 = ∏ l, y' l ^ c'.C.α l := by simp [X2, y']
  obtain ⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩ := exists_mul_eq_of_pullback_eq_spanIn_singleton F hdom Xa (∏ l, y' l ^ β l) X2 W hπR hπR' hXaW hWU
    (fun h0 => by rw [hX2def]; exact prod_pow_eq_zero_of_support_le y' β _ hβα h0)
  have hXaN : ¬ IsUnitIn (localizationAt c'.A q') Xa := not_isUnitIn_of_one_not_mem_pullback F hdom Xa hπR h1
  have hX1N : ¬ IsUnitIn (localizationAt c'.A q') (∏ l, y' l ^ β l) := fun hu =>
    hXaN (by rw [hXaW]; exact isUnitIn_mul hu hWU)
  obtain ⟨tA, htA⟩ := c.chart.1
  let Nset : Finset (Fin c'.n) := Finset.univ.filter (fun l => l ∈ c'.C.xs ∧ IsUnitIn (localizationAt c'.A q') (y' l))
  let T1 : Finset K := tA ∪ c.C.xs.image w ∪ c.C.xs.image (fun i => (w i)⁻¹) ∪ {r1, r2} ∪
    Nset.image (fun l => (y' l)⁻¹)
  have hT1mem : ∀ x, x ∈ T1 ↔ ((((x ∈ tA ∨ (∃ i ∈ c.C.xs, w i = x)) ∨ (∃ i ∈ c.C.xs, (w i)⁻¹ = x)) ∨
      (x = r1 ∨ x = r2)) ∨ ∃ l ∈ Nset, (y' l)⁻¹ = x) := by
    intro x
    simp only [T1, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  have hT1R : Algebra.adjoin k (T1 : Set K) ≤ localizationAt c'.A q' := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases (hT1mem x).1 hx with (((hx | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl | rfl) | ⟨l, hl, rfl⟩
    · exact hAR' (htA ▸ Algebra.subset_adjoin hx)
    · exact hwR i hi
    · exact (hwU i hi).2.2
    · exact hr1
    · exact hr2
    · exact (Finset.mem_filter.1 hl).2.2.2.2
  have hT1R' : Algebra.adjoin k ((T1 ∪ E : Finset K) : Set K) ≤ localizationAt c'.A q' := by
    rw [Algebra.adjoin_le_iff, Finset.coe_union]
    exact Set.union_subset (fun x hx => hT1R (Algebra.subset_adjoin hx)) hE
  obtain ⟨f, hfA, hfU, hTf'⟩ := exists_isUnitIn_le_adjoinInv_of_fg (A := c'.A) ⟨q', hq', rfl⟩ ⟨T1 ∪ E, rfl⟩ hT1R'
  have hTf : Algebra.adjoin k (T1 : Set K) ≤ adjoinInv c'.A f :=
    (Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left)).trans hTf'
  have hT1A1 : ∀ x, x ∈ T1 → x ∈ adjoinInv c'.A f := fun x hx => hTf (Algebra.subset_adjoin hx)
  have hAA1 : c.A ≤ adjoinInv c'.A f := by
    rw [← htA]
    exact Algebra.adjoin_le (fun x hx => hT1A1 x ((hT1mem x).2 (Or.inl (Or.inl (Or.inl (Or.inl hx))))))
  have hwA1 : ∀ i ∈ c.C.xs, w i ∈ adjoinInv c'.A f := fun i hi =>
    hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩)))))
  have hwiA1 : ∀ i ∈ c.C.xs, (w i)⁻¹ ∈ adjoinInv c'.A f := fun i hi =>
    hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))
  have hr1A1 : r1 ∈ adjoinInv c'.A f := hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inr (Or.inl rfl))))
  have hr2A1 : r2 ∈ adjoinInv c'.A f := hT1A1 _ ((hT1mem _).2 (Or.inl (Or.inr (Or.inr rfl))))
  have hyiA1 : ∀ l ∈ Nset, (y' l)⁻¹ ∈ adjoinInv c'.A f := fun l hl =>
    hT1A1 _ ((hT1mem _).2 (Or.inr ⟨l, hl, rfl⟩))
  have hf0 : f ≠ 0 := hfU.2.1
  have hA1c := isNormalAffineChart_adjoinInv_and_spec_eq c'.chart hfA hf0
  have hR'A1 : localizationAt c'.A q' ∈ spec (adjoinInv c'.A f) := by rw [hA1c.2]; exact ⟨⟨q', hq', rfl⟩, hfU⟩
  obtain ⟨q1, hq1, hR'1⟩ := hR'A1
  haveI : q1.IsPrime := hq1
  have hA1sub : spec (adjoinInv c'.A f) ⊆ spec c'.A := fun R2 hR2 => by rw [hA1c.2] at hR2; exact hR2.1
  letI alg1 : Algebra c'.A (adjoinInv c'.A f) := adjoinInvAlgebra c'.A f
  haveI : IsLocalization.Away (⟨f, hfA⟩ : c'.A) (adjoinInv c'.A f) := isLocalization_away_adjoinInv hfA hf0
  obtain ⟨S1, _, C1, E1, θ1, hC1xs, hC1α, hC1t, hC1g, hE1⟩ :=
    exists_chartOfAffine_away_ringHom_cofactor F.p_prime hCN c'.C c'.fch (⟨f, hfA⟩ : c'.A) (adjoinInv c'.A f)
  let yA : Fin c'.n → adjoinInv c'.A f := fun l => algebraMap c'.A (adjoinInv c'.A f) (c'.xA l)
  have hyAK : ∀ l, ((yA l : adjoinInv c'.A f) : K) = y' l := fun l => rfl
  have hyA : ∀ l, E1.ι (yA l) = Ideal.Quotient.mk _ (C1.coord l) := fun l => by
    rw [hC1t]; exact hE1 _ _ (c'.hx l).symm
  have hX2' : algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l) = ∏ l, yA l ^ C1.α l := by
    rw [hC1α, map_prod]; simp only [map_pow, yA]
  let jA : c.A →+* adjoinInv c'.A f := (Subalgebra.inclusion hAA1).toRingHom
  have hWA1 : W ∈ adjoinInv c'.A f := Subalgebra.prod_mem _ (fun i hi => Subalgebra.pow_mem _ (hwA1 i hi) _)
  have hj : (Ideal.span {∏ i, c.xA i ^ c.C.α i}).map jA ≤
      Ideal.span {algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l)} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
    refine ⟨⟨r1 * W, mul_mem hr1A1 hWA1⟩, Subtype.ext ?_⟩
    show Xa = X2 * (r1 * W)
    rw [hXaW, e1]; ring
  obtain ⟨φ0, hφ0⟩ := exists_quotient_ringHom_compatible c.C C1 c.fch E1 jA hj
  choose lift hlift using fun z : S1 ⧸ Ideal.span {C1.definingEquation F.p} => Ideal.Quotient.mk_surjective z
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
      rw [hφ0 (c.xA i) (c.C.coord i) (c.hx i hi).symm]
      have hji : jA (c.xA i) = (∏ l, yA l ^ a i l) * ⟨w i, hwA1 i hi⟩ := Subtype.ext (by
        push_cast [hyAK]
        exact hxw i hi)
      rw [hji, map_mul, map_prod E1.ι]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_pow]
      by_cases hl : l ∈ C1.xs
      · rw [hyA l]
      · rw [ha0 i hi l (hC1xs ▸ hl), pow_zero, pow_zero]
    · simp only [val, if_neg hi, hlift]
  obtain ⟨Φ1, hΦ1c, hΦ1t⟩ := exists_ringHom_lift_of_quotient_map c.C C1 φ0 val hval
  have hΦ1 : ∀ (a0 : c.A) (s : c.S), Ideal.Quotient.mk (Ideal.span {c.C.definingEquation F.p}) s = c.fch.ι a0 →
      Ideal.Quotient.mk _ (Φ1 s) = E1.ι (jA a0) := fun a0 s hs => by
    rw [← hφ0 a0 s hs, ← hΦ1c]; rfl
  have hΦt : ∀ i ∈ c.C.xs, Φ1 (c.C.coord i) = (∏ l, C1.coord l ^ a i l) * ũ i := fun i hi => by
    rw [hΦ1t]; simp only [val, if_pos hi]
  have hFF0 : Φ1 (c.C.definingEquation F.p) ∈ Ideal.span {C1.definingEquation F.p} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hΦ1 0 _ (by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _), map_zero, map_zero]
  obtain ⟨v1, hv1⟩ := Ideal.mem_span_singleton'.1 hFF0
  have hX2ne := generator_ne_zero C1 E1
  have e1A : ∏ l, yA l ^ (∑ i ∈ c.C.xs, c.C.α i * a i l) =
      ⟨r1, hr1A1⟩ * algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l) := Subtype.ext (by
    push_cast [hyAK]; exact e1.trans (congrArg _ hX2def))
  have e2A : algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l) =
      ⟨r2, hr2A1⟩ * ∏ l, yA l ^ (∑ i ∈ c.C.xs, c.C.α i * a i l) := Subtype.ext (by
    push_cast [hyAK]; exact hX2def.symm.trans e2)
  have hβxs : ∀ m, β m ≠ 0 → m ∈ C1.xs := fun m hm => by
    rw [hC1xs]; by_contra hn; exact hβα m hm (c'.C.α_zero m hn)
  have hexp : ∀ l ∈ C1.xs, yA l ∈ q1 → β l = C1.α l := fun l hl hlq =>
    exponent_eq_of_associated_monomial C1 E1 yA (fun l _ => hyA l) hX2' hX2ne hl q1 hlq β hβxs ⟨r1, hr1A1⟩ ⟨r2, hr2A1⟩ e1A e2A
  have hunitT : ∀ l, β l ≠ C1.α l → IsUnit (C1.coord l) := by
    intro l hne
    have hl : l ∈ C1.xs := by
      by_contra hn
      exact hne (by rw [C1.α_zero l hn]; by_contra hb; exact hn (hβxs l hb))
    by_cases hN : IsUnitIn (localizationAt c'.A q') (y' l)
    · have hlN : l ∈ Nset := Finset.mem_filter.2 ⟨Finset.mem_univ _, hC1xs ▸ hl, hN⟩
      have hy0 : y' l ≠ 0 := hN.2.1
      have : yA l * ⟨(y' l)⁻¹, hyiA1 l hlN⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
      refine isUnit_of_isUnit_mk_definingEquation C1 ?_
      rw [← hyA l]
      exact (isUnit_iff_exists_inv.2 ⟨_, this⟩).map _
    · exfalso
      refine hne (hexp l hl ?_)
      by_contra hq
      apply hN
      rw [hR'1]
      exact isUnitIn_localizationAt_of_not_mem hq
  obtain ⟨wT, hwT, hmonT⟩ := exists_isUnit_prod_pow_eq_mul C1.coord β C1.α hunitT
  obtain ⟨l0, hl0β, hl0q⟩ := exists_ne_zero_mem_of_not_isUnitIn_prod_pow hq1 yA β (by rw [← hR'1]; exact hX1N)
  have hl0x : l0 ∈ C1.xs := by
    rw [hC1xs]; by_contra hn; exact hβα l0 hl0β (c'.C.α_zero l0 hn)
  have hα0 : 1 ≤ C1.α l0 := C1.α_pos l0 hl0x
  have htl : ∀ γ : Fin c'.n → ℕ, 1 ≤ γ l0 → (∏ l, C1.coord l ^ γ l) ∈ Ideal.span {C1.coord l0} := fun γ hγ => by
    rw [Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun l => C1.coord l ^ γ l) (Finset.mem_univ l0))
  let U1 := ∏ i ∈ c.C.xs, ũ i ^ c.C.α i
  have hmon1 : Φ1 c.C.monomial = (∏ l, C1.coord l ^ β l) * U1 := by
    have := prod_pow_eq_monomial_mul_prod c.C.xs c.C.α c.C.α_zero a (fun l => C1.coord l) ũ (fun i => Φ1 (c.C.coord i)) hΦt
    show Φ1 (∏ i, c.C.coord i ^ c.C.α i) = _
    rw [map_prod]; simp only [map_pow]; exact this
  have hpv : (F.p : S1) * (1 - v1) ∈ Ideal.span {C1.coord l0} := by
    have h3 : Φ1 (c.C.definingEquation F.p) = (F.p : S1) - Φ1 c.C.monomial * Φ1 c.C.g := by
      rw [definingEquation_eq, map_sub, map_mul, map_natCast]
    have h4 : C1.definingEquation F.p = (F.p : S1) - (∏ l, C1.coord l ^ C1.α l) * C1.g := definingEquation_eq C1
    rw [hmon1] at h3
    have e : (F.p : S1) * (1 - v1) = (∏ l, C1.coord l ^ β l) * (U1 * Φ1 c.C.g) -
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
    rw [map_prod E1.ι, map_prod (Ideal.Quotient.mk (Ideal.span {C1.definingEquation F.p}))]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_pow E1.ι, map_pow (Ideal.Quotient.mk (Ideal.span {C1.definingEquation F.p}))]
    by_cases hl : l ∈ C1.xs
    · rw [hyA l]
    · have hl0' : l ≠ l0 := fun h => hl (h ▸ hl0x)
      have : Zexp l = 0 := by simp only [Zexp, if_neg hl0', C1.α_zero l hl]
      rw [this, pow_zero, pow_zero]
  have hmem : (1 - aa) * ∏ l, yA l ^ Zexp l ∈
      (Ideal.span {algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l)}) ^ 1 := by
    refine (E1.modπ 1).2 _ ⟨d + yy * ∏ l, C1.coord l ^ Zexp l, ?_⟩
    rw [map_mul, map_sub, map_one, hZι, pow_one]
    have e : (1 : S1 ⧸ Ideal.span {C1.definingEquation F.p}) - E1.ι aa =
        Ideal.Quotient.mk _ (1 - v1) + Ideal.Quotient.mk _ (C1.monomial * yy) := by
      rw [← hyy, map_sub, map_one]; ring
    rw [e, ← hd, ← map_add, ← map_mul, ← hZt]
    congr 1; ring
  rw [pow_one, Ideal.mem_span_singleton'] at hmem
  obtain ⟨cc, hcc⟩ := hmem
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
  obtain ⟨h2, hh2⟩ := Ideal.Quotient.mk_surjective (E1.ι aa)
  have haa0 : ((aa : adjoinInv c'.A f) : K) ≠ 0 := coe_ne_zero_of_not_mem haa
  have hA2c := isNormalAffineChart_adjoinInv_and_spec_eq hA1c.1 aa.2 haa0
  letI alg2 : Algebra (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa : K)) := adjoinInvAlgebra (adjoinInv c'.A f) (aa : K)
  haveI : IsLocalization.Away aa (adjoinInv (adjoinInv c'.A f) (aa : K)) := isLocalization_away_adjoinInv aa.2 haa0
  obtain ⟨E2, L, hE2, hlift⟩ := exists_chartOfAffine_logLift_refine_away (A2 := adjoinInv (adjoinInv c'.A f) (aa : K)) hCN c.C C1 c.fch _ E1 jA Φ1 hΦ1 a
    (fun i hi l hl => ha0 i hi l (hC1xs ▸ hl)) ũ hũ hΦt wT hwT hmonT v1 hv1.symm aa h2 hh2.symm yy hyy
  have hA2sub : spec (adjoinInv (adjoinInv c'.A f) (aa : K)) ⊆ spec (adjoinInv c'.A f) := fun R2 hR2 => by
    rw [hA2c.2] at hR2; exact hR2.1
  have hspan2 : (Ideal.span {algebraMap c'.A (adjoinInv c'.A f) (∏ l, c'.xA l ^ c'.C.α l)}).map
      (algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa : K))) =
      Ideal.span {∏ l, algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa : K)) (yA l) ^
        (FrobeniusIdealRefinement.refine hpF.out hCN C1 h2).α l} := by
    rw [Ideal.map_span, Set.image_singleton, hX2', map_prod]
    simp only [map_pow]
    rfl
  have e : ((∏ l, algebraMap (adjoinInv c'.A f) (adjoinInv (adjoinInv c'.A f) (aa : K)) (yA l) ^ (FrobeniusIdealRefinement.refine hpF.out hCN C1 h2).α l :
      adjoinInv (adjoinInv c'.A f) (aa : K)) : K) = X2 := by
    rw [hX2def]
    push_cast
    exact Finset.prod_congr rfl fun l _ => by
      rw [show (FrobeniusIdealRefinement.refine hpF.out hCN C1 h2).α l = c'.C.α l from congrFun hC1α l]; rfl
  let c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U' :=
    { n := c'.n
      S := AdicCompletion (FrobeniusIdealRefinement.refinementIdeal C1 h2) (Localization.Away h2)
      C := FrobeniusIdealRefinement.refine hpF.out hCN C1 h2
      A := adjoinInv (adjoinInv c'.A f) (aa : K)
      chart := hA2c.1
      sub := fun R2 hR2 => c'.sub (hA1sub (hA2sub hR2))
      xA := fun l => algebraMap (adjoinInv c'.A f) _ (yA l)
      fch := ChartIdealCongruence.congrIdeal E2 hspan2
      hx := fun l => by
        show E2.ι _ = _
        rw [hE2, hyA l, refinementQuotientMap_mk, refine_coord]
      pi := fun R2 hR2 => by rw [c'.pi R2 (hA1sub (hA2sub hR2)), e] }
  have hle : c.A ≤ c''.A := hAA1.trans (le_adjoinInv _ _)
  refine ⟨c'', L, hle, ?_, fun x hx => le_adjoinInv _ _ (hTf' (Algebra.subset_adjoin (Finset.mem_coe.2
    (Finset.mem_union_right _ hx)))), fun a0 s hs => hlift a0 s hs, fun _ hg' => ?_, rfl, fun i => ?_, fun i => ?_,
    fun i => rfl⟩
  · show localizationAt c'.A q' ∈ spec (adjoinInv (adjoinInv c'.A f) (aa : K))
    rw [hA2c.2, hR'1]
    exact ⟨⟨q1, hq1, rfl⟩, isUnitIn_localizationAt_of_not_mem haa⟩
  · show refinementMap C1 h2 C1.g = 0; rw [hC1g, hg', map_zero, map_zero]
  · show i ∈ C1.xs ↔ i ∈ c'.C.xs; rw [hC1xs]
  · show C1.α i = c'.C.α i; rw [hC1α]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
