import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}
variable {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

namespace OrbitIdeal

theorem prod_pow_piSingle {B : Type*} [CommMonoid B] {n : ℕ} (f : Fin n → B) (i : Fin n) (a : ℕ) :
    ∏ k, f k ^ (Pi.single i a : Fin n → ℕ) k = f i ^ a := by
  rw [Finset.prod_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero]) (by simp),
    Pi.single_eq_same]

theorem sum_piSingle_mul {n : ℕ} (f : Fin n → ℤ) (i : Fin n) (a : ℕ) :
    ∑ k, (((Pi.single i a : Fin n → ℕ) k : ℕ) : ℤ) * f k = a * f i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (by simp),
    Pi.single_eq_same]

theorem exists_prod_pow_eq_mul_chartMap_monomial (D : NaturalChartAtPoint p F₀ N X' V R) (wX : D.S₁ → Fin (j + 1) → ℤ) (a : D.S₁ → ℕ) (s : Finset D.S₁)
    (hs : ∀ x ∈ s, (∃ i, x = D.G.ι₁ (D.c.C.coord i) ∧ wX x = D.𝒢.wt i) ∨ wX x = 0) :
    ∃ (A : Fin D.c.n → ℕ) (c : D.S₁), ∏ x ∈ s, x ^ a x = c * D.G.ι₁ (∏ i, D.c.C.coord i ^ A i) ∧
      ∑ i, (A i : ℤ) * D.𝒢.wt i (Fin.last j) = ∑ x ∈ s, (a x : ℤ) * wX x (Fin.last j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp, by simp⟩
  | insert x s hx ih =>
    obtain ⟨A, c, e1, e2⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert hx, Finset.sum_insert hx, e1, ← e2]
    rcases hs x (Finset.mem_insert_self _ _) with ⟨i, hi, hw⟩ | hw
    · refine ⟨A + Pi.single i (a x), c, ?_, ?_⟩
      · have hpr : ∏ k, D.c.C.coord k ^ (A + Pi.single i (a x) : Fin D.c.n → ℕ) k =
            (∏ k, D.c.C.coord k ^ A k) * D.c.C.coord i ^ a x := by
          simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
          rw [OrbitIdeal.prod_pow_piSingle]
        rw [hpr, map_mul, map_pow, ← hi]; ring
      · simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, hw]
        rw [OrbitIdeal.sum_piSingle_mul, add_comm]
    · exact ⟨A, x ^ a x * c, by ring, by rw [hw]; simp⟩

end OrbitIdeal

set_option maxHeartbeats 800000 in
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitIdeal in
theorem nonempty_orbitNaturalData (D : NaturalChartAtPoint p F₀ N X' V R)
    (xsR : ∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn R) {x : Subalgebra Λ K'} (hxR : x ≤ R)
    (had : IsOrbitAdaptedAt p (naturalGradedChart p D xsR) x) (M₀ : ℕ) (hM : 1 ≤ M₀) : Nonempty (OrbitNaturalData p D M₀) := by
  classical
  obtain ⟨⟨q, hq, hxq⟩, hhom, iν, Io, -, hxs, hIo, ν, hν, hd, -, hres, -⟩ := had
  change Ideal D.c.A at q
  change Fin D.c.n at iν
  change Finset (Fin D.c.n) at Io
  change D.c.Aˣ at ν
  change x = localizationAt D.c.A q at hxq
  change ∀ i, ((D.c.xA i : D.c.A) : K') ∈ X'.F.G.pc (D.𝒢.wt i) at hhom
  change D.c.C.xs ⊆ Io at hxs
  change ∀ i ∈ Io, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn x at hIo
  change (ν : D.c.A) = D.c.xA iν at hν
  change 1 ≤ D.𝒢.wt iν (Fin.last j) at hd
  change ∀ (l : Fin (j + 1) → ℤ) (a : D.c.A), (a : K') ∈ X'.F.G.pc l → ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : D.c.A),
      l₀ (Fin.last j) = 0 ∧ (c₀ : K') ∈ X'.F.G.pc l₀ ∧ a - c₀ * ((ν ^ k : D.c.Aˣ) : D.c.A) ∈ orbitIdeal D.c Io at hres
  subst hxq
  have hIq : orbitIdeal D.c Io ≤ q := by
    unfold orbitIdeal
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    by_contra h
    exact (hIo i hi).2 ((isUnitIn_localization_iff_not_mem hq _).2 h)
  have hU : ∀ a : D.c.A, a ∉ q → IsUnitIn R (a : K') := fun a ha =>
    let h := (isUnitIn_localization_iff_not_mem hq a).2 ha
    ⟨hxR h.1, h.2.1, hxR h.2.2⟩
  let E : D.S₁ →+* D.c.S ⧸ Ideal.span {D.c.C.definingEquation p} :=
    D.G.e.comp (D.G.φ.comp (Ideal.Quotient.mk (Ideal.span {D.G.FFn})))
  have hEι : ∀ s, E (D.G.ι₁ s) = Ideal.Quotient.mk _ s := D.G.he_s
  have hEg : IsUnit (E D.G.g) := D.G.loc.unit.map D.G.e
  have hEU : ∀ (y : D.S₁) (n : ℕ), E y - E D.G.g ^ n ∈ orbitIdealQuotient D.c Io → IsZeroSectionUnitAt p D y := fun y n h => by
    obtain ⟨a, ha, z, e⟩ := exists_not_mem_sub_toQuotient_eq_of_sub_unit_pow_mem D.c hxs hq hIq hEg n h
    exact ⟨a, hU a ha, z, e⟩
  let Xs : Finset D.S₁ := Io.image (fun i => D.G.ι₁ (D.c.C.coord i)) ∪ Finset.univ.image D.G.bv
  have hXt : ∀ i ∈ Io, D.G.ι₁ (D.c.C.coord i) ∈ Xs := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hXb : ∀ i, D.G.bv i ∈ Xs := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let wX : D.S₁ → Fin (j + 1) → ℤ := fun y =>
    if h : ∃ i, y = D.G.ι₁ (D.c.C.coord i) then D.𝒢.wt h.choose else 0
  have hwX : ∀ y, (∃ i, y = D.G.ι₁ (D.c.C.coord i) ∧ wX y = D.𝒢.wt i) ∨
      (wX y = 0 ∧ ¬ ∃ i, y = D.G.ι₁ (D.c.C.coord i)) := fun y => by
    by_cases h : ∃ i, y = D.G.ι₁ (D.c.C.coord i)
    · exact Or.inl ⟨h.choose, h.choose_spec, dif_pos h⟩
    · exact Or.inr ⟨dif_neg h, h⟩
  have htu : IsUnit (D.c.C.coord iν) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation D.c.C (by
    rw [← D.c.hx, ← hν]; exact ν.isUnit.map _)
  obtain ⟨t', ht'⟩ := htu.exists_right_inv
  have hνν : D.G.ι₁ (D.c.C.coord iν) * D.G.ι₁ t' = 1 := by rw [← map_mul, ht', map_one]
  set I₁ : Ideal D.S₁ := Ideal.span (Xs : Set D.S₁) ⊔ truncationIdeal p D M₀ with hI₁
  have hIS : ∀ s ∈ orbitIdealAmbient D.c Io, D.G.ι₁ s ∈ I₁ := by
    have hle : orbitIdealAmbient D.c Io ≤ I₁.comap D.G.ι₁ := by
      unfold orbitIdealAmbient
      rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Ideal.mem_sup_left (Ideal.subset_span (hXt i hi))
    exact fun s hs => hle hs
  have hxα : D.G.ι₁ D.c.C.monomial ∈ I₁ := hIS _ (prod_pow_exponent_mem_span_image D.c hxs D.c.C.coord)
  have hFn : D.G.FFn ∈ I₁ := Ideal.mem_sup_right (Ideal.subset_span (by simp))
  have hp : (p : D.S₁) ∈ I₁ := by
    refine (Ideal.span_le.2 ?_) (OrbitGrading.natCast_mem_span_monomial_naturalEquation p D)
    rintro _ (rfl | rfl)
    exacts [hxα, hFn]
  have hIQ : ∀ s, Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) s ∈ orbitIdealQuotient D.c Io → D.G.ι₁ s ∈ I₁ := fun s hs => by
    obtain ⟨s', hs', e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hs
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e)
    have hF : D.G.ι₁ (D.c.C.definingEquation p) ∈ I₁ := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation
      rw [map_sub, map_mul, map_natCast]
      exact Ideal.sub_mem _ hp (Ideal.mul_mem_right _ _ hxα)
    have e2 : s = s' - c * D.c.C.definingEquation p := by rw [hc]; ring
    rw [e2, map_sub, map_mul]
    exact Ideal.sub_mem _ (hIS _ hs') (Ideal.mul_mem_left _ _ hF)
  have hone : IsZeroSectionUnitAt p D 1 := hEU 1 0 (by rw [map_one, pow_zero, sub_self]; exact Ideal.zero_mem _)
  have h1R : IsUnitIn R ((1 : D.c.A) : K') := hU 1 fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  refine ⟨{ hg := hEU _ 1 (by rw [pow_one, sub_self]; exact Ideal.zero_mem _)
            Xs := Xs, wX := wX, hXs := ?_, ν := D.G.ι₁ (D.c.C.coord iν), ν' := D.G.ι₁ t', kν := 0, wν := D.𝒢.wt iν
            hνw := D.hι₁ _ _ (D.𝒢.ht iν), hd := hd
            hνinv := by rw [hνν, pow_zero, sub_self]; exact Ideal.zero_mem _
            hres := ?_, hEX := ?_, hmono := ?_ }⟩
  · intro y hy
    rcases hwX y with ⟨i, e, hw⟩ | ⟨hw, hn⟩
    · rw [hw, e]; exact D.hι₁ _ _ (D.𝒢.ht i)
    · rw [hw]
      rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨i, -, e⟩ := Finset.mem_image.1 h
        exact absurd ⟨i, e.symm⟩ hn
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
        exact D.hb0 i
  · intro l z hz
    obtain ⟨s, hs, h1⟩ := exists_homogeneous_sub_chartMap_mem D l z hz
    have h1' : z - D.G.ι₁ s ∈ I₁ := by
      refine (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_) : _ ≤ I₁) h1
      · rintro _ ⟨i, rfl⟩
        exact Ideal.mem_sup_left (Ideal.subset_span (hXb i))
      · rintro _ (rfl | rfl)
        exacts [hp, hxα]
    obtain ⟨a, ha, y, ey⟩ := D.hσ.2 l s hs 1
    obtain ⟨k, l₀, c₀, hl₀, hc₀, hk⟩ := hres l a ha
    obtain ⟨c', hc', ec⟩ := D.hσ.1 l₀ c₀ hc₀
    have hz1 : ((ν ^ k : D.c.Aˣ) : D.c.A) * D.c.xA iν ^ (-k).toNat = D.c.xA iν ^ k.toNat := by
      rw [← hν, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
        ← zpow_natCast, ← zpow_add]
      congr 2
      have := Int.toNat_sub_toNat_neg k
      omega
    have h2 : a * D.c.xA iν ^ (-k).toNat - c₀ * D.c.xA iν ^ k.toNat ∈ orbitIdeal D.c Io := by
      have := Ideal.mul_mem_right (D.c.xA iν ^ (-k).toNat) _ hk
      rwa [sub_mul, mul_assoc, hz1] at this
    have h3 := toQuotient_mem_orbitIdealQuotient D.c h2
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, D.c.hx, ← ec] at h3
    have h4 := Ideal.mul_mem_right (Ideal.Quotient.mk _ (D.c.C.coord iν) ^ (-k).toNat) _ (mk_monomial_mul_mem_orbitIdealQuotient D.c hxs y)
    rw [pow_one] at ey
    rw [← ey] at h4
    have h5 := hIQ (s * D.c.C.coord iν ^ (-k).toNat - c' * D.c.C.coord iν ^ k.toNat) (by
      have := Ideal.add_mem _ h3 h4
      rw [map_sub, map_mul, map_mul, map_pow, map_pow]
      convert this using 1
      ring)
    refine ⟨0, k.toNat, (-k).toNat, D.G.ι₁ c', l₀, hl₀, D.hι₁ _ _ hc', ?_⟩
    have h6 := Ideal.add_mem _ (Ideal.mul_mem_right (D.G.ι₁ (D.c.C.coord iν) ^ (-k).toNat) _ h1') h5
    rw [map_sub, map_mul, map_mul, map_pow, map_pow] at h6
    convert h6 using 1
    ring
  · intro y n e h
    have hle : I₁ ≤ (orbitIdealQuotient D.c Io).comap E := by
      refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · intro w hw
        show E w ∈ orbitIdealQuotient D.c Io
        rcases Finset.mem_union.1 hw with h | h
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
          rw [hEι]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, hi, rfl⟩)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
          rw [show E (D.G.bv i) = 0 from D.G.he_b i]; exact Ideal.zero_mem _
      · rintro _ (rfl | rfl)
        · show E _ ∈ orbitIdealQuotient D.c Io
          rw [map_pow, hEι]
          exact Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem _ (prod_pow_exponent_mem_span_image D.c hxs D.c.C.coord)) _ hM
        · show D.G.e (D.G.φ (Ideal.Quotient.mk _ D.G.FFn)) ∈ orbitIdealQuotient D.c Io
          rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero]
          exact Ideal.zero_mem _
    have h1 : E (D.G.g ^ e * (y - D.G.g ^ n)) ∈ orbitIdealQuotient D.c Io := hle h
    rw [map_mul, map_pow, map_sub, map_pow] at h1
    exact hEU y n ((Ideal.unit_mul_mem_iff_mem _ (hEg.pow e)).1 h1)
  · intro a kp kn
    obtain ⟨A, c, e1, e2⟩ := exists_prod_pow_eq_mul_chartMap_monomial p D wX a Xs fun y _ => (hwX y).imp id And.left
    have hpc : ∀ k : ℕ, ((D.c.xA iν : D.c.A) : K') ^ k ∈ X'.F.G.pc ((k : ℤ) • D.𝒢.wt iν) := fun k => by
      induction k with
      | zero => simpa using X'.F.G.one
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
        exact X'.F.G.mul _ _ _ _ ih (hhom iν)
    have hνq : D.c.xA iν ^ kn ∉ q := fun h =>
      hq.ne_top (Ideal.eq_top_of_isUnit_mem _ h (hν ▸ ν.isUnit.pow kn))
    have hνU : IsUnitIn R (((D.c.xA iν : D.c.A) : K') ^ kn) := by
      have := hU _ hνq
      rwa [SubmonoidClass.coe_pow] at this
    have hprod : ∏ k, D.c.C.coord k ^ (A + Pi.single iν kp : Fin D.c.n → ℕ) k =
        (∏ k, D.c.C.coord k ^ A k) * D.c.C.coord iν ^ kp := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [OrbitIdeal.prod_pow_piSingle]
    refine ⟨c * D.G.ι₁ t' ^ kn * D.G.ι₁ ((∏ k, D.c.C.coord k ^ (A + Pi.single iν kp : Fin D.c.n → ℕ) k) * 1),
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨A + Pi.single iν kp, 0, 1, one_mem_homogeneous_zero D,
        ⟨1, X'.F.G.one, h1R, 0, by simp⟩, ⟨(kn : ℤ) • D.𝒢.wt iν, _, hpc kn, hνU, ?_⟩, rfl⟩), 1, hone, ?_⟩
    · have e3 : (∑ i, (((A + Pi.single iν kp : Fin D.c.n → ℕ) i : ℕ) : ℤ) • D.𝒢.wt i + 0) (Fin.last j) =
          ∑ i, (A i : ℤ) * D.𝒢.wt i (Fin.last j) + kp * D.𝒢.wt iν (Fin.last j) := by
        rw [add_zero, Finset.sum_apply, ← OrbitIdeal.sum_piSingle_mul (fun k => D.𝒢.wt k (Fin.last j)) iν kp,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Nat.cast_add, add_mul]
      have e4 : ((kn : ℤ) • D.𝒢.wt iν) (Fin.last j) = kn * D.𝒢.wt iν (Fin.last j) := rfl
      refine e3.trans ?_
      rw [e4, e2]
      ring
    · rw [e1, hprod, mul_one, map_mul, map_pow]
      have hinv : D.G.ι₁ t' ^ kn * D.G.ι₁ (D.c.C.coord iν) ^ kn = 1 := by
        rw [← mul_pow, mul_comm, hνν, one_pow]
      have e0 : c * D.G.ι₁ t' ^ kn * (D.G.ι₁ (∏ k, D.c.C.coord k ^ A k) * D.G.ι₁ (D.c.C.coord iν) ^ kp) *
          D.G.ι₁ (D.c.C.coord iν) ^ kn - c * D.G.ι₁ (∏ i, D.c.C.coord i ^ A i) * D.G.ι₁ (D.c.C.coord iν) ^ kp * 1 = 0 := by
        linear_combination (c * D.G.ι₁ (∏ k, D.c.C.coord k ^ A k) * D.G.ι₁ (D.c.C.coord iν) ^ kp) * hinv
      rw [e0]; exact Ideal.zero_mem _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
