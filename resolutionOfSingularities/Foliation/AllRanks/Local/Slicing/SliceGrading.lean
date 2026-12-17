import Foliation.AllRanks.Local.Slicing.SliceRegularity
import Foliation.AllRanks.Local.Slicing.SecondGradingPartialResults

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Comp

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {ι : Type*} [Fintype ι]

def exponentClass (M1 : AddSubgroup (ι → ℤ)) (a : ι → ℤ) : (ι → ℤ) ⧸ M1 := a

theorem exponentClass_eq_iff (M1 : AddSubgroup (ι → ℤ)) (a b : ι → ℤ) : exponentClass M1 a = exponentClass M1 b ↔ a - b ∈ M1 :=
  QuotientAddGroup.eq_iff_sub_mem

theorem exponentClass_out (M1 : AddSubgroup (ι → ℤ)) (y : (ι → ℤ) ⧸ M1) : exponentClass M1 (Quotient.out y) = y :=
  QuotientAddGroup.out_eq' y

open Classical in

theorem eq_zero_of_sum_mul_laurentMonomial_eq_zero {K : IntermediateField k E} {z : ι → E} (hz : ∀ b, z b ≠ 0) {M1 : AddSubgroup (ι → ℤ)}
    (hK : ∀ c ∈ M1, laurentMonomial z c ∈ K)
    (hind : ∀ (s : Finset (ι → ℤ)), (∀ c ∈ s, ∀ c' ∈ s, c - c' ∈ M1 → c = c') →
      ∀ f : (ι → ℤ) → E, (∀ c ∈ s, f c ∈ K) → ∑ c ∈ s, f c * laurentMonomial z c = 0 → ∀ c ∈ s, f c = 0)
    {α : Type*} (L : Finset α) (x : α → ι → ℤ) (h : α → E) (hh : ∀ i ∈ L, h i ∈ K)
    (hsum : ∑ i ∈ L, h i * laurentMonomial z (x i) = 0) (v0 : ι → ℤ) :
    ∑ i ∈ L, (if x i - v0 ∈ M1 then h i * laurentMonomial z (x i) else 0) = 0 := by
  classical
  rw [← Finset.sum_filter]
  set Y := L.image (fun i => exponentClass M1 (x i)) with hY
  set S' := Y.image (fun y => (Quotient.out y : ι → ℤ)) with hS'
  set f : (ι → ℤ) → E := fun v => ∑ i ∈ L with exponentClass M1 (x i) = exponentClass M1 v, h i * laurentMonomial z (x i - v) with hfdef
  have hinj : Set.InjOn (fun y => (Quotient.out y : ι → ℤ)) ↑Y := fun y _ y' _ he => by
    have := congrArg (exponentClass M1) he
    exact (exponentClass_out M1 y).symm.trans (this.trans (exponentClass_out M1 y'))
  have hfK : ∀ v ∈ S', f v ∈ K := fun v _ => sum_mem fun i hi => K.mul_mem (hh i (Finset.mem_filter.1 hi).1)
      (hK _ ((exponentClass_eq_iff M1 _ _).1 (Finset.mem_filter.1 hi).2))
  have hfib : ∀ v, f v * laurentMonomial z v = ∑ i ∈ L with exponentClass M1 (x i) = exponentClass M1 v, h i * laurentMonomial z (x i) := fun v => by
    rw [hfdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← laurentMonomial_add hz, sub_add_cancel]
  have hS'sum : ∑ v ∈ S', f v * laurentMonomial z v = 0 := by
    rw [hS', Finset.sum_image hinj]
    simp_rw [hfib, exponentClass_out]
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
    exact hsum
  have hpw : ∀ c ∈ S', ∀ c' ∈ S', c - c' ∈ M1 → c = c' := by
    intro c hc c' hc' hm
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hc'
    have := (exponentClass_eq_iff M1 _ _).2 hm
    rw [exponentClass_out, exponentClass_out] at this
    rw [this]
  have hf0 := hind S' hpw f hfK hS'sum
  by_cases hYv : exponentClass M1 v0 ∈ Y
  · have hv : (Quotient.out (exponentClass M1 v0) : ι → ℤ) ∈ S' := Finset.mem_image_of_mem _ hYv
    have e : ∑ i ∈ L with x i - v0 ∈ M1, h i * laurentMonomial z (x i) =
        f (Quotient.out (exponentClass M1 v0)) * laurentMonomial z (Quotient.out (exponentClass M1 v0)) := by
      rw [hfib, exponentClass_out]
      exact Finset.sum_congr (Finset.filter_congr fun i _ => (exponentClass_eq_iff M1 _ _).symm) fun _ _ => rfl
    rw [e, hf0 _ hv, zero_mul]
  · refine Finset.sum_eq_zero fun i hi => absurd ?_ hYv
    obtain ⟨hiL, him⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image.2 ⟨i, hiL, (exponentClass_eq_iff M1 _ _).2 him⟩

end Comp

section Slice

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem sliceMapExtendByZero_neg {a : E} (ha : a ∈ P.chart.R) : P.sliceMapExtendByZero jH (-a) = -P.sliceMapExtendByZero jH a := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH ha, sliceMapExtendByZero_apply_of_mem_R P jH (neg_mem ha), ← map_neg]; rfl

theorem sliceMapExtendByZero_sub {a b : E} (ha : a ∈ P.chart.R) (hb : b ∈ P.chart.R) : P.sliceMapExtendByZero jH (a - b) = P.sliceMapExtendByZero jH a - P.sliceMapExtendByZero jH b := by
  rw [sub_eq_add_neg, sliceMapExtendByZero_add P jH ha (neg_mem hb), sliceMapExtendByZero_neg P jH hb, ← sub_eq_add_neg]

theorem zs_ne_zero' {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (b : Fin P.chart.r ⊕ Fin D.numBoundary) : scaledBoundary P.chart P.boundaryScale b ≠ 0 :=
  zs_ne_zero P.chart hP.1.isOfRationalType.2.1 (boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hP.1.satisfiesConditionsWithoutDensity)
    (fun b => (isUnitIn_ep P.chart hP.1.isOfRationalType.2.1 hP.2.2.1 hP.2.2.2.1.1 b).2.1) b

theorem sliceMapExtendByZero_ut_eq_zero (hj : P.IsSliceMap jH) {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.sliceMapExtendByZero jH P.sliceElement = 0 :=
  (sliceMapExtendByZero_eq_zero_iff_ut_dvd P jH hj (ut_mem_R P hP)).2 ⟨1, P.chart.R.one_mem, (mul_one _).symm⟩

theorem mem_fractions_sliceBaseRing_of_mem_sliceField {f : EH} (hf : f ∈ P.sliceField jH) : IsInFractionField (P.sliceBaseRing jH) f := by
  apply mem_fractions_of_mem_closure
  have h : f ∈ (P.sliceField jH).toSubfield := hf
  unfold SliceChoices.sliceField at h
  rw [IntermediateField.adjoin_toSubfield] at h
  have hsub : Set.range (algebraMap k EH) ∪ (P.sliceBaseRing jH : Set EH) = (P.sliceBaseRing jH : Set EH) :=
    Set.union_eq_right.2 (by rintro _ ⟨r, rfl⟩; exact (P.sliceBaseRing jH).algebraMap_mem r)
  rwa [hsub] at h

theorem mem_sliceBaseRing_of_mem_sliceScaledNormalization_of_mem_sliceField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {w : EH} (hw : w ∈ P.sliceScaledNormalization jH)
    (hwK : w ∈ P.sliceField jH) : w ∈ P.sliceBaseRing jH := by
  classical
  have h1 := hP.2.2.1
  have hzs := zs_ne_zero' P hP
  have hK : ∀ c ∈ P.gradingLattice, laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := fun c hc => (h1.2.2.2.2.1 c).2 hc
  have hk1 : P.sliceCoefficient ∈ D.K := hP.2.2.2.2.2.1
  obtain ⟨o, ho, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := mem_fractions_sliceBaseRing_of_mem_sliceField P jH hwK
  obtain ⟨α, hα, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 ha
  obtain ⟨β, hβ, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 hb
  have hoR : (o : E) ∈ P.chart.R := o.2
  have hmem : (β : E) * o - α ∈ scaledBoundaryNormalization P.chart P.boundaryScale :=
    sub_mem (mul_mem (mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P hβ) ho) (mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P hα)
  have hrel : P.sliceMapExtendByZero jH ((β : E) * o - α) = 0 := by
    rw [sliceMapExtendByZero_sub P jH (mul_mem β.2 hoR) α.2, sliceMapExtendByZero_mul P jH β.2 hoR, sliceMapExtendByZero_coe, sliceMapExtendByZero_coe, sliceMapExtendByZero_coe, hab]
    field_simp
    ring
  obtain ⟨v, hv, hve⟩ := exists_eq_ut_mul_of_sliceMapExtendByZero_eq_zero P jH hP hj hmem hrel
  obtain ⟨s, g, hg, hog⟩ := h1.2.2.2.2.2.2.1 o ho
  obtain ⟨t, γ, hγ, hvg⟩ := h1.2.2.2.2.2.2.1 v hv
  let x : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) ⊕ Option (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) :=
    Sum.elim id (fun q => q.elim 0 (· + P.sliceExponent))
  let cf : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) ⊕ Option (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → E :=
    Sum.elim (fun c => (β : E) * g c) (fun q => q.elim (-(α : E)) (fun e => -(P.sliceCoefficient * γ e)))
  have hcf : ∀ i ∈ s.disjSum (Finset.insertNone t), cf i ∈ D.K := by
    rintro (c | (_ | e)) hi
    · exact D.K.mul_mem hβ.2 (hg c (Finset.inl_mem_disjSum.1 hi)).1
    · exact D.K.neg_mem hα.2
    · have he : e ∈ t := by
        have := Finset.inr_mem_disjSum.1 hi
        exact Finset.some_mem_insertNone.1 this
      exact D.K.neg_mem (D.K.mul_mem hk1 (hγ e he).1)
  have hsum : ∑ i ∈ s.disjSum (Finset.insertNone t), cf i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (x i) = 0 := by
    rw [Finset.sum_disjSum, Finset.sum_insertNone]
    simp only [x, cf, Sum.elim_inl, Sum.elim_inr, Option.elim, id, laurentMonomial_zero', mul_one]
    have e1 : ∑ c ∈ s, (β : E) * g c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c = β * o := by
      rw [hog, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ e ∈ t, -(P.sliceCoefficient * γ e) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (e + P.sliceExponent) = -(P.sliceElement * v) := by
      rw [hvg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [laurentMonomial_add hzs]; simp only [SliceChoices.sliceElement]; ring
    rw [e1, e2]; linear_combination hve
  have hc := eq_zero_of_sum_mul_laurentMonomial_eq_zero hzs hK h1.2.2.2.2.2.1 _ x cf hcf hsum 0
  rw [Finset.sum_disjSum, Finset.sum_insertNone] at hc
  simp only [x, cf, Sum.elim_inl, Sum.elim_inr, Option.elim, id, sub_zero, laurentMonomial_zero', mul_one,
    P.gradingLattice.zero_mem, if_true] at hc
  set o0 := ∑ c ∈ s, (if c ∈ P.gradingLattice then g c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c else 0) with ho0
  set v0 := ∑ e ∈ t, (if e + P.sliceExponent ∈ P.gradingLattice then γ e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e else 0) with hv0
  have ho0O : o0 ∈ scaledBoundaryNormalization P.chart P.boundaryScale := sum_mem fun c hc => by
    split_ifs
    · exact (hg c hc).2
    · exact zero_mem _
  have ho0K : o0 ∈ D.K := sum_mem fun c hc => by
    split_ifs with hm
    · exact D.K.mul_mem (hg c hc).1 (hK c hm)
    · exact D.K.zero_mem
  have hv0O : v0 ∈ scaledBoundaryNormalization P.chart P.boundaryScale := sum_mem fun e he => by
    split_ifs
    · exact (hγ e he).2
    · exact zero_mem _
  have hrel0 : (β : E) * o0 - α = P.sliceElement * v0 := by
    have e1 : ∑ c ∈ s, (if c ∈ P.gradingLattice then (β : E) * g c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c else 0) = β * o0 := by
      rw [ho0, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    have e2 : ∑ e ∈ t, (if e + P.sliceExponent ∈ P.gradingLattice then -(P.sliceCoefficient * γ e) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (e + P.sliceExponent) else 0) =
        -(P.sliceElement * v0) := by
      rw [hv0, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rw [laurentMonomial_add hzs]; simp only [SliceChoices.sliceElement]; ring
      · ring
    rw [e1, e2] at hc
    linear_combination hc
  have ho0R : o0 ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP ho0O
  have hj0 := congrArg (P.sliceMapExtendByZero jH) hrel0
  rw [sliceMapExtendByZero_sub P jH (mul_mem β.2 ho0R) α.2, sliceMapExtendByZero_mul P jH β.2 ho0R, sliceMapExtendByZero_mul P jH (ut_mem_R P hP) (scaledBoundaryNormalization_le_R P hP hv0O),
    sliceMapExtendByZero_ut_eq_zero P jH hj hP, zero_mul, sliceMapExtendByZero_coe, sliceMapExtendByZero_coe, sub_eq_zero] at hj0
  have hw0 : jH o = P.sliceMapExtendByZero jH o0 := by
    rw [hab, div_eq_iff hb0, mul_comm, hj0]
  rw [hw0]
  exact (mem_sliceBaseRing_iff P jH).2 ⟨⟨o0, ho0R⟩, ⟨ho0R, ho0K⟩, (sliceMapExtendByZero_apply_of_mem_R P jH ho0R).symm⟩

theorem eq_zero_of_sum_mul_laurentMonomial_zb_eq_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ))
    (hs : ∀ c ∈ s, ∀ c' ∈ s, c - c' ∈ P.gradingLattice → c = c') (f : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH)
    (hf : ∀ c ∈ s, f c ∈ P.sliceField jH) (hsum : ∑ c ∈ s, f c * laurentMonomial (P.sliceScaledBoundary jH) c = 0) : ∀ c ∈ s, f c = 0 := by
  classical
  have h1 := hP.2.2.1
  have hzs := zs_ne_zero' P hP
  have hzb := zb_ne_zero P jH hP hj
  have hK : ∀ c ∈ P.gradingLattice, laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := fun c hc => (h1.2.2.2.2.1 c).2 hc
  have hk1 : P.sliceCoefficient ∈ D.K := hP.2.2.2.2.2.1

  have hfr : ∀ c ∈ s, IsInFractionField (P.sliceBaseRing jH) (f c) := fun c hc => mem_fractions_sliceBaseRing_of_mem_sliceField P jH (hf c hc)
  choose! a ha b hb hb0 hab using hfr
  set B := ∏ c ∈ s, b c with hB
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 hb0
  set g : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH := fun c => a c * ∏ c' ∈ s.erase c, b c' with hgdef
  have hgf : ∀ c ∈ s, g c = f c * B := fun c hc => by
    rw [hgdef, hab c hc, hB, ← Finset.mul_prod_erase s b hc]
    field_simp [hb0 c hc]
  have hgO : ∀ c ∈ s, g c ∈ P.sliceBaseRing jH := fun c hc =>
    mul_mem (ha c hc) (prod_mem fun c' hc' => hb c' (Finset.mem_of_mem_erase hc'))
  have hgsum : ∑ c ∈ s, g c * laurentMonomial (P.sliceScaledBoundary jH) c = 0 := by
    rw [Finset.sum_congr rfl fun c hc => by rw [hgf c hc]]
    have : ∑ c ∈ s, f c * B * laurentMonomial (P.sliceScaledBoundary jH) c = B * ∑ c ∈ s, f c * laurentMonomial (P.sliceScaledBoundary jH) c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, hsum, mul_zero]
  suffices hg0 : ∀ c ∈ s, g c = 0 by
    intro c hc
    have := hgf c hc
    rw [hg0 c hc] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hB0

  have hlift : ∀ c ∈ s, ∃ α : P.chart.R, (α : E) ∈ chartIntersectBase P.chart ∧ jH α = g c := fun c hc => (mem_sliceBaseRing_iff P jH).1 (hgO c hc)
  choose! α hα hαg using hlift

  set d : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ := fun b => ∑ c ∈ s, ((c b).natAbs : ℤ) with hd
  have hdn : ∀ c ∈ s, ∀ b, 0 ≤ (c + d) b := fun c hc b => by
    simp only [hd, Pi.add_apply]
    have h2 : ((c b).natAbs : ℤ) ≤ ∑ c' ∈ s, ((c' b).natAbs : ℤ) :=
      Finset.single_le_sum (f := fun c' => ((c' b).natAbs : ℤ)) (fun _ _ => Int.natCast_nonneg _) hc
    have h3 : -(c b) ≤ ((c b).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs _
    linarith
  have hmR : ∀ c ∈ s, laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c + d) ∈ P.chart.R := fun c hc => (laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg P jH hP _ (hdn c hc)).2.1
  set o := ∑ c ∈ s, (α c : E) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c + d) with hodef
  have ho : o ∈ scaledBoundaryNormalization P.chart P.boundaryScale :=
    sum_mem fun c hc => mul_mem (mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (hα c hc)) (laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg P jH hP _ (hdn c hc)).1
  have hjo : P.sliceMapExtendByZero jH o = 0 := by
    rw [hodef, sliceMapExtendByZero_sum P jH _ _ (fun c hc => mul_mem (α c).2 (hmR c hc))]
    have : ∑ c ∈ s, P.sliceMapExtendByZero jH ((α c : E) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c + d)) =
        laurentMonomial (P.sliceScaledBoundary jH) d * ∑ c ∈ s, g c * laurentMonomial (P.sliceScaledBoundary jH) c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [sliceMapExtendByZero_mul P jH (α c).2 (hmR c hc), sliceMapExtendByZero_coe, hαg c hc, (laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg P jH hP _ (hdn c hc)).2.2, laurentMonomial_add hzb]
      ring
    rw [this, hgsum, mul_zero]
  obtain ⟨v, hv, hov⟩ := exists_eq_ut_mul_of_sliceMapExtendByZero_eq_zero P jH hP hj ho hjo
  obtain ⟨t, γ, hγ, hvg⟩ := h1.2.2.2.2.2.2.1 v hv
  intro c0 hc0
  let x : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) ⊕ (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) :=
    Sum.elim (· + d) (· + P.sliceExponent)
  let cf : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) ⊕ (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → E :=
    Sum.elim (fun c => (α c : E)) (fun e => -(P.sliceCoefficient * γ e))
  have hcf : ∀ i ∈ s.disjSum t, cf i ∈ D.K := by
    rintro (c | e) hi
    · exact (hα c (Finset.inl_mem_disjSum.1 hi)).2
    · exact D.K.neg_mem (D.K.mul_mem hk1 (hγ e (Finset.inr_mem_disjSum.1 hi)).1)
  have hsumL : ∑ i ∈ s.disjSum t, cf i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (x i) = 0 := by
    rw [Finset.sum_disjSum]
    simp only [x, cf, Sum.elim_inl, Sum.elim_inr]
    have e2 : ∑ e ∈ t, -(P.sliceCoefficient * γ e) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (e + P.sliceExponent) = -(P.sliceElement * v) := by
      rw [hvg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [laurentMonomial_add hzs]; simp only [SliceChoices.sliceElement]; ring
    rw [e2, ← hodef, hov]; ring
  have hc := eq_zero_of_sum_mul_laurentMonomial_eq_zero hzs hK h1.2.2.2.2.2.1 _ x cf hcf hsumL (c0 + d)
  rw [Finset.sum_disjSum] at hc
  simp only [x, cf, Sum.elim_inl, Sum.elim_inr] at hc
  have hc2 : (∑ c ∈ s, (if c + d - (c0 + d) ∈ P.gradingLattice then (α c : E) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c + d) else 0)) +
      ∑ e ∈ t, (if e + P.sliceExponent - (c0 + d) ∈ P.gradingLattice then -(P.sliceCoefficient * γ e) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (e + P.sliceExponent) else 0) = 0 := hc
  clear hc
  have hs1 : ∑ c ∈ s, (if c + d - (c0 + d) ∈ P.gradingLattice then (α c : E) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c + d) else 0) =
      (α c0 : E) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c0 + d) := by
    rw [Finset.sum_eq_single c0]
    · rw [sub_self, if_pos P.gradingLattice.zero_mem]
    · intro c hc hne
      rw [if_neg]
      intro hm
      apply hne
      apply hs c hc c0 hc0
      rwa [add_sub_add_right_eq_sub] at hm
    · intro h; exact absurd hc0 h
  set W := ∑ e ∈ t, (if e + P.sliceExponent - (c0 + d) ∈ P.gradingLattice then γ e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e else 0) with hW
  have hWO : W ∈ scaledBoundaryNormalization P.chart P.boundaryScale := sum_mem fun e he => by
    split_ifs
    · exact (hγ e he).2
    · exact zero_mem _
  have hrel : (α c0 : E) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (c0 + d) = P.sliceElement * W := by
    rw [hs1] at hc2
    have e2 : ∑ e ∈ t, (if e + P.sliceExponent - (c0 + d) ∈ P.gradingLattice then -(P.sliceCoefficient * γ e) * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (e + P.sliceExponent) else 0) =
        -(P.sliceElement * W) := by
      rw [hW, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · rw [laurentMonomial_add hzs]; simp only [SliceChoices.sliceElement]; ring
      · ring
    rw [e2] at hc2
    linear_combination hc2
  have hj0 := congrArg (P.sliceMapExtendByZero jH) hrel
  rw [sliceMapExtendByZero_mul P jH (α c0).2 (hmR c0 hc0), sliceMapExtendByZero_mul P jH (ut_mem_R P hP) (scaledBoundaryNormalization_le_R P hP hWO),
    sliceMapExtendByZero_ut_eq_zero P jH hj hP, zero_mul, sliceMapExtendByZero_coe, hαg c0 hc0, (laurentMonomial_zs_mem_scaledBoundaryNormalization_of_nonneg P jH hP _ (hdn c0 hc0)).2.2] at hj0
  exact (mul_eq_zero.1 hj0).resolve_right (laurentMonomial_ne_zero hzb _)

end Slice

end Foliation.AllRanks.Local.Slicing
