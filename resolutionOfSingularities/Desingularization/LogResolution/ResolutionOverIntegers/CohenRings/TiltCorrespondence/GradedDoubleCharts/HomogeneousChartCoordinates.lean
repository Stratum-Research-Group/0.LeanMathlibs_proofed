import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartCoordinateProducts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartCoordinateWeights
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PBasisShear
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PBasisShear
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity MvPolynomial
universe u

section
variable {p : ℕ} {n : ℕ} {S : Type*} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : ℕ}

theorem mul_mem_homogeneous (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C j) {l l' : Fin j → ℤ} {s s' : S} (hs : s ∈ 𝒢.𝒜 l)
    (hs' : s' ∈ 𝒢.𝒜 l') : s * s' ∈ 𝒢.𝒜 (l + l') := by
  refine 𝒢.closed _ _ (fun M => ?_)
  letI := 𝒢.graded M
  have h : Ideal.Quotient.mk (C.completionIdeal ^ M) s * Ideal.Quotient.mk (C.completionIdeal ^ M) s' ∈
      (𝒢.𝒜 (l + l')).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom :=
    SetLike.mul_mem_graded (A := fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom) (i := l) (j := l')
      (AddSubgroup.mem_map.2 ⟨s, hs, rfl⟩) (AddSubgroup.mem_map.2 ⟨s', hs', rfl⟩)
  obtain ⟨s'', hs'', e⟩ := AddSubgroup.mem_map.1 h
  refine ⟨s'', hs'', ?_⟩
  have e' : Ideal.Quotient.mk (C.completionIdeal ^ M) (s * s') = Ideal.Quotient.mk (C.completionIdeal ^ M) s'' := by
    rw [map_mul]; exact e.symm
  exact Ideal.Quotient.eq.1 e'
end

section
variable {T : Type*} [DecidableEq T] {r : ℕ} {I : Finset (Fin r)} {J : Finset T} (μ : {i // i ∈ I} ≃ {l // l ∈ J})

theorem chartCoordValue_mem_of_mul_mem {S : Type*} [CommRing S] {j : ℕ} (𝒜 : (Fin j → ℤ) → AddSubgroup S)
    (hmul : ∀ {l l' : Fin j → ℤ} {s s' : S}, s ∈ 𝒜 l → s' ∈ 𝒜 l' → s * s' ∈ 𝒜 (l + l'))
    (t : T → S) (z : Fin r → S) (wt : T → Fin j → ℤ) (wz : Fin r → Fin j → ℤ) (ht : ∀ l, t l ∈ 𝒜 (wt l))
    (hz : ∀ i, z i ∈ 𝒜 (wz i)) (v : Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ t z v ∈ 𝒜 (productCoordWeights μ wt wz v) := by
  rcases v with i | l | i
  · by_cases hi : i ∈ I
    · simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, productCoordWeights, dif_pos hi]; exact hmul (ht _) (hz i)
    · simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, productCoordWeights, dif_neg hi]; exact hz i
  · exact ht _
  · exact hz _

theorem shear_coordIndexEquiv [Fintype T] {A : Type*} [CommRing A] (t : T ⊕ Fin r → A) (v : Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}) :
    shear μ t (coordIndexEquiv J μ v) = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => t (Sum.inl l)) (fun i => t (Sum.inr i)) v := by
  rcases v with i | l | i
  · by_cases h : i ∈ I
    · simp [shear, coordIndexEquiv, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, h]
    · simp [shear, coordIndexEquiv, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, h]
  · simp [shear, coordIndexEquiv, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, l.2]
  · simp [shear, coordIndexEquiv, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue]
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]

theorem exists_homogeneousZariskiChart_chartCoordValue {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X)
    {n₁ r : ℕ} (σ' : Fin zc.n ≃ Fin n₁ ⊕ Fin r) {I : Finset (Fin r)} {J : Finset (Fin n₁)}
    (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (α : Fin r → ℕ) (α₁ : Fin n₁ → ℕ)
    (hzh : F.G.IsHomogeneous zc.A ∧ ∃ 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) zc.C j,
      (∀ i ∈ zc.C.xs, ((zc.xA i : zc.A) : K) ∈ F.G.pc (𝒢.wt i)) ∧
      (∀ i, ((zc.xA (σ'.symm (Sum.inr i)) : zc.A) : K) ∈ F.G.pc (𝒢.wt (σ'.symm (Sum.inr i)))) ∧
      IsGradedChartMap 𝒢 F.G zc.A (zc.C.definingEquation p) zc.fch.ι)
    (hαo : ∀ l l', σ' l = Sum.inl l' → zc.C.α l = α₁ l') (hαn : ∀ l i, σ' l = Sum.inr i → zc.C.α l = 0)
    (hαm : ∀ i (hi : i ∈ I), α₁ (μ ⟨i, hi⟩).1 = α i) (hα1 : ∀ i, 1 ≤ α i) (hr : 0 < r)
    (hunit : ∀ i, IsUnit (zc.xA (σ'.symm (Sum.inr i))))
    (hunitJ : ∀ l, l ∉ J → α₁ l ≠ 0 → IsUnit (zc.xA (σ'.symm (Sum.inl l))))
    (hpi : ∀ R ∈ spec zc.A, pullback F.X F.π R = spanIn R {(∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ
      (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inl l))) (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inr i))) (Sum.inl i) ^ α i)}) :
    ∃ zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc₂ ∧ zc₂.A = zc.A ∧
      ∃ σ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I},
        (∀ k, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₂ k = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inl l)))
          (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inr i))) (σ k)) ∧
        (∀ k, k ∈ zc₂.C.xs ↔ ∃ i, σ k = Sum.inl i) ∧ (∀ k i, σ k = Sum.inl i → zc₂.C.α k = α i) ∧
        ∃ e : zc.S ≃+* zc₂.S, (∀ k, zc₂.C.coord k = e (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => zc.C.coord (σ'.symm (Sum.inl l)))
            (fun i => zc.C.coord (σ'.symm (Sum.inr i))) (σ k))) ∧
          ∀ (a : zc.A) (a₂ : zc₂.A) (s : zc.S), (a₂ : K) = (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s →
            zc₂.fch.ι a₂ = Ideal.Quotient.mk _ (e s) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hinv, 𝒢, hxs, hzw, hmap1, hmap2⟩ := hzh
  let Tt : Fin n₁ → zc.S := fun l => zc.C.coord (σ'.symm (Sum.inl l))
  let Zt : Fin r → zc.S := fun i => zc.C.coord (σ'.symm (Sum.inr i))
  let TA : Fin n₁ → zc.A := fun l => zc.xA (σ'.symm (Sum.inl l))
  let ZA : Fin r → zc.A := fun i => zc.xA (σ'.symm (Sum.inr i))
  have hFFcc : zc.C.definingEquation p ∈ zc.C.completionIdeal := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hjac : zc.C.definingEquation p ∈ (⊥ : Ideal zc.S).jacobson := by
    haveI : IsAdicComplete zc.C.completionIdeal zc.S := zc.C.complete
    exact IsAdicComplete.le_jacobson_bot zc.C.completionIdeal hFFcc
  have hSunit : ∀ (a : zc.A) (s : zc.S), IsUnit a → zc.fch.ι a = Ideal.Quotient.mk _ s → IsUnit s := by
    intro a s ha hs
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {zc.C.definingEquation p}) s) := by rw [← hs]; exact ha.map _
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hv
    have hm : s * s' - 1 ∈ (⊥ : Ideal zc.S).jacobson :=
      Ideal.span_le.2 (Set.singleton_subset_iff.2 hjac) hv
    have h1 := (Ideal.mem_jacobson_bot.1 hm) 1
    rw [mul_one, sub_add_cancel] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hZt : ∀ i, IsUnit (Zt i) := fun i => hSunit _ _ (hunit i) (zc.hx _)
  have hTt : ∀ l, l ∉ J → α₁ l ≠ 0 → IsUnit (Tt l) := fun l hl ha => hSunit _ _ (hunitJ l hl ha) (zc.hx _)
  have hprodOld : ∀ {R : Type u} [CommMonoid R] (f : Fin zc.n → R),
      ∏ i, f i ^ zc.C.α i = ∏ l, f (σ'.symm (Sum.inl l)) ^ α₁ l := by
    intro R _ f
    rw [← Equiv.prod_comp σ'.symm, Fintype.prod_sum_type]
    have a1 : ∀ l, zc.C.α (σ'.symm (Sum.inl l)) = α₁ l := fun l => hαo _ _ (by simp)
    have a2 : ∀ i, zc.C.α (σ'.symm (Sum.inr i)) = 0 := fun i => hαn _ i (by simp)
    simp only [a1, a2, pow_zero, Finset.prod_const_one, mul_one]
  have hWu : IsUnit (∏ i, Zt i ^ α i) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => (hZt i).pow _)
  have hJu : IsUnit (∏ l ∈ Jᶜ, Tt l ^ α₁ l) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun l hl => by
      by_cases h0 : α₁ l = 0
      · rw [h0, pow_zero]; exact isUnit_one
      · exact (hTt l (Finset.mem_compl.1 hl) h0).pow _)
  have hWA : IsUnit (∏ i, ZA i ^ α i) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => (hunit i).pow _)
  have hJA : IsUnit (∏ l ∈ Jᶜ, TA l ^ α₁ l) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun l hl => by
      by_cases h0 : α₁ l = 0
      · rw [h0, pow_zero]; exact isUnit_one
      · exact (hunitJ l (Finset.mem_compl.1 hl) h0).pow _)
  let W : zc.Sˣ := hWu.unit
  let u : zc.S := (∏ l ∈ Jᶜ, Tt l ^ α₁ l) * ((W⁻¹ : zc.Sˣ) : zc.S)
  have hu : IsUnit u := hJu.mul (Units.isUnit _)
  let Xn : zc.S := ∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ Tt Zt (Sum.inl i) ^ α i
  have hxαold : zc.C.monomial = ∏ l, Tt l ^ α₁ l := hprodOld (fun i => zc.C.coord i)
  have hxα : zc.C.monomial = Xn * u := by
    have h := prod_chartCoordValue_pow_mul_inv_unit μ Tt Zt α α₁ 1 hαm W hWu.unit_spec
    simp only [one_mul, mul_one] at h
    rw [hxαold, ← h]
  let V := Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}
  let eι : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let τ₂ : MvPolynomial (Fin (Fintype.card V)) ℤ →+* zc.S :=
    MvPolynomial.eval₂Hom (Int.castRingHom zc.S) (fun k => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ Tt Zt (eι.symm k))
  have hτX : ∀ k, τ₂ (X k) = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ Tt Zt (eι.symm k) := fun k => by simp [τ₂]
  let α₂ : Fin (Fintype.card V) → ℕ := fun k => Sum.elim α (fun _ => 0) (eι.symm k)
  have hX2 : ∏ k, τ₂ (X k) ^ α₂ k = Xn := by
    simp only [hτX, α₂]; exact prod_chartCoordValue_pow_sumElim_zero μ eι.symm Tt Zt α
  have hcc : Ideal.span {(p : zc.S), Xn} = zc.C.completionIdeal := by
    show Ideal.span {(p : zc.S), Xn} = Ideal.span {(p : zc.S), zc.C.monomial}
    rw [hxα, Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_right_unit hu]
  have hpb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p (fun k => Ideal.Quotient.mk (Ideal.span {(p : zc.S)}) (τ₂ (X k))) := by
    have h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PBasisShear.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : zc.S)}) (zc.C.τ (X i))) := (isPBasis_fin_iff _).1 zc.C.fpair.2.2
    have h1 := isPBasis_comp_equiv h0 σ'.symm
    have h2 := isPBasis_shear_of_isUnit μ h1 (fun i => (hZt i).map (Ideal.Quotient.mk (Ideal.span {(p : zc.S)})))
    have h3 := isPBasis_comp_equiv h2 (coordIndexEquiv J μ)
    have h4 := isPBasis_comp_equiv h3 eι.symm
    refine (isPBasis_fin_iff _).2 (isPBasis_congr (fun k => ?_) h4)
    rw [hτX, map_chartCoordValue]
    exact shear_coordIndexEquiv μ _ _
  let C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p (Fintype.card V) zc.S :=
    { xs := Finset.univ.filter (fun k => ∃ i, eι.symm k = Sum.inl i)
      xs_ne := ⟨eι (Sum.inl ⟨0, hr⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨0, hr⟩, by simp⟩⟩
      τ := τ₂
      fpair := ⟨zc.C.fpair.1, zc.C.fpair.2.1, hpb⟩
      noeth := zc.C.noeth
      α := α₂
      α_pos := fun k hk => by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hk).2
        show 1 ≤ Sum.elim α (fun _ => 0) (eι.symm k)
        rw [hi]; exact hα1 i
      α_zero := fun k hk => by
        show Sum.elim α (fun _ => 0) (eι.symm k) = 0
        cases h : eι.symm k with
        | inl i => exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, h⟩) hk
        | inr w => rfl
      g := zc.C.g * (∏ l ∈ Jᶜ, Tt l ^ α₁ l) * ((W⁻¹ : zc.Sˣ) : zc.S)
      complete := by
        have h : Ideal.span {(p : zc.S), ∏ k, τ₂ (X k) ^ α₂ k} = zc.C.completionIdeal := by rw [hX2, hcc]
        rw [h]; exact zc.C.complete }
  have hC₂xα : C₂.monomial = Xn := hX2
  have hC₂cc : C₂.completionIdeal = zc.C.completionIdeal := by
    show Ideal.span {(p : zc.S), C₂.monomial} = _
    rw [hC₂xα, hcc]
  have hFFeq : C₂.definingEquation p = zc.C.definingEquation p := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation
    rw [hC₂xα]
    congr 1
    show Xn * (zc.C.g * (∏ l ∈ Jᶜ, Tt l ^ α₁ l) * ((W⁻¹ : zc.Sˣ) : zc.S)) = zc.C.monomial * zc.C.g
    rw [hxαold]
    exact prod_chartCoordValue_pow_mul_inv_unit μ Tt Zt α α₁ zc.C.g hαm W hWu.unit_spec
  have hFFs : Ideal.span {zc.C.definingEquation p} = Ideal.span {C₂.definingEquation p} := by rw [hFFeq]
  let eq := Ideal.quotEquivOfEq hFFs
  have heqmk : ∀ s, eq (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := fun s => Ideal.quotEquivOfEq_mk hFFs s
  let ι₂ : zc.A →+* zc.S ⧸ Ideal.span {C₂.definingEquation p} := eq.toRingHom.comp zc.fch.ι
  have hι₂ : ∀ a, ι₂ a = eq (zc.fch.ι a) := fun _ => rfl
  have hsymm : ∀ a, zc.fch.ι a = eq.symm (ι₂ a) := fun a => by rw [hι₂, RingEquiv.symm_apply_apply]
  have heqsymm : ∀ s, eq.symm (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := fun s =>
    eq.injective (by rw [RingEquiv.apply_symm_apply, heqmk])
  let xA₂ : Fin (Fintype.card V) → zc.A := fun k => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA (eι.symm k)
  have hι₂x : ∀ k, ι₂ (xA₂ k) = Ideal.Quotient.mk _ (C₂.coord k) := fun k => by
    rw [hι₂]
    show eq (zc.fch.ι (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA (eι.symm k))) = Ideal.Quotient.mk _ (τ₂ (X k))
    rw [map_chartCoordValue, hτX, ← heqmk, map_chartCoordValue μ (Ideal.Quotient.mk (Ideal.span {zc.C.definingEquation p})) Tt Zt]
    congr 1
    simp only [TA, ZA, Tt, Zt, zc.hx]
  have hxA : (∏ k, xA₂ k ^ α₂ k) = ∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA (Sum.inl i) ^ α i := prod_chartCoordValue_pow_sumElim_zero μ eι.symm TA ZA α
  let WA : zc.Aˣ := hWA.unit
  let vA : zc.A := (∏ l ∈ Jᶜ, TA l ^ α₁ l) * ((WA⁻¹ : zc.Aˣ) : zc.A)
  have hAeq : ∏ i, zc.xA i ^ zc.C.α i = (∏ k, xA₂ k ^ α₂ k) * vA := by
    rw [hprodOld (fun i => zc.xA i), hxA]
    have h := prod_chartCoordValue_pow_mul_inv_unit μ TA ZA α α₁ 1 hαm WA hWA.unit_spec
    simp only [one_mul, mul_one] at h
    exact h.symm
  have hv : ∀ w, ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA w : zc.A) : K) = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inl l)))
      (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inr i))) w := fun w => map_chartCoordValue μ zc.A.val.toRingHom TA ZA w
  let fch₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C₂ zc.A (Ideal.span {∏ k, xA₂ k ^ C₂.α k}) :=
    { ι := ι₂
      hπ := by
        rw [Ideal.map_span, Set.image_singleton, map_prod]
        simp only [map_pow, hι₂x]
        show _ = Ideal.span {Ideal.Quotient.mk _ (∏ k, C₂.coord k ^ C₂.α k)}
        rw [map_prod]; simp only [map_pow]
      modπ := fun m => ⟨fun s => by
          obtain ⟨r', y, h⟩ := (zc.fch.modπ m).1 s
          refine ⟨r', u ^ m * y, ?_⟩
          have h' := congrArg eq h
          rw [map_sub, heqmk, heqmk] at h'
          rw [hι₂, h', hxα, hC₂xα]
          congr 1; ring,
        fun r' ⟨y, h⟩ => by
          have h' : zc.fch.ι r' = Ideal.Quotient.mk _ (zc.C.monomial ^ m * (((hu.unit⁻¹ : zc.Sˣ) : zc.S) ^ m * y)) := by
            rw [hsymm, h, heqsymm, hC₂xα, hxα]
            congr 1
            have e1 : u * ((hu.unit⁻¹ : zc.Sˣ) : zc.S) = 1 := hu.mul_val_inv
            calc Xn ^ m * y = Xn ^ m * (u * ((hu.unit⁻¹ : zc.Sˣ) : zc.S)) ^ m * y := by rw [e1, one_pow, mul_one]
              _ = (Xn * u) ^ m * (((hu.unit⁻¹ : zc.Sˣ) : zc.S) ^ m * y) := by ring
          have hr' := (zc.fch.modπ m).2 r' ⟨_, h'⟩
          refine Ideal.pow_right_mono ?_ m hr'
          rw [Ideal.span_singleton_le_span_singleton]
          exact ⟨vA, hAeq⟩⟩ }
  have hK : ((∏ k, xA₂ k ^ C₂.α k : zc.A) : K) = ∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inl l)))
      (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (σ'.symm (Sum.inr i))) (Sum.inl i) ^ α i := by
    show ((∏ k, xA₂ k ^ α₂ k : zc.A) : K) = _
    rw [hxA]
    rw [show ((∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA (Sum.inl i) ^ α i : zc.A) : K) = zc.A.val (∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA (Sum.inl i) ^ α i) from rfl,
      map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, ← hv]; rfl
  let zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X :=
    { n := Fintype.card V
      S := zc.S
      C := C₂
      A := zc.A
      chart := zc.chart
      sub := zc.sub
      xA := xA₂
      fch := fch₂
      hx := hι₂x
      pi := fun R hR => by rw [hK]; exact hpi R hR }
  have hμxs : ∀ i (h : i ∈ I), σ'.symm (Sum.inl (μ ⟨i, h⟩).1) ∈ zc.C.xs := fun i h => by
    by_contra hn
    have h0 := zc.C.α_zero _ hn
    rw [hαo (σ'.symm (Sum.inl (μ ⟨i, h⟩).1)) (μ ⟨i, h⟩).1 (by simp), hαm i h] at h0
    have := hα1 i; omega
  let wt₂ : Fin (Fintype.card V) → Fin j → ℤ := fun k =>
    productCoordWeights μ (fun l => 𝒢.wt (σ'.symm (Sum.inl l))) (fun i => 𝒢.wt (σ'.symm (Sum.inr i))) (eι.symm k)
  let 𝒢₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C₂ j :=
    { 𝒜 := 𝒢.𝒜
      graded := fun M => by rw [hC₂cc]; exact 𝒢.graded M
      closed := fun l s h => 𝒢.closed l s (fun M => by
        obtain ⟨s', h1, h2⟩ := h M
        exact ⟨s', h1, hC₂cc ▸ h2⟩)
      wt := wt₂
      ht := fun k => by
        show τ₂ (X k) ∈ 𝒢.𝒜 (wt₂ k)
        rw [hτX]
        exact chartCoordValue_mem_of_mul_mem μ 𝒢.𝒜 (fun hs hs' => mul_mem_homogeneous 𝒢 hs hs') Tt Zt _ _ (fun l => 𝒢.ht _) (fun i => 𝒢.ht _) _
      equation_mem_zero := by rw [hFFeq]; exact 𝒢.equation_mem_zero }
  have hxs₂ : ∀ k ∈ C₂.xs, ((xA₂ k : zc.A) : K) ∈ F.G.pc (wt₂ k) := by
    intro k hk
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hk).2
    show ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ TA ZA (eι.symm k) : zc.A) : K) ∈ F.G.pc
      (productCoordWeights μ (fun l => 𝒢.wt (σ'.symm (Sum.inl l))) (fun i => 𝒢.wt (σ'.symm (Sum.inr i))) (eι.symm k))
    rw [hi]
    by_cases h : i ∈ I
    · simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, productCoordWeights, dif_pos h, Subalgebra.coe_mul]
      exact F.G.mul _ _ _ _ (hxs _ (hμxs i h)) (hzw i)
    · simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, productCoordWeights, dif_neg h]
      exact hzw i
  have gmap₂ : IsGradedChartMap 𝒢₂ F.G zc.A (C₂.definingEquation p) ι₂ := by
    refine ⟨fun l a ha => ?_, fun l s hs M => ?_⟩
    · obtain ⟨s, hs, e⟩ := hmap1 l a ha
      exact ⟨s, hs, by rw [hι₂, ← e, heqmk]⟩
    · obtain ⟨a, ha, y, e⟩ := hmap2 l s hs M
      refine ⟨a, ha, u ^ M * y, ?_⟩
      have h' := congrArg eq e
      rw [map_sub, heqmk, heqmk] at h'
      rw [hι₂, h', hxα]
      show Ideal.Quotient.mk _ ((Xn * u) ^ M * y) = Ideal.Quotient.mk _ (C₂.monomial ^ M * (u ^ M * y))
      rw [hC₂xα]; congr 1; ring
  refine ⟨zc₂, ⟨hinv, 𝒢₂, hxs₂, gmap₂⟩, rfl, eι.symm, fun k => hv _, fun k => ?_, fun k i h => ?_,
    RingEquiv.refl _, fun k => hτX k, fun a a₂ s ha hs => ?_⟩
  · show k ∈ Finset.univ.filter (fun k => ∃ i, eι.symm k = Sum.inl i) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · show Sum.elim α (fun _ => 0) (eι.symm k) = α i
    rw [h]; rfl
  · have e1 : a₂ = a := Subtype.ext ha
    subst e1
    show ι₂ a₂ = _
    rw [hι₂, hs, heqmk]; rfl
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
