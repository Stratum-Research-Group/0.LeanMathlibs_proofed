import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CompletedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ChartFormLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart (adjoinInv adjoinInvAlgebra isLocalization_away_adjoinInv le_adjoinInv)
universe u

variable {p : ℕ} [hp : Fact p.Prime]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]

structure IsDoubleChartLocalization (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (θ : D.S →+* D'.S) (h : D.S) (g : D.R) (gb : D.Rb) : Prop where
  hR : D'.R = adjoinInverse D.R (g : K)
  hRb : D'.Rb = adjoinInverse D.Rb (gb : Kb)
  lift : Ideal.Quotient.mk _ h = D.ι g
  loc : IsCompletedLocalization θ D.C.completionIdeal h
  cc : D'.C.completionIdeal = D.C.completionIdeal.map θ
  chartEquation_eq_map : D'.C.definingEquation p = θ (D.C.definingEquation p)
  co : ∃ hn : D.n = D'.n, (∀ i, Fin.cast hn i ∈ D'.C.xs ↔ i ∈ D.C.xs) ∧ ∀ i, D'.C.coord (Fin.cast hn i) = θ (D.C.coord i) ∧
    D'.C.α (Fin.cast hn i) = D.C.α i ∧ ((D'.XR (Fin.cast hn i) : D'.R) : K) = (D.XR i : D.R) ∧
    ((D'.XRb (Fin.cast hn i) : D'.Rb) : Kb) = (D.XRb i : D.Rb)
  π : ((D'.πR : D'.R) : K) = (D.πR : D.R)
  πb : ((D'.πRb : D'.Rb) : Kb) = (D.πRb : D.Rb)
  ι : ∀ (x : D.R) (x' : D'.R) (s : D.S), (x' : K) = x → Ideal.Quotient.mk _ s = D.ι x →
    D'.ι x' = Ideal.Quotient.mk _ (θ s)
  ιb : ∀ (x : D.Rb) (x' : D'.Rb) (s : D.S), (x' : Kb) = x → Ideal.Quotient.mk _ s = D.ιb x →
    D'.ιb x' = Ideal.Quotient.mk _ (θ s)
  e1 : ∀ (x : D.R) (xb : D.Rb) (x' : D'.R) (xb' : D'.Rb), (x' : K) = x → (xb' : Kb) = xb →
    D.e1 x = Ideal.Quotient.mk _ xb → D'.e1 x' = Ideal.Quotient.mk _ xb'

theorem completionIdeal_eq_span_definingEquation_monomial {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) : C.completionIdeal = Ideal.span {C.definingEquation p, C.monomial} := by
  have h1 : C.monomial ∈ Ideal.span {C.definingEquation p, C.monomial} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h2 : C.monomial ∈ C.completionIdeal := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm <;> rw [StrictLogChart.completionIdeal, Ideal.span_le] <;> rintro _ (rfl | rfl)
  · have : (p : S) = C.definingEquation p + C.monomial * C.g := by rw [StrictLogChart.definingEquation]; ring
    rw [SetLike.mem_coe, this]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.mul_mem_right _ _ h1)
  · exact h1
  · exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.mul_mem_right _ _ h2)
  · exact h2

theorem exists_isDoubleChartLocalization (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (g : D.R) (gb : D.Rb) (hg0 : (g : K) ≠ 0) (hb0 : (gb : Kb) ≠ 0)
    (he : D.e1 g = Ideal.Quotient.mk _ gb) (h : D.S) (hh : Ideal.Quotient.mk _ h = D.ι g) :
    ∃ (D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (θ : D.S →+* D'.S), IsDoubleChartLocalization D D' θ h g gb := by
  have hCN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian.{u}
  let C' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refine hp.out hCN D.C h
  let θ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refinementMap D.C h
  have hx : C'.monomial = θ D.C.monomial := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refine_monomial hp.out hCN D.C h
  have hFF : C'.definingEquation p = θ (D.C.definingEquation p) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.refine_definingEquation hp.out hCN D.C h
  have hcc : C'.completionIdeal = D.C.completionIdeal.map θ := by
    rw [StrictLogChart.completionIdeal, StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast, hx]
  have H : IsCompletedLocalization θ D.C.completionIdeal h := ⟨(IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).map (algebraMap (Localization.Away h)
      (AdicCompletion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal D.C h) (Localization.Away h))),
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.refinementMap_isAdicAwayCompletion D.C h).1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.refinementMap_isAdicAwayCompletion D.C h).2⟩
  obtain ⟨hbS, hhb⟩ := Ideal.Quotient.mk_surjective (D.ιb gb)
  have hcomp : IsAdicComplete (D.C.completionIdeal.map θ) (AdicCompletion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal D.C h) (Localization.Away h)) := by
    rw [← hcc]; exact C'.complete
  have Hb : IsCompletedLocalization θ D.C.completionIdeal hbS := H.of_sub_mem hcomp (by
    have := D.C.completionIdeal.neg_mem (D.same1 g gb h hbS hh hhb he)
    rwa [neg_sub] at this)
  letI a1 : Algebra D.R (adjoinInv D.R (g : K)) := adjoinInvAlgebra D.R (g : K)
  haveI : IsLocalization.Away g (adjoinInv D.R (g : K)) := isLocalization_away_adjoinInv g.2 hg0
  letI a2 : Algebra D.Rb (adjoinInv D.Rb (gb : Kb)) := adjoinInvAlgebra D.Rb (gb : Kb)
  haveI : IsLocalization.Away gb (adjoinInv D.Rb (gb : Kb)) := isLocalization_away_adjoinInv gb.2 hb0
  obtain ⟨ι', hι, hm⟩ := exists_quotient_map_of_isCompletedLocalization (R' := adjoinInv D.R (g : K)) g (completionIdeal_eq_span_definingEquation_monomial D.C ▸ H) (C'.definingEquation p) hFF D.πR D.ι hh D.modπ
  obtain ⟨ιb', hιb, hmb⟩ := exists_quotient_map_of_isCompletedLocalization (R' := adjoinInv D.Rb (gb : Kb)) gb (ρ := (p : D.S)) (x := D.C.monomial) Hb (p : _)
    (map_natCast θ p).symm D.πRb D.ιb hhb D.modπb
  obtain ⟨e', hes, hek, he'⟩ := exists_surjective_map_localization_ker_eq_span (R' := adjoinInv D.R (g : K)) (Rb' := adjoinInv D.Rb (gb : Kb)) g gb D.πR D.πRb D.e1
    D.e1_surj D.e1_ker he
  have hxc : C'.monomial ∈ C'.completionIdeal := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have same : ∀ (x : adjoinInv D.R (g : K)) (xb : adjoinInv D.Rb (gb : Kb)) s sb, Ideal.Quotient.mk _ s = ι' x →
      Ideal.Quotient.mk _ sb = ιb' xb → e' x = Ideal.Quotient.mk _ xb → s - sb ∈ C'.completionIdeal := by
    let qa := Ideal.Quotient.factor (S := Ideal.span {C'.definingEquation p}) (T := C'.completionIdeal)
      (by rw [completionIdeal_eq_span_definingEquation_monomial]; exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
    let qb := Ideal.Quotient.factor (S := Ideal.span {(p : AdicCompletion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.refinementIdeal D.C h) (Localization.Away h))})
      (T := C'.completionIdeal)
      (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
    let b' := Ideal.Quotient.lift (Ideal.span {algebraMap D.Rb (adjoinInv D.Rb (gb : Kb)) D.πRb}) (qb.comp ιb') fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, RingHom.comp_apply _ _ (algebraMap _ _ D.πRb), hιb _ _ D.hπb.symm, ← hx]
      rw [show qb (Ideal.Quotient.mk _ C'.monomial) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hxc, mul_zero]
    have key : qa.comp ι' = b'.comp e' := by
      refine IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext fun r => ?_)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (D.e1 r)
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι r)
      obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D.ιb b)
      have h1 : θ s - θ sb ∈ C'.completionIdeal := by
        rw [hcc, ← map_sub]; exact Ideal.mem_map_of_mem θ (D.same1 r b s sb hs hsb hb.symm)
      simp only [RingHom.comp_apply]
      rw [hι r s hs, he' r b hb.symm]
      show _ = qb (ιb' _)
      rw [hιb b sb hsb]
      exact Ideal.Quotient.eq.2 h1
    intro x xb s sb hs hsb hxe
    have k := RingHom.congr_fun key x
    simp only [RingHom.comp_apply] at k
    rw [← hs, hxe] at k
    have k2 : b' (Ideal.Quotient.mk _ xb) = qb (ιb' xb) := rfl
    rw [k2, ← hsb] at k
    exact Ideal.Quotient.eq.1 k
  let D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb :=
    { n := D.n, S := _, instCommRingChartRing := inferInstance, C := C', R := adjoinInv D.R (g : K), Rb := adjoinInv D.Rb (gb : Kb)
      πR := algebraMap D.R _ D.πR, πRb := algebraMap D.Rb _ D.πRb
      XR := fun i => algebraMap D.R _ (D.XR i), XRb := fun i => algebraMap D.Rb _ (D.XRb i)
      ι := ι', ιb := ιb'
      hX := fun i hi => hι _ _ (D.hX i hi).symm
      hXb := fun i hi => hιb _ _ (D.hXb i hi).symm
      hπ := by rw [hx]; exact hι _ _ D.hπ.symm
      hπb := by rw [hx]; exact hιb _ _ D.hπb.symm
      modπ := by rw [hx]; exact hm
      modπb := by rw [hx]; exact hmb
      e1 := e', e1_surj := hes, e1_ker := hek, same1 := same
      algebraMap_mem_span_uniformizer_of_not_isUnit := fun c hc => by
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (D.algebraMap_mem_span_uniformizer_of_not_isUnit c hc)
        refine Ideal.mem_span_singleton'.2 ⟨algebraMap D.R _ z, ?_⟩
        rw [← map_mul, hz]; rfl }
  refine ⟨D', θ, rfl, rfl, hh, H, hcc, hFF, ⟨rfl, fun _ => Iff.rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl,
    fun x x' s e hs => ?_, fun x x' s e hs => ?_, fun x xb x' xb' e eb hs => ?_⟩
  · rw [show x' = algebraMap D.R (adjoinInv D.R (g : K)) x from Subtype.ext e]; exact hι x s hs
  · rw [show x' = algebraMap D.Rb (adjoinInv D.Rb (gb : Kb)) x from Subtype.ext e]; exact hιb x s hs
  · rw [show x' = algebraMap D.R (adjoinInv D.R (g : K)) x from Subtype.ext e,
      show xb' = algebraMap D.Rb (adjoinInv D.Rb (gb : Kb)) xb from Subtype.ext eb]
    exact he' x xb hs

namespace IsDoubleChartLocalization
variable {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {θ : D.S →+* D'.S} {h : D.S} {g : D.R} {gb : D.Rb}

theorem affineRing_le (L : IsDoubleChartLocalization D D' θ h g gb) : D.R ≤ D'.R := by
  rw [L.hR]; exact fun _ hx => TiltIntegrality.mem_adjoinInverse_of_mem _ _ hx

theorem tiltAffineRing_le (L : IsDoubleChartLocalization D D' θ h g gb) : D.Rb ≤ D'.Rb := by
  rw [L.hRb]; exact fun _ hx => TiltIntegrality.mem_adjoinInverse_of_mem _ _ hx

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} {t : Fin m → Λ}

theorem corresponds (L : IsDoubleChartLocalization D D' θ h g gb) (V : PerfectCompleteValuation p O) (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb) (hc : D.Corresponds V P τP)
    (h1 : ∀ x : D'.R, ∃ hx : (x : K) ∈ P.R, P.η ⟨(x : K), hx⟩ ∈ Set.range (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)))
    (h2 : ∀ x : D'.Rb, ∃ hx : (x : Kb) ∈ τP.R, τP.η ⟨(x : Kb), hx⟩ ∈ Set.range (algebraMap O (FractionRing O))) :
    D'.Corresponds V P τP := by
  obtain ⟨hn, hxs, hco⟩ := L.co
  obtain ⟨-, -, c3, c4, c5⟩ := DoubleChartLocalization.liftTiltCompatibleWithLocalization (Λ := Λ) (K := K) (kb := κ) (Kb := Kb) (t := t) V D D' θ h L.affineRing_le L.tiltAffineRing_le
    L.loc.unit (fun M s => by rw [L.cc]; obtain ⟨a, k, e⟩ := L.loc.dense M s; exact ⟨a, k, e⟩)
    (fun a ha M => L.loc.ker M a (by rw [ha]; exact zero_mem _)) (fun M a ha => L.loc.ker M a (L.cc ▸ ha))
    L.chartEquation_eq_map.symm L.π L.πb
    ⟨(finCongr hn).subtypeEquiv fun i => (hxs i).symm, fun i => ⟨(hco i.1).1.symm, (hco i.1).2.1.symm⟩⟩
    (fun x s hs => L.ι x _ s rfl hs) (fun x s hs => L.ιb x _ s rfl hs)
  obtain ⟨j, τ, hj, hτ, hc⟩ := hc
  obtain ⟨j', hj', rfl⟩ := c3 P j hj h1
  obtain ⟨τ', hτ', rfl⟩ := c4 τP τ hτ h2
  exact ⟨j', τ', hj', hτ', (c5 j' τ').2 hc⟩
end IsDoubleChartLocalization

theorem adjoinInverse_adjoinInverse {k L : Type u} [CommRing k] [Field L] [Algebra k L] (A : Subalgebra k L) {a b : L} (ha : a ∈ A)
    (hb : b ∈ A) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : adjoinInverse (adjoinInverse A a) b = adjoinInverse A (a * b) := by
  have hi := TiltIntegrality.inv_mem_adjoinInverse A (a * b)
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (Algebra.adjoin_le (Set.union_subset (fun _ hx => TiltIntegrality.mem_adjoinInverse_of_mem _ _ hx) ?_)) ?_)
    · rintro _ rfl
      rw [show a⁻¹ = b * (a * b)⁻¹ by field_simp]
      exact mul_mem (TiltIntegrality.mem_adjoinInverse_of_mem _ _ hb) hi
    · rintro _ rfl
      rw [show b⁻¹ = a * (a * b)⁻¹ by field_simp]
      exact mul_mem (TiltIntegrality.mem_adjoinInverse_of_mem _ _ ha) hi
  · refine Algebra.adjoin_le (Set.union_subset (fun _ hx => TiltIntegrality.mem_adjoinInverse_of_mem _ _ (TiltIntegrality.mem_adjoinInverse_of_mem _ _ hx)) ?_)
    rintro _ rfl
    rw [mul_inv]
    exact mul_mem (TiltIntegrality.mem_adjoinInverse_of_mem _ _ (TiltIntegrality.inv_mem_adjoinInverse _ _)) (TiltIntegrality.inv_mem_adjoinInverse _ _)

variable {r : ℕ} (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem IsDoubleChartLocalization.isDoubleChartOfTilt {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} {θ : D.S →+* D'.S} {h : D.S} {g : D.R} {gb : D.Rb}
    (L : IsDoubleChartLocalization D D' θ h g gb) (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D) (a : AA) (b : AAb) (ha : (g : K) = a) (hb : (gb : Kb) = b)
    (ha0 : (a : K) ≠ 0) (hb0 : (b : Kb) ≠ 0) (hab : eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) :
    IsDoubleChartOfTilt AA AAb α X Xb eκ D' := by
  obtain ⟨⟨g₀, b₀, hg₀, hb₀, hR, hRb, hgb⟩, ⟨e, hxs, he⟩, hπ, hπb, he1, xb, hxb⟩ := hT
  obtain ⟨hn, hxs', hco⟩ := L.co
  refine ⟨⟨g₀ * a, b₀ * b, mul_ne_zero hg₀ ha0, mul_ne_zero hb₀ hb0, ?_, ?_, by rw [map_mul, map_mul, hgb, hab, map_mul]⟩,
    ⟨e.trans (finCongr hn).toEmbedding, ?_, fun i => ⟨(hco _).2.2.1.trans (he i).1, (hco _).2.2.2.trans (he i).2.1,
      (hco _).2.1.trans (he i).2.2⟩⟩, L.π.trans hπ, L.πb.trans hπb, fun a' b' x xb' hab' hx hxb' => ?_,
    fun l => Subalgebra.inclusion L.tiltAffineRing_le (xb (Fin.cast hn.symm l)), fun l => ?_⟩
  · rw [L.hR, ha, hR]; exact adjoinInverse_adjoinInverse AA g₀.2 a.2 hg₀ ha0
  · rw [L.hRb, hb, hRb]; exact adjoinInverse_adjoinInverse AAb b₀.2 b.2 hb₀ hb0
  · ext i
    rw [← Finset.map_map, ← hxs, Finset.mem_map_equiv]
    exact hxs' (Fin.cast hn.symm i)
  · have m1 : (a' : K) ∈ D.R := by rw [hR]; exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ a'.2
    have m2 : (b' : Kb) ∈ D.Rb := by rw [hRb]; exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ b'.2
    exact L.e1 ⟨_, m1⟩ ⟨_, m2⟩ x xb' hx hxb' (he1 a' b' _ _ hab' rfl rfl)
  · exact (L.ιb _ _ _ rfl (hxb _).symm).trans (congrArg _ (hco (Fin.cast hn.symm l)).1.symm)

theorem exists_isDoubleChartLocalization_of_isDoubleChartOfTilt {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb} (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D) (a : AA) (b : AAb)
    (ha0 : (a : K) ≠ 0) (hb0 : (b : Kb) ≠ 0) (hab : eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) :
    ∃ (D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (θ : D.S →+* D'.S) (h : D.S) (g : D.R) (gb : D.Rb),
      (g : K) = a ∧ (gb : Kb) = b ∧ IsDoubleChartLocalization D D' θ h g gb ∧ IsDoubleChartOfTilt AA AAb α X Xb eκ D' := by
  obtain ⟨⟨g₀, b₀, -, -, hR, hRb, -⟩, -, -, -, he1, -⟩ := id hT
  have m1 : (a : K) ∈ D.R := by rw [hR]; exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ a.2
  have m2 : (b : Kb) ∈ D.Rb := by rw [hRb]; exact TiltIntegrality.mem_adjoinInverse_of_mem _ _ b.2
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨_, m1⟩)
  obtain ⟨D', θ, L⟩ := exists_isDoubleChartLocalization D ⟨_, m1⟩ ⟨_, m2⟩ ha0 hb0 (he1 a b _ _ hab rfl rfl) h hh
  exact ⟨D', θ, h, _, _, rfl, rfl, L, L.isDoubleChartOfTilt AA AAb α X Xb eκ hT a b rfl rfl ha0 hb0 hab⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
