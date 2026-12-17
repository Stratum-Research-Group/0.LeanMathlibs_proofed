import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DistinguishedUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnitsModuloDistinguishedIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace DoubleChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.map_prod_coord_pow_exponent (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1) :
    loc (∏ i, D.C.coord i ^ D.C.α i) = ∏ i, D'.C.coord i ^ D'.C.α i := by
  rw [map_prod]; simp only [map_pow]
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits.prod_pow_eq_of_equiv _ _ _ _ D.C.α_zero D'.C.α_zero e _ _ he

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.map_monomial (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1) :
    loc D.C.monomial = D'.C.monomial :=
  map_prod_coord_pow_exponent D D' loc e he

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.boundaryMonomialAt_comp (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1) (τ' : D'.S →+* O) :
    boundaryMonomialAt D.C (τ'.comp loc) = boundaryMonomialAt D'.C τ' := by
  have := congrArg τ' (map_prod_coord_pow_exponent D D' loc e he)
  simp only [map_prod, map_pow] at this
  simpa [boundaryMonomialAt] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.map_monomial_eq_boundaryMonomialAt {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) :
    τ C.monomial = boundaryMonomialAt C τ := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, boundaryMonomialAt, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.teichmuller_sub_mem_span_of_dvd_sub (ϖ x y : O) (hxy : ϖ ∣ x - y) :
    WittVector.teichmuller p x - WittVector.teichmuller p y ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := hxy
  have h1 : WittVector.teichmuller p x - WittVector.teichmuller p y
      - WittVector.teichmuller p ϖ * WittVector.teichmuller p c ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
    simp only [map_sub, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    rw [hc, sub_self]
  have e : WittVector.teichmuller p x - WittVector.teichmuller p y =
      (WittVector.teichmuller p x - WittVector.teichmuller p y
        - WittVector.teichmuller p ϖ * WittVector.teichmuller p c)
      + WittVector.teichmuller p ϖ * WittVector.teichmuller p c := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isChartLift_comp_of_le (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (hle : D.R ≤ D'.R)
    (hFF : loc (D.C.definingEquation p) = D'.C.definingEquation p) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hι : ∀ (x : D.R) (s : D.S), Ideal.Quotient.mk _ s = D.ι x →
      D'.ι (Subalgebra.inclusion hle x) = Ideal.Quotient.mk _ (loc s))
    (P : UntiltPoint V Λ K t) (j' : D'.S →+* WittVector p O) (hj : D'.IsChartLift V P j') :
    D.IsChartLift V P (j'.comp loc) := by
  obtain ⟨hR, ⟨τ₀', hL1, hL2, hLift3⟩, hD, hsp, hη⟩ := hj
  have hprod : (∏ i, (fun i => if hi : i ∈ D.C.xs then τ₀' (e ⟨i, hi⟩).1 else 1) i ^ D.C.α i) =
      ∏ i, τ₀' i ^ D'.C.α i :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedQuotientUnits.prod_pow_eq_of_equiv _ _ _ _ D.C.α_zero D'.C.α_zero e _ _ (fun i => ⟨by simp [i.2], (he i).2⟩)
  refine ⟨fun x => hR (Subalgebra.inclusion hle x), ?_,
    by simpa [hFF] using hD, by simpa [hFF] using hsp, fun x s hs => hη _ (loc s) (hι x s hs).symm⟩
  refine ⟨fun i => if hi : i ∈ D.C.xs then τ₀' (e ⟨i, hi⟩).1 else 1, ?_, by rw [hprod]; exact hL2,
    by rw [hprod]; exact hLift3⟩
  intro i hi
  obtain ⟨w, hw, hw'⟩ := hL1 (e ⟨i, hi⟩).1 (e ⟨i, hi⟩).2
  refine ⟨w, hw, ?_⟩
  rw [RingHom.comp_apply, (he ⟨i, hi⟩).1, hw']; simp only [dif_pos hi]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.isChartForm_comp_of_le (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (hleb : D.Rb ≤ D'.Rb)
    (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (hιb : ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x →
      D'.ιb (Subalgebra.inclusion hleb x) = Ideal.Quotient.mk _ (loc s))
    (τP : TiltPoint V kb Kb) (τ' : D'.S →+* O) (ht : D'.IsChartForm V τP τ') : D.IsChartForm V τP (τ'.comp loc) := by
  obtain ⟨hR, ⟨hx0, hx1⟩, hη⟩ := ht
  refine ⟨fun x => hR (Subalgebra.inclusion hleb x), ?_, fun x s hs => hη _ (loc s) (hιb x s hs).symm⟩
  rw [IsTiltPoint, boundaryMonomialAt_comp D D' loc e he]; exact ⟨hx0, hx1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartLocalization.corresponds_comp_iff (V : PerfectCompleteValuation p O) (D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (loc : D.S →+* D'.S) (h : D.S)
    (hu : IsUnit (loc h))
    (hs : ∀ (M : ℕ) (s : D'.S), ∃ (a : D.S) (k : ℕ), s * loc h ^ k - loc a ∈ D'.C.completionIdeal ^ M)
    (hFF : loc (D.C.definingEquation p) = D'.C.definingEquation p) (e : D.C.xs ≃ D'.C.xs)
    (he : ∀ i : D.C.xs, loc (D.C.coord i.1) = D'.C.coord (e i).1 ∧ D.C.α i.1 = D'.C.α (e i).1)
    (j' : D'.S →+* WittVector p O) (τ' : D'.S →+* O) :
    Corresponds V D'.C j' τ' ↔ Corresponds V D.C (j'.comp loc) (τ'.comp loc) := by
  have hxal := boundaryMonomialAt_comp D D' loc e he τ'
  simp only [Corresponds, IsTiltPoint, hxal, RingHom.comp_apply, hFF]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro H i hi
      have := H (e ⟨i, hi⟩).1 (e ⟨i, hi⟩).2
      rwa [← (he ⟨i, hi⟩).1] at this
    · intro H i' hi'
      have := H (e.symm ⟨i', hi'⟩).1 (e.symm ⟨i', hi'⟩).2
      rwa [(he _).1, Equiv.apply_symm_apply] at this
  · constructor
    · intro H s; exact H (loc s)
    · intro H s'
      set I := Ideal.span ({WittVector.teichmuller p (boundaryMonomialAt D'.C τ'), j' (D'.C.definingEquation p)} : Set (WittVector p O))
        with hI
      have hxI : j' D'.C.monomial ∈ I := by
        have h1 := H D.C.monomial
        rw [map_monomial D D' loc e he, map_monomial_eq_boundaryMonomialAt D'.C τ'] at h1
        have h2 : WittVector.teichmuller p (boundaryMonomialAt D'.C τ') ∈ I := Ideal.subset_span (Set.mem_insert _ _)
        simpa using Ideal.add_mem _ h1 h2
      have hpI : (p : WittVector p O) ∈ I := by
        have hF : j' (D'.C.definingEquation p) ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        have e1 : (p : WittVector p O) = j' (D'.C.definingEquation p) + j' D'.C.monomial * j' D'.C.g := by
          rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]; ring
        rw [e1]; exact Ideal.add_mem _ hF (Ideal.mul_mem_right _ _ hxI)
      have hpTI : Ideal.span ({(p : WittVector p O), WittVector.teichmuller p (boundaryMonomialAt D'.C τ')} :
          Set (WittVector p O)) ≤ I := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · exact hpI
        · exact Ideal.subset_span (Set.mem_insert _ _)
      obtain ⟨a, k, hak⟩ := hs 1 s'
      rw [pow_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal] at hak
      obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hak
      set c := s' * loc h ^ k - loc a with hcdef
      have hjc : j' c ∈ I := by
        rw [← hc, map_add, map_mul, map_mul, map_natCast]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpI) (Ideal.mul_mem_left _ _ hxI)
      have hτc : τ' (s' * loc h ^ k) - τ' (loc a) = τ' c₂ * boundaryMonomialAt D'.C τ' := by
        rw [← map_sub, ← hcdef, ← hc, map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero,
          zero_add, map_monomial_eq_boundaryMonomialAt D'.C τ']
      have hT := hpTI (teichmuller_sub_mem_span_of_dvd_sub (boundaryMonomialAt D'.C τ') (τ' (s' * loc h ^ k)) (τ' (loc a))
        ⟨τ' c₂, by rw [hτc, mul_comm]⟩)
      have ha := H a
      have hh := H h
      rw [← Ideal.Quotient.eq] at ha hh hT ⊢
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hjc
      have hu' := ((hu.map j').map (Ideal.Quotient.mk I)).pow k
      apply hu'.mul_left_inj.mp
      have e2 : j' (s' * loc h ^ k) = j' (loc a) + j' c := by rw [hcdef, map_sub]; ring
      calc _ = Ideal.Quotient.mk I (j' (s' * loc h ^ k)) := by rw [map_mul j', map_pow j', map_mul, map_pow]
        _ = Ideal.Quotient.mk I (j' (loc a)) := by rw [e2, map_add, hjc, add_zero]
        _ = Ideal.Quotient.mk I (WittVector.teichmuller p (τ' (loc a))) := ha
        _ = Ideal.Quotient.mk I (WittVector.teichmuller p (τ' (s' * loc h ^ k))) := hT.symm
        _ = _ := by rw [map_mul τ', map_pow τ', map_mul, map_pow, map_mul, map_pow, hh]

end DoubleChartLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
