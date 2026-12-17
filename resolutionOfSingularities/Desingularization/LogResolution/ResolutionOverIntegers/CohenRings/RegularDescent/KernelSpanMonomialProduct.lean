import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularLocalQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.NakayamaSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorOneKernel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem mk_mem_maximalIdeal_quotient {B : Type*} [CommRing B] [IsLocalRing B] (I : Ideal B) (hI : I ≤ maximalIdeal B)
    [IsLocalRing (B ⧸ I)] {b : B} (hb : b ∈ maximalIdeal B) :
    Ideal.Quotient.mk I b ∈ maximalIdeal (B ⧸ I) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 : b * c' - 1 ∈ I := Ideal.Quotient.eq.mp (by rw [map_mul, hc, map_one])
  have h2 : (1 : B) ∈ maximalIdeal B := by
    have := (maximalIdeal B).sub_mem ((maximalIdeal B).mul_mem_right c' hb) (hI h1)
    simpa using this
  exact (maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ h2 isUnit_one)

variable {κ : Type u} [Field κ] {B : Type u} [CommRing B] [IsRegularLocalRing B] [Algebra κ B]
  {O : Type u} [CommRing O] [IsRegularLocalRing O] {n : ℕ}

theorem exists_ker_eq_sup_span_prod_pow_isSMulRegular (x : Fin n → O) (α : Fin n → ℕ) (hx : IsPartRegularSystemOfParameters x) (hα : ∀ i, 1 ≤ α i) (hn : 0 < n)
    [Algebra κ (O ⧸ Ideal.span {∏ i, x i ^ α i})]
    (π : B →ₐ[κ] O ⧸ Ideal.span {∏ i, x i ^ α i}) (hπ : Function.Surjective π)
    (X : Fin n → B) (hX : IsPartRegularSystemOfParameters X) (hπX : ∀ i, π (X i) = Ideal.Quotient.mk _ (x i)) :
    ∃ (k : ℕ) (a : Fin k → B), (∀ j, π (a j) = 0) ∧
      RingHom.ker π.toRingHom = spanRange a ⊔ Ideal.span {∏ i, X i ^ α i} ∧
      IsSMulRegular (B ⧸ spanRange a) (Ideal.Quotient.mk (spanRange a) (∏ i, X i ^ α i)) := by
  classical
  obtain ⟨w, hw_def⟩ : ∃ w : B, w = ∏ i, X i ^ α i := ⟨_, rfl⟩
  rw [← hw_def]
  have i0 : Fin n := ⟨0, hn⟩
  have hα0 : α i0 ≠ 0 := by have := hα i0; omega
  have hy : Ideal.span {∏ i, x i ^ α i} ≤ spanRange x := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (x i0) hα0) (Finset.dvd_prod_of_mem (fun i => x i ^ α i) (Finset.mem_univ i0))
    rw [SetLike.mem_coe, hc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i0, rfl⟩)
  have hwm : w ∈ maximalIdeal B := by
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (X i0) hα0) (Finset.dvd_prod_of_mem (fun i => X i ^ α i) (Finset.mem_univ i0))
    rw [hw_def, hc]; exact Ideal.mul_mem_right _ _ (hX.1 i0)
  obtain ⟨k, a, ha0, hkerle, hD, hXD⟩ := exists_ker_le_sup_spanRange_isRegularLocalRing_quotient x hx _ hy π.toRingHom hπ X hX hπX
  have hπw : π w = 0 := by
    have : π w = Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i}) (∏ i, x i ^ α i) := by
      simp only [hw_def, map_prod, map_pow, hπX]
    rw [this, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  obtain ⟨πb, hπbmk⟩ : ∃ πb : (B ⧸ Ideal.span {w}) →+* O ⧸ Ideal.span {∏ i, x i ^ α i},
      ∀ b, πb (Ideal.Quotient.mk _ b) = π b :=
    ⟨Ideal.Quotient.lift (Ideal.span {w}) π.toRingHom (fun b hb => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      show π (c * w) = 0
      rw [map_mul, hπw, mul_zero]), fun b => Ideal.Quotient.lift_mk _ _ _⟩
  have hπbs : Function.Surjective πb := by
    intro m; obtain ⟨b, hb⟩ := hπ m; exact ⟨_, (hπbmk b).trans hb⟩
  obtain ⟨ev, hev_def⟩ : ∃ ev : MvPolynomial (Fin n) κ →ₐ[κ] B, ev = MvPolynomial.aeval X := ⟨_, rfl⟩
  have hev : ev (prodXPow κ α) = w := by
    simp only [hev_def, prodXPow, hw_def, map_prod, map_pow, MvPolynomial.aeval_X]
  obtain ⟨φ0, hφ0mk⟩ : ∃ φ0 : (MvPolynomial (Fin n) κ ⧸ Ideal.span {prodXPow κ α}) →+* (B ⧸ Ideal.span {w}),
      ∀ g, φ0 (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk (Ideal.span {w}) (ev g) :=
    ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp ev.toRingHom) (fun g hg => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hev,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)), fun g => Ideal.Quotient.lift_mk _ _ _⟩
  letI : Algebra (MvPolynomial (Fin n) κ ⧸ Ideal.span {prodXPow κ α}) (B ⧸ Ideal.span {w}) := φ0.toAlgebra
  have hpe : ∀ g, π (ev g) = monomialQuotientAlgHom κ x α (Ideal.Quotient.mk _ g) := by
    have h1 : (π.comp ev) = (monomialQuotientAlgHom κ x α).comp (Ideal.Quotient.mkₐ κ _) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, hev_def, MvPolynomial.aeval_X, hπX, monomialQuotientAlgHom, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.liftₐ_apply, RingHom.coe_coe]
      erw [Ideal.Quotient.lift_mk]
      simp
    intro g; exact DFunLike.congr_fun h1 g
  have hcomp : ∀ p, πb (algebraMap _ (B ⧸ Ideal.span {w}) p) = monomialQuotientAlgHom κ x α p := by
    intro p
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective p
    rw [RingHom.algebraMap_toAlgebra, hφ0mk, hπbmk]
    exact hpe g
  have hXQ : (fun i => algebraMap (MvPolynomial (Fin n) κ ⧸ Ideal.span {prodXPow κ α}) (B ⧸ Ideal.span {w})
      (Ideal.Quotient.mk (Ideal.span {prodXPow κ α}) (MvPolynomial.X (R := κ) i))) =
      fun i => Ideal.Quotient.mk (Ideal.span {w}) (X i) := by
    funext i; rw [RingHom.algebraMap_toAlgebra, hφ0mk, hev_def, MvPolynomial.aeval_X]
  have htor := ker_inf_span_X_le_span_mul_ker_of_isPartRegularSystemOfParameters x α hx hα κ (B ⧸ Ideal.span {w}) πb hπbs hcomp
  rw [hXQ] at htor
  have hwle : Ideal.span {w} ≤ maximalIdeal B := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hwm
  letI : IsLocalRing (B ⧸ Ideal.span {w}) := isLocalRing_quotient_of_le_maximalIdeal _ hwle
  have hJm : spanRange (fun i => Ideal.Quotient.mk (Ideal.span {w}) (X i)) ≤ maximalIdeal (B ⧸ Ideal.span {w}) := by
    rw [spanRange, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact mk_mem_maximalIdeal_quotient _ hwle (hX.1 i)
  have hfI : ∀ j, Ideal.Quotient.mk (Ideal.span {w}) (a j) ∈ RingHom.ker πb := fun j => by
    rw [RingHom.mem_ker, hπbmk]; exact ha0 j
  have hIle : RingHom.ker πb ≤ spanRange (fun j => Ideal.Quotient.mk (Ideal.span {w}) (a j)) ⊔
      spanRange (fun i => Ideal.Quotient.mk (Ideal.span {w}) (X i)) := by
    intro q hq
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.mem_ker, hπbmk] at hq
    have hb : b ∈ spanRange X ⊔ spanRange a := hkerle hq
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {w})) hb
    rwa [Ideal.map_sup, map_spanRange, map_spanRange, sup_comm] at this
  have hnak := nakayamaSpanEqOfInfLeMul (B ⧸ Ideal.span {w}) (RingHom.ker πb) (spanRange fun i => Ideal.Quotient.mk (Ideal.span {w}) (X i)) k
    (fun j => Ideal.Quotient.mk (Ideal.span {w}) (a j)) hJm hfI hIle htor
  refine ⟨k, a, ha0, ?_, ?_⟩
  · ext b
    have e1 : b ∈ RingHom.ker π.toRingHom ↔ Ideal.Quotient.mk (Ideal.span {w}) b ∈ RingHom.ker πb := by
      rw [RingHom.mem_ker, RingHom.mem_ker, hπbmk]; rfl
    rw [e1, ← hnak, ← map_spanRange]
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  · have := hD
    have hne : ∀ i, Ideal.Quotient.mk (spanRange a) (X i) ≠ 0 := by
      intro i h
      have h1 := hXD.2 (Pi.single i 1) (by simp [Pi.single_apply, h])
      have h2 : (1 : B ⧸ spanRange a) ∈ maximalIdeal (B ⧸ spanRange a) := by simpa using h1 i
      exact (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h2 isUnit_one)
    have hwne : Ideal.Quotient.mk (spanRange a) w ≠ 0 := by
      rw [hw_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ (hne i)
    intro u v huv
    exact mul_left_cancel₀ hwne (by simpa only [smul_eq_mul] using huv)

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
