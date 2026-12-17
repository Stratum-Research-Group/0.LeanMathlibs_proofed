import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.IdealSupNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.Algebra.DualNumber
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.ChartEquivalenceInvariants
open AlgebraicGeometry NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (σ : S →+* S')
  (ht : ∀ i, σ (C.coord i) = C'.coord i) (hα : ∀ i, C'.α i = C.α i) (hxs : C'.xs = C.xs)
  (hFF : σ (C.equation p) = C'.equation p)

include ht hxs in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_nu_eq (i : Fin n) : σ (C.logCoordOrOne i) = C'.logCoordOrOne i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  rw [hxs]
  split_ifs
  · exact ht i
  · exact map_one σ

include ht in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_prod_coordinate_pow (e : Fin n → ℕ) : σ (∏ i, C.coord i ^ e i) = ∏ i, C'.coord i ^ e i := by
  simp only [map_prod, map_pow, ht]

include ht hα in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.divisorMonomial_comp_equiv (τ : S' →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ.comp σ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  simp only [RingHom.comp_apply, ht, hα]

include ht hα in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isTiltPoint_comp_equiv (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : S' →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C (τ.comp σ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.divisorMonomial_comp_equiv C C' σ ht hα]
  exact h

include ht hα hxs in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isLift_comp_equiv (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S' →+* WittVector p O) (τ₀ : Fin n → O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j τ₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (j.comp σ) τ₀ := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [hα] at h2 h3
  refine ⟨fun i hi => ?_, h2, h3⟩
  rw [RingHom.comp_apply, ht]
  exact h1 i (by rw [hxs]; exact hi)

include ht hα hFF in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.correspond_comp_equiv (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S' →+* WittVector p O) (τ : S' →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C (j.comp σ) (τ.comp σ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.isTiltPoint_comp_equiv C C' σ ht hα V τ h1, fun i hi => ?_, fun s => ?_⟩
  · have hi' : i ∈ C'.xs := by
      by_contra hn
      have := C.α_pos i hi
      rw [← hα, C'.α_zero i hn] at this
      omega
    simp only [RingHom.comp_apply, hFF, ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.divisorMonomial_comp_equiv C C' σ ht hα]
    exact h2 i hi'
  · simp only [RingHom.comp_apply, hFF, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.divisorMonomial_comp_equiv C C' σ ht hα]
    exact h3 (σ s)

include ht hxs hFF in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.wittDistance_comp_equiv (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j j' : S' →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j.comp σ) (j'.comp σ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j j' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  simp only [RingHom.comp_apply, hFF, ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_nu_eq C C' σ ht hxs]

include ht hxs in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.tiltDistance_comp_equiv (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ τ' : S' →+* O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C (τ.comp σ) (τ'.comp σ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C' τ τ' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist
  simp only [RingHom.comp_apply, ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.equiv_nu_eq C C' σ ht hxs]

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.sameCentre_comp_equiv [Fact p.Prime] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (j j' : S' →+* WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j.comp σ) (j'.comp σ) :=
  fun s => h (σ s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.sameCentreTilt_comp_equiv (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ τ' : S' →+* O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V τ τ') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V (τ.comp σ) (τ'.comp σ) :=
  fun s => h (σ s)

end

section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.divisorMonomial_ne_zero_mod_prime {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    [hdom : IsDomain (S ⧸ Ideal.span {((p : ℕ) : S)})] :
    Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (∏ i, C.coord i ^ C.α i) ≠ 0 := by
  classical
  set B := S ⧸ Ideal.span {((p : ℕ) : S)} with hB
  set mk := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) with hmk
  intro h0
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := h0
  rw [map_pow, pow_eq_zero_iff'] at hi
  have hti : mk (C.coord i) = 0 := hi.1
  obtain ⟨s, hs⟩ : ∃ s : S, C.coord i = (p : S) * s := by
    have := (Ideal.Quotient.eq_zero_iff_mem).1 hti
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨s, by rw [← hs, mul_comm]⟩
  let E := DualNumber B
  let φ : MvPolynomial (Fin n) ℤ →+* E := MvPolynomial.eval₂Hom (Int.castRingHom E)
    (fun k => TrivSqZeroExt.inl (mk (C.coord k)) + if k = i then DualNumber.eps else 0)
  letI : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) E := φ.toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let I : Ideal E := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := by
    refine ⟨2, ?_⟩
    show Ideal.span {(DualNumber.eps : E)} ^ 2 = 0
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  let g0 : S →+* E ⧸ I := (Ideal.Quotient.mk I).comp ((TrivSqZeroExt.inlHom B B).comp mk)
  have hg0 : g0.comp C.τ = (Ideal.Quotient.mk I).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((g0.comp C.τ).comp MvPolynomial.C)
        (((Ideal.Quotient.mk I).comp φ).comp MvPolynomial.C)) r
    · intro k
      simp only [g0, φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', RingHom.map_add]
      have he : Ideal.Quotient.mk I (if k = i then DualNumber.eps else 0) = 0 := by
        split_ifs
        · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        · exact map_zero _
      rw [he, add_zero]
      rfl
  have hcomm : ∀ r : MvPolynomial (Fin n) ℤ, g0 (algebraMap (MvPolynomial (Fin n) ℤ) S r) =
      algebraMap (MvPolynomial (Fin n) ℤ) (E ⧸ I) r := fun r =>
    congrArg (fun f : MvPolynomial (Fin n) ℤ →+* E ⧸ I => f r) hg0
  let g : S →ₐ[MvPolynomial (Fin n) ℤ] E ⧸ I := AlgHom.mk g0 hcomm
  let L := Algebra.FormallySmooth.lift I hI g
  have h1 : L (C.coord i) = φ (MvPolynomial.X i) := L.commutes (MvPolynomial.X i)
  have hp : ((p : ℕ) : E) = 0 := by
    rw [← TrivSqZeroExt.inl_natCast]
    have : ((p : ℕ) : B) = 0 := by
      rw [← map_natCast mk]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [this, TrivSqZeroExt.inl_zero]
  have h2 : L (C.coord i) = 0 := by
    rw [hs, map_mul, map_natCast, hp, zero_mul]
  rw [h2] at h1
  simp only [φ, MvPolynomial.eval₂Hom_X', ↓reduceIte, hti, TrivSqZeroExt.inl_zero, zero_add] at h1
  have := congrArg TrivSqZeroExt.snd h1
  rw [TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at this
  exact one_ne_zero this.symm

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.exists_pow_mem_of_mem_support {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) (a : R)
    (h : ∀ x ∈ I.support, a ∈ x.asIdeal) : ∃ M : ℕ, a ^ M ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I := by
  have : a ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    let x : Spec (CommRingCat.of R) := ⟨J, hJ⟩
    exact h x ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_support_iff_globalIdeal_le I x).2 hIJ)
  exact this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.ChartEquivalenceInvariants
