import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Etale.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.CoordinatesModP
section

section

open MvPolynomial

universe w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.coord_ne_zero_mod_p {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S] (Ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    [Nontrivial (S ⧸ Ideal.span {(p : S)})] (i : Fin n) :
    Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i) ≠ 0 := by
  classical
  intro h0
  let R := S ⧸ Ideal.span {(p : S)}
  let mkp : S →+* R := Ideal.Quotient.mk (Ideal.span {(p : S)})
  letI : Algebra (MvPolynomial (Fin n) ℤ) S := Ch.τ.toAlgebra
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := Ch.etale
  let ψB : MvPolynomial (Fin n) ℤ →+* DualNumber R :=
    eval₂Hom (Int.castRingHom _) (fun j => algebraMap R (DualNumber R) (mkp (Ch.coord j)) +
      if j = i then DualNumber.eps else 0)
  letI : Algebra (MvPolynomial (Fin n) ℤ) (DualNumber R) := ψB.toAlgebra
  let I : Ideal (DualNumber R) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps,
      Ideal.span_singleton_eq_bot]⟩
  let g0 : S →+* DualNumber R ⧸ I :=
    (Ideal.Quotient.mk I).comp ((algebraMap R (DualNumber R)).comp mkp)
  have hg : g0.comp Ch.τ = (Ideal.Quotient.mk I).comp ψB := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact RingHom.congr_fun (Subsingleton.elim ((g0.comp Ch.τ).comp MvPolynomial.C)
        (((Ideal.Quotient.mk I).comp ψB).comp MvPolynomial.C)) z
    · intro j
      simp only [g0, RingHom.comp_apply, ψB, eval₂Hom_X']
      rw [Ideal.Quotient.eq]
      have : (algebraMap R (DualNumber R)) (mkp (Ch.τ (X j))) -
          ((algebraMap R (DualNumber R)) (mkp (Ch.coord j)) + if j = i then DualNumber.eps else 0) =
          -(if j = i then DualNumber.eps else 0) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]; ring
      rw [this]
      split_ifs
      · exact I.neg_mem (Ideal.subset_span rfl)
      · rw [neg_zero]; exact I.zero_mem
  let g : S →ₐ[MvPolynomial (Fin n) ℤ] DualNumber R ⧸ I :=
    { g0 with commutes' := fun q => RingHom.congr_fun hg q }
  let L := Algebra.FormallySmooth.lift I hI g
  have hL : L (Ch.coord i) = DualNumber.eps := by
    have : L (Ch.coord i) = ψB (X i) := L.commutes (X i)
    rw [this]
    simp only [ψB, eval₂Hom_X', if_true]
    have h0' : mkp (Ch.coord i) = 0 := h0
    rw [h0', map_zero, zero_add]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hp : ((p : ℕ) : DualNumber R) = 0 := by
    rw [← map_natCast (algebraMap R (DualNumber R)), ← map_natCast mkp]
    have : mkp (p : S) = 0 := Ideal.Quotient.mk_singleton_self _
    rw [this, map_zero]
  have hL0 : L (Ch.coord i) = 0 := by rw [← hc, map_mul, map_natCast, hp, mul_zero]
  have h1 := congrArg TrivSqZeroExt.snd (hL.symm.trans hL0)
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing.CoordinatesModP
