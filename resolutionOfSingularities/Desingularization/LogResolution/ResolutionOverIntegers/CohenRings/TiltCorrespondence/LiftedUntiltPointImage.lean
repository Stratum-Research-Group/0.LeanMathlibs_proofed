import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoordsUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (adjoinCoords mvPolynomialEvalCoords mvPolynomialEvalCoords_eq_aeval mvPolynomialEvalCoords_mem_adjoinCoords exists_mvPolynomialEvalCoords_eq_of_mem mvPolynomialEvalCoords_C)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] {mm : ℕ} {tt : Fin mm → Λ}
variable {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K tt) (A : Subalgebra Λ K) (hA : A ≤ P.R) {n : ℕ} (z : Fin n → Kh)
  (hz : AlgebraicIndependent K z) [IsDomain (UntiltRing V P.ξ)]

theorem evalCoordsHom_C (t : Fin n → UntiltField V P.ξ) (a : A) :
    evalCoordsHom P A hA z hz t ⟨mvPolynomialEvalCoords A z (MvPolynomial.C a), mvPolynomialEvalCoords_mem_adjoinCoords A z _⟩ = P.η ⟨a, hA a.2⟩ := by
  rw [evalCoordsHom_mvPolynomialEvalCoords, MvPolynomial.eval₂_C]; rfl

theorem eval_ne_zero_of_isUnitIn {x : K} (hx : x ∈ P.R) (hu : IsUnitIn P.R x) : P.η ⟨x, hx⟩ ≠ 0 := fun h =>
  ((P.ker ⟨x, hx⟩).mp h) hu

theorem isUnitIn_of_eval_ne_zero {x : K} (hx : x ∈ P.R) (h : P.η ⟨x, hx⟩ ≠ 0) : IsUnitIn P.R x := by
  by_contra hu; exact h ((P.ker ⟨x, hx⟩).mpr hu)

theorem isImageUntiltPoint_liftedUntiltPoint (hloc : ∀ x ∈ P.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn P.R b ∧ x = a / b) (t : Fin n → UntiltField V P.ξ) :
    IsImageUntiltPoint P (liftedUntiltPoint P A hA z hz t) := by
  refine ⟨rfl, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x hx hx' => ?_⟩
  · obtain ⟨a, ha, b, hb, hub, rfl⟩ := hloc x hx
    have hbq : (⟨mvPolynomialEvalCoords A z (MvPolynomial.C ⟨b, hb⟩), mvPolynomialEvalCoords_mem_adjoinCoords A z _⟩ : adjoinCoords A z) ∉
        RingHom.ker (evalCoordsHom P A hA z hz t : adjoinCoords A z →+* UntiltField V P.ξ) := by
      rw [RingHom.mem_ker]
      show evalCoordsHom P A hA z hz t _ ≠ 0
      rw [evalCoordsHom_C]; exact eval_ne_zero_of_isUnitIn P _ hub
    have h1 := inv_mem_localizationAt (adjoinCoords A z) _ hbq
    have h2 := le_localizationAt (adjoinCoords A z) (RingHom.ker (evalCoordsHom P A hA z hz t))
      (mvPolynomialEvalCoords_mem_adjoinCoords A z (MvPolynomial.C ⟨a, ha⟩))
    have e : algebraMap K Kh (a / b) = mvPolynomialEvalCoords A z (MvPolynomial.C ⟨a, ha⟩) * (mvPolynomialEvalCoords A z (MvPolynomial.C ⟨b, hb⟩))⁻¹ := by
      rw [mvPolynomialEvalCoords_C, mvPolynomialEvalCoords_C, map_div₀, div_eq_mul_inv]
    rw [e]
    exact Subalgebra.mul_mem _ h2 h1
  · obtain ⟨a', b', hb', e⟩ := exists_mul_eq_of_mem_localizationAt (adjoinCoords A z) _ inferInstance _ hx
    obtain ⟨ma, hma⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z a'.2
    obtain ⟨mb, hmb⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z b'.2
    have hpoly : MvPolynomial.C x * MvPolynomial.map A.val.toRingHom mb = MvPolynomial.map A.val.toRingHom ma := by
      apply hz
      rw [map_mul, MvPolynomial.aeval_C, ← mvPolynomialEvalCoords_eq_aeval, ← mvPolynomialEvalCoords_eq_aeval, hma, hmb]
      exact e
    have hne : MvPolynomial.eval₂ (untiltHomRestrict P A hA) t mb ≠ 0 := by
      have : b' = ⟨mvPolynomialEvalCoords A z mb, mvPolynomialEvalCoords_mem_adjoinCoords A z mb⟩ := Subtype.ext hmb.symm
      rw [← evalCoordsHom_mvPolynomialEvalCoords P A hA z hz t, ← this]
      intro h0; exact hb' (RingHom.mem_ker.mpr h0)
    obtain ⟨β, hβ⟩ : ∃ β, untiltHomRestrict P A hA (mb.coeff β) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [MvPolynomial.eval₂_eq]
      exact Finset.sum_eq_zero fun β _ => by rw [hall β, zero_mul]
    have hc := congrArg (MvPolynomial.coeff β) hpoly
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hc
    have hu : IsUnitIn P.R ((mb.coeff β : A) : K) := isUnitIn_of_eval_ne_zero P _ hβ
    have hxe : x = ((ma.coeff β : A) : K) * ((mb.coeff β : A) : K)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hu.2.1]; exact hc
    rw [hxe]
    exact Subalgebra.mul_mem _ (hA (ma.coeff β).2) hu.2.2
  · obtain ⟨a, ha, b, hb, hub, hxab⟩ := hloc x hx
    have hb0 : b ≠ 0 := hub.2.1
    have hxb : x * b = a := by rw [hxab, div_mul_cancel₀ _ hb0]
    set Ph := liftedUntiltPoint P A hA z hz t
    have hbR : algebraMap K Kh b ∈ Ph.R := by
      rw [← mvPolynomialEvalCoords_C A z ⟨b, hb⟩]; exact adjoinCoords_le_liftedUntiltPoint_support P A hA z hz t (mvPolynomialEvalCoords_mem_adjoinCoords A z _)
    have haR : algebraMap K Kh a ∈ Ph.R := by
      rw [← mvPolynomialEvalCoords_C A z ⟨a, ha⟩]; exact adjoinCoords_le_liftedUntiltPoint_support P A hA z hz t (mvPolynomialEvalCoords_mem_adjoinCoords A z _)
    have eq1 : (⟨algebraMap K Kh x, hx'⟩ : Ph.R) * ⟨algebraMap K Kh b, hbR⟩ = ⟨algebraMap K Kh a, haR⟩ :=
      Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; rw [← map_mul, hxb])
    have eq2 : (⟨x, hx⟩ : P.R) * ⟨b, hA hb⟩ = ⟨a, hA ha⟩ := Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; exact hxb)
    have hb' : Ph.η ⟨algebraMap K Kh b, hbR⟩ = P.η ⟨b, hA hb⟩ := by
      have h := liftedUntiltPoint_eval P A hA z hz t (MvPolynomial.C ⟨b, hb⟩) (by rw [mvPolynomialEvalCoords_C]; exact hbR)
      rw [MvPolynomial.eval₂_C] at h
      have e' : (⟨mvPolynomialEvalCoords A z (MvPolynomial.C ⟨b, hb⟩), by rw [mvPolynomialEvalCoords_C]; exact hbR⟩ : Ph.R) = ⟨algebraMap K Kh b, hbR⟩ :=
        Subtype.ext (mvPolynomialEvalCoords_C A z ⟨b, hb⟩)
      rw [e'] at h; exact h
    have ha' : Ph.η ⟨algebraMap K Kh a, haR⟩ = P.η ⟨a, hA ha⟩ := by
      have h := liftedUntiltPoint_eval P A hA z hz t (MvPolynomial.C ⟨a, ha⟩) (by rw [mvPolynomialEvalCoords_C]; exact haR)
      rw [MvPolynomial.eval₂_C] at h
      have e' : (⟨mvPolynomialEvalCoords A z (MvPolynomial.C ⟨a, ha⟩), by rw [mvPolynomialEvalCoords_C]; exact haR⟩ : Ph.R) = ⟨algebraMap K Kh a, haR⟩ :=
        Subtype.ext (mvPolynomialEvalCoords_C A z ⟨a, ha⟩)
      rw [e'] at h; exact h
    have h1 := congrArg Ph.η eq1
    have h2 := congrArg P.η eq2
    rw [map_mul, hb', ha'] at h1
    rw [map_mul] at h2
    have hne := eval_ne_zero_of_isUnitIn P (hA hb) hub
    show Ph.η _ = P.η ⟨x, hx⟩
    exact mul_right_cancel₀ (M₀ := UntiltField V P.ξ) hne (h1.trans h2.symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
