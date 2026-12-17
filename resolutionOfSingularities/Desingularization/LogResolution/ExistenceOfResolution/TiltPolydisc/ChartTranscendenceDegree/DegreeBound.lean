import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.QuasiFiniteCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DegreeBound
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.aeval_coord_eq {n : ℕ} {T D : Type*} [CommRing T] [CommRing D] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (γ : T →+* D)
    (c : MvPolynomial (Fin n) ℤ) : MvPolynomial.aeval (R := ℤ) (fun j => γ (C.coord j)) c = γ (C.τ c) := by
  have h : (MvPolynomial.aeval (R := ℤ) (fun j => γ (C.coord j))).toRingHom = γ.comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int
        ((MvPolynomial.aeval (R := ℤ) (fun j => γ (C.coord j))).toRingHom.comp MvPolynomial.C)
        ((γ.comp C.τ).comp MvPolynomial.C)) a
    · intro i; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  exact RingHom.congr_fun h c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isAlgebraic_over_aeval_range {n : ℕ} {T D : Type*} [CommRing T] [CommRing D] [IsDomain D] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T)
    (γ : T →+* D) (r : Ideal T) (hunit : ∀ m ∉ r, γ m ≠ 0)
    (hfrac : ∀ b : D, ∃ y m : T, m ∉ r ∧ γ m * b = γ y) :
    Algebra.IsAlgebraic (MvPolynomial.aeval (R := ℤ) (fun j => γ (C.coord j))).range D := by
  set ψ := MvPolynomial.aeval (R := ℤ) (fun j => γ (C.coord j)) with hψdef
  set R' := ψ.range
  set D' := γ.toIntAlgHom.range
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.quasiFinite_coordinates C
  letI : Algebra (MvPolynomial (Fin n) ℤ) D' :=
    (γ.toIntAlgHom.rangeRestrict.toRingHom.comp C.τ).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) R' := ψ.rangeRestrict.toRingHom.toAlgebra
  have hle : R' ≤ D' := by
    rintro x ⟨c, rfl⟩
    exact ⟨C.τ c, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.aeval_coord_eq C γ c).symm⟩
  letI : Algebra R' D' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin n) ℤ) R' D' := IsScalarTower.of_algebraMap_eq (fun c =>
    Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.aeval_coord_eq C γ c).symm)
  let f : T →ₐ[MvPolynomial (Fin n) ℤ] D' :=
    { γ.toIntAlgHom.rangeRestrict.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.QuasiFinite (MvPolynomial (Fin n) ℤ) D' :=
    Algebra.QuasiFinite.of_surjective_algHom f (γ.toIntAlgHom.rangeRestrict_surjective)
  haveI : Algebra.QuasiFinite R' D' :=
    Algebra.QuasiFinite.of_restrictScalars (MvPolynomial (Fin n) ℤ) R' D'
  haveI : Algebra.IsAlgebraic R' D' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isAlgebraic_of_quasiFinite R' D'
  haveI : Algebra.IsAlgebraic D' D := by
    refine ⟨fun b => ?_⟩
    obtain ⟨y, m, hm, hb⟩ := hfrac b
    refine ⟨Polynomial.C (⟨γ m, m, rfl⟩ : D') * Polynomial.X - Polynomial.C (⟨γ y, y, rfl⟩ : D'), ?_, ?_⟩
    · intro h
      have := congrArg (fun P => Polynomial.coeff P 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_pos,
        Polynomial.coeff_zero] at this
      simp at this
      exact hunit m hm (congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change γ m * b - γ y = 0
      rw [hb, sub_self]
  haveI : IsScalarTower R' D' D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsAlgebraic.trans R' D' D

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.aeval_map_intCast_eq {Λ : Type*} [CommRing Λ] {n : ℕ} {T D : Type*} [CommRing T] [CommRing D]
    [Algebra Λ D] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (γ : T →+* D) (c : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (R := Λ) (fun j => γ (C.coord j)) (MvPolynomial.map (Int.castRingHom Λ) c) =
      γ (C.τ c) := by
  have h : (MvPolynomial.aeval (R := Λ) (fun j => γ (C.coord j))).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom Λ)) = γ.comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int
        (((MvPolynomial.aeval (R := Λ) (fun j => γ (C.coord j))).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom Λ))).comp MvPolynomial.C)
        ((γ.comp C.τ).comp MvPolynomial.C)) a
    · intro i; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  exact RingHom.congr_fun h c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.trdeg_lt_of_poly_eq_zero {Λ : Type*} [CommRing Λ] {n : ℕ} {T D : Type*} [CommRing T] [CommRing D] [IsDomain D]
    [Algebra Λ D] (hinjΛ : Function.Injective (algebraMap Λ D))
    (hZ : Function.Injective (Int.castRingHom Λ))
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (γ : T →+* D) (r : Ideal T) (hunit : ∀ m ∉ r, γ m ≠ 0)
    (hfrac : ∀ b : D, ∃ y m : T, m ∉ r ∧ γ m * b = γ y)
    (c : MvPolynomial (Fin n) ℤ) (hc0 : c ≠ 0) (hc : γ (C.τ c) = 0) :
    Algebra.trdeg Λ D < n := by
  classical
  set f : Fin n → D := fun j => γ (C.coord j) with hfdef
  set s := Set.range f
  haveI hR' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isAlgebraic_over_aeval_range C γ r hunit hfrac
  set R' := (MvPolynomial.aeval (R := ℤ) f).range
  have hsub : s ⊆ ((Algebra.adjoin Λ s).restrictScalars ℤ : Set D) := fun x hx =>
    (Algebra.subset_adjoin hx : x ∈ Algebra.adjoin Λ s)
  have hle0 : Algebra.adjoin ℤ s ≤ (Algebra.adjoin Λ s).restrictScalars ℤ := Algebra.adjoin_le hsub
  have hR'eq : Algebra.adjoin ℤ s = R' := Algebra.adjoin_range_eq_range_aeval ℤ f
  have hle : R' ≤ (Algebra.adjoin Λ s).restrictScalars ℤ := hR'eq ▸ hle0
  letI : Algebra R' (Algebra.adjoin Λ s) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower R' (Algebra.adjoin Λ s) D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin Λ s) D :=
    ⟨fun x => (hR'.isAlgebraic x).extendScalars (Subalgebra.inclusion_injective hle)⟩
  haveI : Nontrivial Λ := hZ.nontrivial
  haveI : FaithfulSMul Λ D := (faithfulSMul_iff_algebraMap_injective Λ D).mpr hinjΛ
  obtain ⟨tb, htb, hb⟩ := exists_isTranscendenceBasis_subset (R := Λ) s
  rw [← hb.cardinalMk_eq_trdeg]
  have hsfin : s.Finite := Set.finite_range _
  have htbfin : tb.Finite := hsfin.subset htb
  rw [← Set.cast_ncard htbfin]
  have hs_eq : s = ↑(Finset.univ.image f) := by simp [s]
  have hscard : s.ncard = (Finset.univ.image f).card := by rw [hs_eq, Set.ncard_coe_finset]
  have h2 : s.ncard ≤ n := by
    rw [hscard]; exact (Finset.card_image_le).trans (by simp)
  have h1 : tb.ncard ≤ s.ncard := Set.ncard_le_ncard htb hsfin
  have hlt : tb.ncard < n := by
    by_contra hge
    push Not at hge
    have heq : tb = s := Set.eq_of_subset_of_ncard_le htb (by omega) hsfin
    have hinj : Function.Injective f := by
      have hc' : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
        rw [← hscard, Finset.card_univ, Fintype.card_fin]; omega
      have := Finset.card_image_iff.mp hc'
      intro a b hab
      exact this (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
    have hind : AlgebraicIndependent Λ f := by
      have h := hb.1
      subst heq
      exact (algebraicIndependent_subtype_range hinj).mp h
    have h0 : MvPolynomial.aeval (R := Λ) f (MvPolynomial.map (Int.castRingHom Λ) c) =
        MvPolynomial.aeval (R := Λ) f 0 := by
      rw [map_zero, hfdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.aeval_map_intCast_eq C γ c, hc]
    have := hind h0
    exact hc0 (MvPolynomial.map_injective _ hZ (this.trans (map_zero _).symm))
  exact_mod_cast hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.DegreeBound
