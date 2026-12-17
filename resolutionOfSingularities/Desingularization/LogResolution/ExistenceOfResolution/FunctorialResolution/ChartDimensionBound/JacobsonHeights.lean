import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.FlatnessOverIntPolynomials
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.JacobsonHeights
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpr : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
    have hmem : x ∈ Ideal.span {(q : ℤ)} := (Ideal.mem_sInf.1 hx) ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have h2 : q ∣ x.natAbs := Int.natCast_dvd.mp hmem
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) h2
    omega
  · have : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.isJacobsonRing_int

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.add_one_le_height_of_isMaximal_mvPolynomial_int :
    ∀ (s : ℕ) (m : Ideal (MvPolynomial (Fin s) ℤ)), m.IsMaximal → ((s : ℕ∞) + 1) ≤ m.height
  | 0, m, hm => by
    let e := (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toRingEquiv
    set M := m.map e
    have : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hMh : M.height = m.height := RingEquiv.height_map e m
    have h1 : M.height = 1 := IsPrincipalIdealRing.height_eq_one_of_isMaximal M Int.not_isField
    rw [← hMh, h1]; simp
  | s + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv ℤ s).toRingEquiv
    set M := m.map e
    have : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hMh : M.height = m.height := RingEquiv.height_map e m
    set q := M.under (MvPolynomial (Fin s) ℤ)
    have hq : q.IsMaximal := by
      have := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
      simpa [q, Ideal.under_def, Polynomial.algebraMap_eq] using this
    have : M.LiesOver q := Ideal.over_under (A := MvPolynomial (Fin s) ℤ) M
    have h1 := Polynomial.height_eq_height_add_one q M
    have h2 := add_one_le_height_of_isMaximal_mvPolynomial_int s q hq
    rw [← hMh, h1]
    push_cast
    exact add_le_add h2 le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.exists_maximal_le_height_map_quotient {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, f.FiniteType) (Q : Ideal S) [hQ : Q.IsPrime]
    (hpQ : ((p : ℕ) : S) ∈ Q) (hFQ : C.equation p ∈ Q) :
    ∃ (m : Ideal S) (_ : m.IsMaximal), Q ≤ m ∧
      (n : ℕ∞) ≤ (m.map (Ideal.Quotient.mk (Ideal.span {C.equation p}))).height := by
  obtain ⟨m, hm, hQm⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  refine ⟨m, hm, hQm, ?_⟩
  let : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType C.τ C.etale C.eft
  have : IsNoetherianRing S := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TrivialChart.isNoetherianRing_of_essFiniteType_intMvPolynomial n S
  have hht : m.height = (m.comap (algebraMap (MvPolynomial (Fin n) ℤ) S)).height :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.height_eq_height_comap_of_unramified (MvPolynomial (Fin n) ℤ) S m
  have hm0 : (m.comap (algebraMap (MvPolynomial (Fin n) ℤ) S)).IsMaximal := by
    let : Field (S ⧸ m) := Ideal.Quotient.field m
    have hpm : Ideal.span {((p : ℕ) : S)} ≤ m := (Ideal.span_singleton_le_iff_mem _).2 (hQm hpQ)
    have hft1 : (Int.castRingHom (S ⧸ m)).FiniteType := by
      have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.intCast_finiteType_quotient_prime (p := p) hft
      have : Int.castRingHom (S ⧸ m) = (Ideal.Quotient.factor hpm).comp (Int.castRingHom _) :=
        RingHom.ext_int _ _
      rw [this]
      exact h0.comp_surjective (Ideal.Quotient.factor_surjective hpm)
    have : Algebra.FiniteType ℤ (S ⧸ m) := by
      rw [← RingHom.finiteType_algebraMap]; exact hft1
    have : Module.Finite ℤ (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (S ⧸ m)
    let ψ : MvPolynomial (Fin n) ℤ →+* S ⧸ m := (Ideal.Quotient.mk m).comp C.τ
    let : Algebra (MvPolynomial (Fin n) ℤ) (S ⧸ m) := ψ.toAlgebra
    have hi : (algebraMap ℤ (S ⧸ m)).IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
    have hi2 : ψ.IsIntegral := RingHom.IsIntegral.tower_top (Int.castRingHom _) ψ (by
      rw [show ψ.comp (Int.castRingHom _) = algebraMap ℤ (S ⧸ m) from RingHom.ext_int _ _]; exact hi)
    have : Algebra.IsIntegral (MvPolynomial (Fin n) ℤ) (S ⧸ m) := ⟨fun x => hi2 x⟩
    have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin n) ℤ) (⊥ : Ideal (S ⧸ m))
    have e : m.comap (algebraMap (MvPolynomial (Fin n) ℤ) S) =
        (⊥ : Ideal (S ⧸ m)).comap (algebraMap (MvPolynomial (Fin n) ℤ) (S ⧸ m)) := by
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_bot, RingHom.algebraMap_toAlgebra, ψ, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem]
    rw [e]; exact hmax
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.add_one_le_height_of_isMaximal_mvPolynomial_int n _ hm0
  have h2 := Ideal.height_le_height_add_one_of_mem (p := m) (hQm hFQ)
  rw [hht] at h2
  have h3 : (n : ℕ∞) + 1 ≤ (m.map (Ideal.Quotient.mk (Ideal.span {C.equation p}))).height + 1 := h1.trans h2
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionBound.JacobsonHeights
