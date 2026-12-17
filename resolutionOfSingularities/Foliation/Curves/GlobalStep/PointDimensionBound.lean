import Foliation.Curves.GlobalStep.LocalStructureInduction

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep

universe u

theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum S => (⟨Ideal.comap (algebraMap R S) P.asIdeal, inferInstance⟩ : PrimeSpectrum R)) ?_
  intro P Q hPQ
  have hlt : P.asIdeal < Q.asIdeal := hPQ
  obtain ⟨hle, x, hxQ, hxP⟩ := SetLike.lt_iff_le_and_exists.mp hlt
  show Ideal.comap (algebraMap R S) P.asIdeal < Ideal.comap (algebraMap R S) Q.asIdeal
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hxQ, hxP⟩ (Algebra.IsIntegral.isIntegral x)

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem ringKrullDim_chart_le_card {A A₀ : Subalgebra k K} (hA : IsAffineChart A) (hA₀ : IsAffineChart A₀) {t : Finset K}
    (ht : Algebra.adjoin k (t : Set K) = A₀) : ringKrullDim A ≤ ((t.card : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨-, -, -, hft⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA
  obtain ⟨-, hfr₀, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA₀
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun x => hint x⟩
  have h1 : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := ringKrullDim_le_of_isIntegral
  have h2 : ringKrullDim (MvPolynomial (Fin s) k) = ((s : ℕ∞) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add]
  have hind : AlgebraicIndependent k (fun i : Fin s => ((g (MvPolynomial.X i) : A) : K)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : (MvPolynomial.aeval (fun i : Fin s => ((g (MvPolynomial.X i) : A) : K))) = (A.val).comp g :=
      MvPolynomial.algHom_ext (fun i => by simp)
    rw [this]
    exact Subtype.val_injective.comp hinj
  have hle1 := hind.lift_cardinalMk_le_trdeg
  subst ht
  have : IsFractionRing (Algebra.adjoin k (t : Set K)) K := hfr₀
  have : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set K)) K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors (Algebra.adjoin k (t : Set K)))
  have hle2 : Algebra.trdeg k K ≤ Cardinal.mk (t : Set K) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k (t : Set K)
  simp only [Finset.coe_sort_coe, Cardinal.mk_coe_finset] at hle2
  have hst : s ≤ t.card := by
    have h3 := hle1.trans (Cardinal.lift_le.2 hle2)
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at h3
    exact_mod_cast h3
  refine h1.trans (h2.le.trans ?_)
  exact_mod_cast hst

theorem ringKrullDim_le_of_mem_spec {A R : Subalgebra k K} (hRA : R ∈ spec A) : ringKrullDim R ≤ ringKrullDim A := by
  have hAR : A ≤ R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).2.1
  obtain ⟨p, hp, -, -, hloc⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hAR hRA
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have := hloc
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R]
  exact Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep

universe u

theorem pointKrullDimBounded : PointKrullDimBounded.{u} := by
  intro k K _ _ _ _
  have := perfectBaseField_of_charZero k
  by_cases h : ∃ A : Subalgebra k K, IsAffineChart A
  · obtain ⟨A₀, hA₀⟩ := h
    obtain ⟨t, ht⟩ := hA₀.1
    exact ⟨t.card, fun R ⟨A, hA, hRA⟩ => (ringKrullDim_le_of_mem_spec hRA).trans (ringKrullDim_chart_le_card hA hA₀ ht)⟩
  · exact ⟨0, fun R ⟨A, hA, _⟩ => absurd ⟨A, hA⟩ h⟩

end Foliation.Curves.GlobalStep
