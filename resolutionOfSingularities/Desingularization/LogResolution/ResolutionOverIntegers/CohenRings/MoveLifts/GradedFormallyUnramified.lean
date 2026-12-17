import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TwistedKaehlerDifferentials
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedFormallyUnramifiedAfterInverting TensorProduct

theorem gradedFormallyUnramifiedAfterInverting (k : Type u) [Field k] : GradedFormallyUnramifiedAfterInverting k := by
  intro K _ _ j G A σ _ z π hI hz hπ hft hunr
  let _ : Algebra (MvPolynomial σ ℤ) A := (MvPolynomial.aeval (R := ℤ) z).toRingHom.toAlgebra
  have _ : Module.Finite A (KaehlerDifferential (MvPolynomial σ ℤ) A) :=
    Module.Finite.of_surjective (KaehlerDifferential.map ℤ (MvPolynomial σ ℤ) A A)
      (KaehlerDifferential.map_surjective ℤ (MvPolynomial σ ℤ) A)
  have halg : ∀ r, algebraMap (MvPolynomial σ ℤ) A r = MvPolynomial.aeval z r := fun _ => rfl
  have hloc : ∀ (L : Type u) [CommRing L] [Algebra A L],
      ((algebraMap A L).comp (MvPolynomial.aeval (R := ℤ) z).toRingHom).FormallyUnramified →
      @Algebra.FormallyUnramified (MvPolynomial σ ℤ) L _ _
        ((algebraMap A L).comp (algebraMap (MvPolynomial σ ℤ) A)).toAlgebra := fun L _ _ h => h
  have hR : ∀ r : MvPolynomial σ ℤ, coeffwiseDifferential (MvPolynomial σ ℤ) A j (coaction G hI (algebraMap _ A r)) = 0 := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : ((algebraMap (MvPolynomial σ ℤ) A (MvPolynomial.C c) : A) : K) ∈ G.pc 0 := by
        rw [halg, MvPolynomial.aeval_C, eq_intCast, SubringClass.coe_intCast, ← zsmul_one]
        exact zsmul_mem G.one c
      rw [coaction_apply, degreeDecomposition_of_mem_component G hI hc, coeffwiseDifferential_single, Derivation.map_algebraMap, tmul_zero]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p s hp =>
      obtain ⟨l, hl⟩ := hz s
      have hX : coeffwiseDifferential (MvPolynomial σ ℤ) A j (coaction G hI (algebraMap (MvPolynomial σ ℤ) A (MvPolynomial.X s))) = 0 := by
        have hs : ((algebraMap (MvPolynomial σ ℤ) A (MvPolynomial.X s) : A) : K) ∈ G.pc l := by
          rw [halg, MvPolynomial.aeval_X]; exact hl
        rw [coaction_apply, degreeDecomposition_of_mem_component G hI hs, coeffwiseDifferential_single, Derivation.map_algebraMap, tmul_zero]
      rw [map_mul, map_mul, coeffwiseDifferential_mul, hp, hX, smul_zero, smul_zero, add_zero]
  set I := Module.annihilator A (KaehlerDifferential (MvPolynomial σ ℤ) A) with hIdef
  have hsupp : Module.support A (KaehlerDifferential (MvPolynomial σ ℤ) A) = PrimeSpectrum.zeroLocus (I : Set A) :=
    Module.support_eq_zeroLocus
  have htop : I ⊔ Ideal.span {π} = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hQ.isPrime
    have hπQ : π ∈ Q := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self π))
    have h2 : (⟨Q, hQ.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.unramifiedLocus (MvPolynomial σ ℤ) A := by
      have h1 := hloc _ (hunr Q hπQ)
      show Algebra.FormallyUnramified (MvPolynomial σ ℤ) (Localization.AtPrime Q)
      convert h1
      exact Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply (MvPolynomial σ ℤ) A _ r)
    rw [Algebra.unramifiedLocus_eq_compl_support, hsupp] at h2
    exact h2 (fun x hx => hle (Ideal.mem_sup_left hx))
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ I ⊔ Ideal.span {π})
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hw
  obtain ⟨d, hd⟩ := hπ
  refine ⟨(coaction G hI y).coeff 0, isHomogeneousDecomposition_degreeDecomposition G hI y 0, ?_, ?_⟩
  · have h0 := congrArg (fun x => (coaction G hI x).coeff 0) hyw
    simp only [map_add, map_mul, map_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h0
    rw [coaction_apply G hI π, degreeDecomposition_of_mem_component G hI hd, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (-d)
      (fun m _ => eq_neg_iff_add_eq_zero.symm),
      show (1 : AddMonoidAlgebra A (Fin j → ℤ)) = AddMonoidAlgebra.single 0 1 from rfl,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
    exact Ideal.mem_span_singleton'.mpr ⟨-(coaction G hI g).coeff (-d), by linear_combination -h0⟩
  · have hf := coaction_coeff_zero_mem_annihilator (MvPolynomial σ ℤ) G hI hR hy
    have hB : ↑(PrimeSpectrum.basicOpen ((coaction G hI y).coeff 0)) ⊆
        Algebra.unramifiedLocus (MvPolynomial σ ℤ) A := by
      rw [Algebra.unramifiedLocus_eq_compl_support, hsupp]
      intro q hq hq'
      exact hq (hq' hf)
    have h3 := (Algebra.basicOpen_subset_unramifiedLocus_iff).mp hB
    show @Algebra.FormallyUnramified (MvPolynomial σ ℤ) (Localization.Away ((coaction G hI y).coeff 0)) _ _
      ((algebraMap A _).comp (algebraMap (MvPolynomial σ ℤ) A)).toAlgebra
    convert h3
    exact Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply (MvPolynomial σ ℤ) A _ r).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
