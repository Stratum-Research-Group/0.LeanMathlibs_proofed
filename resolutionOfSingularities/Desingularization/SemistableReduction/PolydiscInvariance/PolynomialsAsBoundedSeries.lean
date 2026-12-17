import Desingularization.SemistableReduction.PolydiscInvariance.GaussNorm
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra (hG : WeightedBoundProperties k) (hR : η.R = ⊤) [Finite σ] : boundedAlgebraicSeriesAlgebra η σ ≤ boundedSubalgebra hG hR σ := by
  refine Algebra.adjoin_le fun F hF => ?_
  obtain ⟨⟨t, ht⟩, -⟩ := hF
  exact ⟨t, (isBoundedOnPolydisc_one_iff hR).1 ht⟩

theorem coeff_X_sub_C_mem {A : Type*} [CommRing A] [Algebra k A] (S : Subalgebra k A) {c : A} (hc : c ∈ S)
    (i : ℕ) : (Polynomial.X - Polynomial.C c).coeff i ∈ S := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  exact S.sub_mem (by split_ifs; exacts [S.one_mem, S.zero_mem]) (by split_ifs; exacts [hc, S.zero_mem])

theorem C_mem_polynomialSubalgebra (f : K) : (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ :=
  Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)

theorem X_mem_polynomialSubalgebra (i : σ) : (X i : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem mem_boundedAlgebraicSeries_of_isBoundedCoeffs (hR : η.R = ⊤) {F : MvPowerSeries σ K} (hb : IsBoundedCoeffs η F)
    (hp : F ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ) : F ∈ boundedAlgebraicSeries η σ := by
  obtain ⟨t, ht⟩ := hb
  refine ⟨⟨t, (isBoundedOnPolydisc_one_iff hR).2 ht⟩, Polynomial.X - Polynomial.C F, Polynomial.X_sub_C_ne_zero F,
    coeff_X_sub_C_mem _ hp, by simp⟩

theorem C_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (f : K) : (C f : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isBoundedCoeffs hR (isBoundedCoeffs_C f) (C_mem_polynomialSubalgebra f))

theorem X_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (i : σ) : (X i : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isBoundedCoeffs hR (isBoundedCoeffs_X i) (X_mem_polynomialSubalgebra i))

theorem coe_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (p : MvPolynomial σ K) : (p : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact C_mem_boundedAlgebraicSeriesAlgebra hR a
  | add p q hp hq => rw [MvPolynomial.coe_add]; exact (boundedAlgebraicSeriesAlgebra η σ).add_mem hp hq
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
    exact (boundedAlgebraicSeriesAlgebra η σ).mul_mem hp (X_mem_boundedAlgebraicSeriesAlgebra hR i)

noncomputable def coeAlgHom (k : Type u) [Field k] [Algebra k K] : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K :=
  { MvPolynomial.coeToMvPowerSeries.ringHom with
    commutes' := fun c => by
      simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.algebraMap_apply,
        MvPowerSeries.algebraMap_apply] }

theorem coeAlgHom_apply (p : MvPolynomial σ K) : (coeAlgHom k p : MvPowerSeries σ K) = (p : MvPowerSeries σ K) := rfl

theorem coeAlgHom_injective : Function.Injective (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K) :=
  MvPolynomial.coe_injective σ K

theorem polynomialSubalgebra_le_range_coeAlgHom : polynomialSubalgebra (⊤ : Subalgebra k K) σ ≤ (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K).range := by
  refine Algebra.adjoin_le ?_
  rintro F (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨MvPolynomial.C f, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeAlgHom_apply, MvPolynomial.coe_C]⟩
  · exact ⟨MvPolynomial.X i, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeAlgHom_apply, MvPolynomial.coe_X]⟩

noncomputable def polynomialToBounded (hR : η.R = ⊤) : MvPolynomial σ K →ₐ[k] boundedAlgebraicSeriesAlgebra η σ :=
  (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K).codRestrict (boundedAlgebraicSeriesAlgebra η σ) (fun p => coe_mem_boundedAlgebraicSeriesAlgebra hR p)

theorem coe_polynomialToBounded (hR : η.R = ⊤) (p : MvPolynomial σ K) : ((polynomialToBounded hR p : boundedAlgebraicSeriesAlgebra η σ) : MvPowerSeries σ K) = p := rfl

theorem polynomialToBounded_injective (hR : η.R = ⊤) : Function.Injective (polynomialToBounded (σ := σ) hR) := fun p q h =>
  coeAlgHom_injective (k := k) (congrArg Subtype.val h)

end Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
