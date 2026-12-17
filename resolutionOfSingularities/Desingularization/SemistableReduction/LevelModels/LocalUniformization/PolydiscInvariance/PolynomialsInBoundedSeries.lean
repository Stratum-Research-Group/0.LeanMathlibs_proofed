import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussNormBoundedCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type} {η : SeminormPoint vk K}

theorem boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] : (boundedAlgebraicSeriesAlgebra η σ).restrictScalars vk.integer ≤ boundedSubalgebra hG hR σ := by
  intro F hF
  have hF' : F ∈ Algebra.adjoin k (boundedAlgebraicSeries η σ) := hF
  show IsBoundedCoeff η F
  induction hF' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨t, ht⟩, -⟩ := hx
    exact ⟨t, (isBoundedOnPolydisc_one_iff hR).1 ht⟩
  | algebraMap c => rw [MvPowerSeries.algebraMap_apply]; exact isBoundedCoeff_C _
  | add x y _ _ hx hy => exact isBoundedCoeff_add hR (hx ‹_›) (hy ‹_›)
  | mul x y _ _ hx hy => exact isBoundedCoeff_mul hG hR (hx ‹_›) (hy ‹_›)

theorem coeff_X_sub_C_mem {o A : Type*} [CommRing o] [CommRing A] [Algebra o A] (S : Subalgebra o A) {c : A} (hc : c ∈ S)
    (i : ℕ) : (Polynomial.X - Polynomial.C c).coeff i ∈ S := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  exact S.sub_mem (by split_ifs; exacts [S.one_mem, S.zero_mem]) (by split_ifs; exacts [hc, S.zero_mem])

theorem C_mem_polynomialSubalgebra (f : K) : (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ :=
  Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)

theorem X_mem_polynomialSubalgebra (i : σ) : (X i : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem mem_boundedAlgebraicSeries_of_isBoundedCoeff (hR : η.R = ⊤) {F : MvPowerSeries σ K} (hb : IsBoundedCoeff η F)
    (hp : F ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) : F ∈ boundedAlgebraicSeries η σ := by
  obtain ⟨t, ht⟩ := hb
  refine ⟨⟨t, (isBoundedOnPolydisc_one_iff hR).2 ht⟩, Polynomial.X - Polynomial.C F, Polynomial.X_sub_C_ne_zero F,
    coeff_X_sub_C_mem _ hp, by simp⟩

theorem C_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (f : K) : (C f : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isBoundedCoeff hR (isBoundedCoeff_C f) (C_mem_polynomialSubalgebra f))

theorem X_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (i : σ) : (X i : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isBoundedCoeff hR (isBoundedCoeff_X i) (X_mem_polynomialSubalgebra i))

theorem coe_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (p : MvPolynomial σ K) : (p : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact C_mem_boundedAlgebraicSeriesAlgebra hR a
  | add p q hp hq => rw [MvPolynomial.coe_add]; exact (boundedAlgebraicSeriesAlgebra η σ).add_mem hp hq
  | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact (boundedAlgebraicSeriesAlgebra η σ).mul_mem hp (X_mem_boundedAlgebraicSeriesAlgebra hR i)

noncomputable def coeAlgHom (k : Type u) [Field k] [Algebra k K] : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K :=
  { MvPolynomial.coeToMvPowerSeries.ringHom with
    commutes' := fun c => by
      simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.algebraMap_apply,
        MvPowerSeries.algebraMap_apply] }

theorem coeAlgHom_apply (p : MvPolynomial σ K) : (coeAlgHom k p : MvPowerSeries σ K) = (p : MvPowerSeries σ K) := rfl

theorem coeAlgHom_injective : Function.Injective (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K) :=
  MvPolynomial.coe_injective σ K

theorem polynomialSubalgebra_le_range_coeAlgHom : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ ≤
    (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K).range.restrictScalars vk.integer := by
  refine Algebra.adjoin_le ?_
  rintro F (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨MvPolynomial.C f, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeAlgHom_apply, MvPolynomial.coe_C]⟩
  · exact ⟨MvPolynomial.X i, by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeAlgHom_apply, MvPolynomial.coe_X]⟩

noncomputable def coeBoundedAlgHom (hR : η.R = ⊤) : MvPolynomial σ K →ₐ[k] boundedAlgebraicSeriesAlgebra η σ :=
  (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K).codRestrict (boundedAlgebraicSeriesAlgebra η σ) (fun p => coe_mem_boundedAlgebraicSeriesAlgebra hR p)

theorem coe_coeBoundedAlgHom (hR : η.R = ⊤) (p : MvPolynomial σ K) : ((coeBoundedAlgHom hR p : boundedAlgebraicSeriesAlgebra η σ) : MvPowerSeries σ K) = p := rfl

theorem coeBoundedAlgHom_injective (hR : η.R = ⊤) : Function.Injective (coeBoundedAlgHom (σ := σ) hR) := fun p q h =>
  coeAlgHom_injective (k := k) (congrArg Subtype.val h)
