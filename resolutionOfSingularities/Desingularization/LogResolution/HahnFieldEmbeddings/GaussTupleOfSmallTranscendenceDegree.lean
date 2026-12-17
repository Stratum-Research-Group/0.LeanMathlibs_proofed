import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies
import Desingularization.HahnEmbedding.FixingPairSubgroup
import Desingularization.LogResolution.HahnFieldEmbeddings.AlgebraicMatroid
import Desingularization.HahnEmbedding.ClosureMembership
import Desingularization.LogResolution.ValuationCharts.RationalRankTrdeg
import Desingularization.LogResolution.HahnFieldEmbeddings.ResidueClassAutomorphisms
import Desingularization.HahnEmbedding.GaussFamily
import Desingularization.HahnEmbedding.CoefficientsOutsideClosure
import Desingularization.HahnEmbedding.RelativeIndependence
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LargeResidueField
open Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid

universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem trdeg_sup_adjoin_le_add_card {Ω : Type u} [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω)
    (s : Finset Ω) :
    Algebra.trdeg k (L ⊔ adjoin k (s : Set Ω) : IntermediateField k Ω) ≤
      Algebra.trdeg k L + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : L ⊔ adjoin k ((∅ : Finset Ω) : Set Ω) = L := by simp
    rw [e]; simp
  | insert a s ha ih =>
    have e : L ⊔ adjoin k ((insert a s : Finset Ω) : Set Ω) = (L ⊔ adjoin k (s : Set Ω)) ⊔ k⟮a⟯ := by
      rw [Finset.coe_insert, Set.insert_eq, adjoin_union, sup_comm (adjoin k {a}), ← sup_assoc]
    rw [e, Finset.card_insert_of_notMem ha]
    refine (Desingularization.LogResolution.LocalUniformizationCharts.TranscendenceDegreeBounds.trdeg_sup_adjoin_simple_le _ a).trans ?_
    push_cast
    rw [← add_assoc]
    exact add_le_add ih le_rfl

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem exists_isGaussTuple_of_trdeg_lt_infinite [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hL : Algebra.trdeg k L < Cardinal.aleph0) (n : ℕ)
    (r : Fin n → ℝ≥0) (hr : ∀ i, 0 < r i) :
    ∃ b : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ, PushedBall.IsGaussTuple (PushedBall.normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L.val b r := by
  classical
  let s : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Desingularization.AbsorbingWords.RealHahnSeries.single (-Real.log (r i)) 1
  have hs : ∀ i, ‖s i‖ = r i := fun i => by
    simp only [s]
    rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_single_of_ne_zero _ one_ne_zero, neg_neg, Real.exp_log (by exact_mod_cast hr i)]
  let L' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
    L ⊔ adjoin k ((Finset.univ.image s : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Set (Desingularization.AbsorbingWords.RealHahnSeries κ))
  have hsL : ∀ i, s i ∈ L' := fun i =>
    (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ (by simp))
  have hLL : L ≤ L' := le_sup_left
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Algebra.trdeg k L' ≤ m := by
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hL
    refine ⟨m + (Finset.univ.image s).card, ?_⟩
    have := trdeg_sup_adjoin_le_add_card L (Finset.univ.image s)
    rw [hm] at this
    exact_mod_cast this
  let Q : L' →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := L'.val
  have hF := Desingularization.AbsorbingWords.GaussPointIsometries.isRkFinite_residueIntermediateField hm Q
  obtain ⟨α, hα⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_isGenericTupleOver (L := k) hinf hF n
  have hsub : ((⊥ : IntermediateField k κ) : Set κ) ⊆ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q : Set κ) :=
    fun x hx => (bot_le (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q)) hx
  have hbot : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite ((⊥ : IntermediateField k κ) : Set κ) := hF.subset hsub
  have hind : AlgebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) α :=
    (FiberGroupWords.isGenericTupleOver_iff_algebraicIndependent hbot hF bot_le).1 ((FiberGroupWords.isGenericTupleOver_iff_eRk hbot hsub).2 hα)
  have hG : Desingularization.AbsorbingWords.IsGaussPoint Q (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α i)) :=
    Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (by simpa using hind)
  have hα0 : ∀ i, α i ≠ 0 := fun i => hind.ne_zero i
  refine ⟨fun i => s i * Desingularization.AbsorbingWords.RealHahnSeries.C (α i), fun i => ?_, fun p d => ?_⟩
  · apply NNReal.coe_injective
    change ‖s i * Desingularization.AbsorbingWords.RealHahnSeries.C (α i)‖ = (r i : ℝ)
    rw [norm_mul, hs, Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero (hα0 i), mul_one]
  · let c : (Fin n →₀ ℕ) → L' := fun m' =>
      IntermediateField.inclusion hLL (MvPolynomial.coeff m' p : L) * ∏ i, (⟨s i, hsL i⟩ : L') ^ m' i
    have hc : ∀ m', (Q (c m') : Desingularization.AbsorbingWords.RealHahnSeries κ) = ((MvPolynomial.coeff m' p : L) : Desingularization.AbsorbingWords.RealHahnSeries κ) * ∏ i, s i ^ m' i := fun m' => by
      simp [c, Q]
    let p' : MvPolynomial (Fin n) L' := ∑ m' ∈ p.support, MvPolynomial.monomial m' (c m')
    have hcoeff : p'.coeff d = c d := by
      simp only [p', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · have : MvPolynomial.coeff d p = 0 := by simpa using h
        simp only [c, this, map_zero, zero_mul]
    have heval : MvPolynomial.eval₂ (Q : L' →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α i)) p' =
        MvPolynomial.eval₂ (L.val : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => s i * Desingularization.AbsorbingWords.RealHahnSeries.C (α i)) p := by
      conv_rhs => rw [MvPolynomial.eval₂_eq']
      simp only [p', MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      simp only [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      refine Finset.sum_congr rfl fun m' _ => ?_
      change (Q (c m') : Desingularization.AbsorbingWords.RealHahnSeries κ) * _ = _
      rw [hc, mul_assoc, ← Finset.prod_mul_distrib]
      simp [mul_pow]
    have := hG.2 p' d
    rw [hcoeff, heval, hc] at this
    simp only [PushedBall.normValuation, NormedField.valuation_apply]
    rw [← NNReal.coe_le_coe]
    push_cast
    refine le_trans (le_of_eq ?_) this
    rw [norm_mul, norm_prod]
    simp [norm_pow, hs]

end
end Desingularization.LogResolution.AdditiveWords.LargeResidueField
