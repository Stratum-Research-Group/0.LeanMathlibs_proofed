import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.EquivariantFamilies.ThetaActions
import Desingularization.SemistableReduction.EquivariantFamilies.LegalMoveSystem
import Desingularization.HahnEmbedding.FixingPairSubgroup
import Desingularization.SemistableReduction.EquivariantFamilies.AlgebraicMatroid
import Desingularization.HahnEmbedding.ClosureMembership
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid

universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem exists_isometric_algEquiv_extension_of_trdeg_lt [IsAlgClosed κ] (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hL : Algebra.trdeg k L < Cardinal.aleph0) (σ : L →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hσ : ∀ z : L, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) :
    ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hL
  have hn' : Algebra.trdeg k L ≤ n := hn.le
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_algEquiv_coeff_zero_eq (P := L.val) (Q := σ) (fun f => hσ f) (Desingularization.AbsorbingWords.GaussPointIsometries.isRkFinite_residueIntermediateField hn' _)
  obtain ⟨g, hg, -⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isometricAut_smul_embeddingClass_eq (P := L.val) (Q := σ) (fun f => hσ f) τ hτ
  rw [Desingularization.AbsorbingWords.smul_embeddingClass] at hg
  have hN := Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 hg
  set P := ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp L.val with hP
  have hS := hN.sameGraded
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  let e : L ≃+* (P : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ).fieldRange :=
    RingEquiv.ofBijective (P : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ).rangeRestrictField
      (P : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ).rangeRestrictField_bijective
  let σ' : (P : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ).fieldRange →+* Desingularization.AbsorbingWords.RealHahnSeries κ := (σ : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp e.symm.toRingHom
  have hσ' : ∀ z, σ' (e z) = σ z := fun z => congrArg σ (e.symm_apply_apply z)
  obtain ⟨ρ, h1, h2⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ) _ σ' fun x hx => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ']
    exact hS z (by simpa using hx)
  have h3 : ∀ z, ρ (P z) = σ z := fun z => (h2 (e z)).trans (hσ' z)
  let ρ' : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    rw [← P.commutes, h3, P.commutes, σ.commutes]
  refine ⟨(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).trans ρ', fun z => ?_, fun z => h3 z⟩
  change ‖ρ ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z)‖ = ‖z‖
  by_cases hz : (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z = 0
  · rw [hz, map_zero, ← Desingularization.AbsorbingWords.isometricAut.norm_apply g z, hz]
  · rw [Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt (h1 _ hz), Desingularization.AbsorbingWords.isometricAut.norm_apply]

theorem norm_algebraMap_realHahnSeries_eq_one (c : k) (hc : c ≠ 0) : ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := by
  rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
  exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero ((algebraMap k κ).injective.ne_iff.2 hc |>.trans_eq (map_zero _) |> fun h => by
    simpa using h)

theorem trdeg_sup_adjoin_finset_le {Ω : Type u} [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω)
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
    refine (Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.trdeg_sup_adjoin_le_add_one _ a).trans ?_
    push_cast
    rw [← add_assoc]
    exact add_le_add ih le_rfl

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem exists_isGaussTuple_of_not_isRkFinite [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hL : Algebra.trdeg k L < Cardinal.aleph0) (n : ℕ)
    (r : Fin n → ℝ≥0) (hr : ∀ i, 0 < r i) :
    ∃ b : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ, FormalFlows.IsGaussTuple (FormalFlows.normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L.val b r := by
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
    have := trdeg_sup_adjoin_finset_le L (Finset.univ.image s)
    rw [hm] at this
    exact_mod_cast this
  let Q : L' →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := L'.val
  have hF := Desingularization.AbsorbingWords.GaussPointIsometries.isRkFinite_residueIntermediateField hm Q
  obtain ⟨α, hα⟩ := Desingularization.AbsorbingWords.TwistedCharacterCombination.exists_isGenericTupleOver (L := k) hinf hF n
  have hsub : ((⊥ : IntermediateField k κ) : Set κ) ⊆ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q : Set κ) :=
    fun x hx => (bot_le (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q)) hx
  have hbot : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite ((⊥ : IntermediateField k κ) : Set κ) := hF.subset hsub
  have hind : AlgebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) α :=
    (FiberGroupConjugation.isGenericTupleOver_intermediateField_iff hbot hF bot_le).1 ((FiberGroupConjugation.isGenericTupleOver_iff_eRk hbot hsub).2 hα)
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
    simp only [FormalFlows.normValuation, NormedField.valuation_apply]
    rw [← NNReal.coe_le_coe]
    push_cast
    refine le_trans (le_of_eq ?_) this
    rw [norm_mul, norm_prod]
    simp [norm_pow, hs]

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

namespace Desingularization.SemistableReduction.EquivariantActions
universe u

theorem largeAndComplete : LargeAndComplete.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf
  exact ⟨⟨fun c hc => TranslatedPoint.norm_algebraMap_realHahnSeries_eq_one c hc, fun L hL σ hσ => TranslatedPoint.exists_isometric_algEquiv_extension_of_trdeg_lt L hL σ hσ,
    fun L hL n r hr => TranslatedPoint.exists_isGaussTuple_of_not_isRkFinite hinf L hL n r hr⟩, inferInstance⟩

end Desingularization.SemistableReduction.EquivariantActions
