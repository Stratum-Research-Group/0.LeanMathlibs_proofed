import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.HahnEmbedding.TransformedEmbedding
open Set IntermediateField Cardinal
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension
open Desingularization.AbsorbingWords Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

variable {κ : Type u} [Field κ] [IsAlgClosed κ]

theorem isMaximalValuedField : IsMaximalValuedField (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  obtain ⟨a, b, c⟩ := realHahnSeries_isAlgClosed_sphericallyComplete κ
  exact ⟨a, b, c⟩

theorem exists_ringEquiv_extend_isometry (hκ : ℵ₀ < Cardinal.mk κ) (L : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hL : Cardinal.mk L < Cardinal.mk κ)
    (σ : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hσ : ∀ z : L, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) :
    ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃+* Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z :=
  isometryExtends (Desingularization.AbsorbingWords.RealHahnSeries κ) isMaximalValuedField L σ hσ (Or.inl ⟨hκ.trans_le (card_le_card_normResidueField κ), hL.trans_le (card_le_card_normResidueField κ)⟩)

variable {k : Type u} [Field k] [Algebra k κ]

theorem exists_algEquiv_extend_isometry (hκ : ℵ₀ < Cardinal.mk κ) (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hL : Cardinal.mk L < Cardinal.mk κ) (σ : L →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hσ : ∀ z : L, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) :
    ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z := by
  obtain ⟨j, h1, h2⟩ := exists_ringEquiv_extend_isometry hκ L.toSubfield hL (σ : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ) hσ
  refine ⟨AlgEquiv.ofRingEquiv (f := j) fun a => ?_, h1, h2⟩
  exact (h2 (algebraMap k L a)).trans (σ.commutes a)

theorem exists_algebraicIndependent (hκ : ℵ₀ < Cardinal.mk κ) (A : IntermediateField k κ)
    (hA : Cardinal.mk A < Cardinal.mk κ) (n : ℕ) :
    ∃ α : Fin n → κ, AlgebraicIndependent A α := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A κ
  have h := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs
  have hinf : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hf
    have h3 : Cardinal.mk s < Cardinal.mk κ := (Cardinal.lt_aleph0_of_finite s).trans hκ
    exact absurd h (not_le.2 (max_lt (max_lt hA h3) hκ))
  exact ⟨_, hs.1.comp (fun i : Fin n => Infinite.natEmbedding s i)
    ((Infinite.natEmbedding s).injective.comp Fin.val_injective)⟩

theorem exists_gauss_valuation_le (hκ : ℵ₀ < Cardinal.mk κ) (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hL : Cardinal.mk L < Cardinal.mk κ) (n : ℕ)
    (r : Fin n → ℝ≥0) (hr : ∀ i, 0 < r i) :
    ∃ b : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, NormedField.valuation (b i) = r i) ∧ ∀ (p : MvPolynomial (Fin n) L) (d : Fin n →₀ ℕ),
      NormedField.valuation (L.val (p.coeff d)) * ∏ i, r i ^ d i ≤
        NormedField.valuation (MvPolynomial.eval₂ (L.val : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ) b p) := by
  classical
  let s : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Desingularization.AbsorbingWords.RealHahnSeries.single (-Real.log (r i)) 1
  have hs : ∀ i, ‖s i‖ = r i := fun i => by
    simp only [s]
    rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_single_of_ne_zero _ one_ne_zero, neg_neg, Real.exp_log (by exact_mod_cast hr i)]
  let L' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) := adjoin k ((L : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∪ range s)
  have hsL : ∀ i, s i ∈ L' := fun i => subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have hLL : L ≤ L' := fun x hx => subset_adjoin k _ (Or.inl hx)
  have hL' : Cardinal.mk L' < Cardinal.mk κ := by
    refine (IntermediateField.cardinalMk_adjoin_le k _).trans_lt (max_lt (max_lt ?_ ?_) hκ)
    · exact (Cardinal.mk_le_of_injective (algebraMap k L).injective).trans_lt hL
    · refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.le hL ?_)
      exact ((Set.finite_range s).lt_aleph0).trans hκ
  let Q : L' →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := L'.val
  have hR : Cardinal.mk (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) < Cardinal.mk κ := by
    refine lt_of_le_of_lt ?_ hL'
    have : (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q : Set κ) ⊆ range fun f : L' => (Q f).coeff 0 := by
      rintro c ⟨f, -, rfl⟩
      exact ⟨f, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset this).trans Cardinal.mk_range_le
  obtain ⟨α, hind⟩ := exists_algebraicIndependent hκ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) hR n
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
    simp only [NormedField.valuation_apply]
    rw [← NNReal.coe_le_coe]
    push_cast
    refine le_trans (le_of_eq ?_) this
    rw [norm_mul, norm_prod]
    simp [norm_pow, hs]

theorem exists_isometric_extension_of_small (hκ : ℵ₀ < Cardinal.mk κ) (M E : Type u) [NormedField M] [NormedField E]
    [IsUltrametricDist E]
    (i : M →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (j : M →+* E) (hi : ∀ x, ‖i x‖ = ‖x‖) (hj : ∀ x, ‖j x‖ = ‖x‖)
    (hE : Cardinal.mk E < Cardinal.mk κ) :
    ∃ ι : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ x, ‖ι x‖ = ‖x‖) ∧ ∀ x, ι (j x) = i x :=
  smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) isMaximalValuedField M E i j hi hj (hκ.trans_le (card_le_card_normResidueField κ))
    (hE.trans_le (card_le_card_normResidueField κ))

theorem exists_isometric_algHom (hκ : ℵ₀ < Cardinal.mk κ) (E : Type u) [NormedField E] [IsUltrametricDist E]
    [Algebra k E]
    (hE : ∀ c : k, c ≠ 0 → ‖algebraMap k E c‖ = 1) (hc : Cardinal.mk E < Cardinal.mk κ) :
    ∃ P : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ x, ‖P x‖ = ‖x‖ := by
  classical
  let v0 : AbsoluteValue k ℝ := AbsoluteValue.trivial
  let iM : WithAbs v0 →+* Desingularization.AbsorbingWords.RealHahnSeries κ := (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).comp (WithAbs.equiv v0).toRingHom
  let jM : WithAbs v0 →+* E := (algebraMap k E).comp (WithAbs.equiv v0).toRingHom
  have hv0 : ∀ x : WithAbs v0, ‖x‖ = if WithAbs.equiv v0 x = 0 then 0 else 1 := fun x => by
    rw [WithAbs.norm_eq_apply_ofAbs]; rfl
  have hiM : ∀ x, ‖iM x‖ = ‖x‖ := fun x => by
    rw [hv0]
    show ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) (WithAbs.equiv v0 x)‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact norm_algebraMap_realHahnSeries h
  have hjM : ∀ x, ‖jM x‖ = ‖x‖ := fun x => by
    rw [hv0]
    show ‖algebraMap k E (WithAbs.equiv v0 x)‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact hE _ h
  obtain ⟨ι, hι, hιc⟩ := exists_isometric_extension_of_small hκ (WithAbs v0) E iM jM hiM hjM hc
  exact ⟨{ ι with commutes' := fun a => hιc ((WithAbs.equiv v0).symm a) }, hι⟩

theorem exists_algHom_nnnorm_eq_valuation (hκ : ℵ₀ < Cardinal.mk κ) (K : Type u) [Field K] [Algebra k K]
    (hc : Cardinal.mk K < Cardinal.mk κ) (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) : ∃ P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ f, ‖P f‖₊ = v f := by
  let a : AbsoluteValue K ℝ :=
    { toFun := fun x => v x
      map_mul' := fun x y => by simp
      nonneg' := fun x => (v x).2
      eq_zero' := fun x => by simp
      add_le' := fun x y => by
        have h : (v (x + y) : ℝ) ≤ max (v x : ℝ) (v y) := by exact_mod_cast v.map_add x y
        exact h.trans (max_le_add_of_nonneg (v x).2 (v y).2) }
  let _ : NormedField K := a.toNormedField
  have hn : ∀ x : K, ‖x‖ = v x := fun _ => rfl
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [hn, hn, hn]; exact_mod_cast v.map_add x y
  obtain ⟨P, hP⟩ := exists_isometric_algHom (k := k) hκ K (fun c hc => by rw [hn, hv c hc]; rfl) hc
  exact ⟨P, fun f => NNReal.coe_injective ((hP f).trans (hn f))⟩

end Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension
