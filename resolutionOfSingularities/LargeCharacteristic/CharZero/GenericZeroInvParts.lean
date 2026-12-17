import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Excellent.Descent.GenericInitialProof
import LargeCharacteristic.CharZero.ExcDescentCompletion
import LargeCharacteristic.Descent.GenericPsi
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

open IsLocalRing

namespace GenericData

universe u

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

theorem genericZeroInv_initialSystem [IsDomain B] [D.P.IsPrime]
    (z : Ideal B) [z.IsPrime] (hzE : ExcLocal k d (Localization.AtPrime z)) {f : ℕ} (a : Fin f → Localization.AtPrime z)
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))))
    (sys : MonicSystem (MvPowerSeries (Fin D.e ⊕ Fin f)
      (ResidueField (Completion (Localization.AtPrime z)))) (Fin D.m))
    (hchar : IsCharacteristicSystem (Completion (Localization.AtPrime z)) φ (fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))) sys)
    (hadm : sys.Admissible 0 (Centre.standard (vertexWeightZero D.n D.N)
      (vertexWeightZero_nonneg D.n D.N)))
    (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F)
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z)))) :
    F.deg = sys.deg ∧ ∀ i, (F.f i).map (MvPolynomial.eval₂Hom
      ((genericInitialLiftU _ D.e f).toRingHom.comp α)
      fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _)) =
        (sys.initialSystem (vertexWeightZero D.n D.N)).f i  := by
  classical
  have hD := LargeCharacteristic.CharZero.isClassDD_completion hzE
  have htf := LocalInvariant.admissibleFacts_isTorsionFreeVia hD hφ
  letI algRE := (vertexRToE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
    (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n φ hY).toAlgebra
  have hfinE := vertexRees_finite (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
    (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) a D.N D.n φ hφ htf hY hu hsurj sys
    hchar hadm D.N_pos D.n_pos
  obtain ⟨hrE, hcE⟩ := vertexRees_rank_charpoly (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
    (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) a D.N D.n φ hφ htf hY hu hsurj sys
    hchar hadm D.N_pos D.n_pos
  obtain ⟨hω, hfinT, hrT, hcT⟩ := initial_charpoly_mod_T D z a φ hφ hY hu hsurj sys
    hchar hadm hfin α hα
  obtain ⟨ε, hεY, hεmk⟩ := genericInitialProof_exists_eps (K := ResidueField (Completion (Localization.AtPrime z)))
    D.e f D.n D.n_pos
  have hεω : ∀ q, ε (D.initialOmega z α q) = MvPolynomial.eval₂Hom
      ((genericInitialLiftU _ D.e f).toRingHom.comp α) (fun j => MvPowerSeries.X (Sum.inl j)) q := by
    intro q
    suffices h : ε.comp (D.initialOmega z α) = MvPolynomial.eval₂Hom
        ((genericInitialLiftU _ D.e f).toRingHom.comp α) (fun j => MvPowerSeries.X (Sum.inl j)) from
      RingHom.congr_fun h q
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, initialOmega, MvPolynomial.eval₂Hom_C]
      rw [hεmk 0 (genericInitialLiftU _ D.e f (α c)) _ (by simp)]
      exact genericInitialProof_eps_liftU D.n D.n_pos (α c)
    · intro j
      simp [initialOmega, hεY]
  haveI : IsNoetherianRing (weightedReesRing (ResidueField (Completion (Localization.AtPrime z)))
      (Fin f) D.n) :=
    weightedReesRing_isNoetherianRing (κ := ResidueField (Completion (Localization.AtPrime z)))
      (υ := Fin f) (e := D.n)
  haveI := weightedReesT_span_isPrime (κ := ResidueField (Completion (Localization.AtPrime z)))
      (υ := Fin f) (e := D.n) D.n_pos
  haveI := hfinE
  have hT0 : weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n ≠ 0 := by
    intro h
    have h1 := congrArg Subtype.val h
    exact (LaurentPolynomial.isUnit_T 1).ne_zero h1
  have hE : ∀ x : vertexAlgebraE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
      (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n,
      weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n • x = 0 →
        x = 0 := by
    intro x hx
    have hcoe : ((weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n • x :
        vertexAlgebraE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
          (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n) :
          Laurent (Completion (Localization.AtPrime z)) 1) =
        AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 * (x : Laurent (Completion (Localization.AtPrime z)) 1) := by
      rw [Algebra.smul_def, Subalgebra.coe_mul]
      congr 1
      change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
      rw [vertexReesMap_single, map_one]
    have hunit : IsUnit (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ))
        (1 : Completion (Localization.AtPrime z))) := by
      refine ⟨⟨AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1, AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1,
        ?_, ?_⟩, rfl⟩
      · rw [AddMonoidAlgebra.single_mul_single, one_mul]
        convert AddMonoidAlgebra.one_def.symm using 2
        funext j
        simp
      · rw [AddMonoidAlgebra.single_mul_single, one_mul]
        convert AddMonoidAlgebra.one_def.symm using 2
        funext j
        simp
    apply Subtype.ext
    have h2 := congrArg Subtype.val hx
    rw [hcoe] at h2
    exact (hunit.mul_right_eq_zero).mp h2
  have hdeg : F.deg = sys.deg := by
    rw [hF.1, ← hrT, genericRank_quotient_span_singleton hT0 hE, hrE]
  refine ⟨hdeg, fun i => ?_⟩
  have hμ : sys.deg = sys.deg := rfl
  have hmon : (sys.f i).coeff sys.deg = 1 := by
    rw [← sys.natDegree_eq i]
    exact (sys.monic i).leadingCoeff
  have hmem : ∀ m, m ≤ sys.deg →
      LaurentPolynomial.C ((sys.f i).coeff m) *
        LaurentPolynomial.T (-((D.N * (sys.deg - m) : ℕ) : ℤ)) ∈
      weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with h | h
    · rw [h, hmon, Nat.sub_self, mul_zero]
      simp only [Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, mul_one, map_one]
      exact one_mem _
    · apply genericInitialProof_mem_rees D.n D.N D.N_pos (sys.deg - m)
      have h1 := hadm.2 i (sys.deg - m) (by omega) (by omega)
      rw [show sys.deg - (sys.deg - m) = m by omega] at h1
      simpa [Polynomial.taylor_zero] using h1
  let r : ℕ → weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n := fun m => if h : m ≤ sys.deg then ⟨_, hmem m h⟩ else 0
  have hr0 : ∀ m, ¬ m ≤ sys.deg → r m = 0 := fun m hm => by simp only [r, dif_neg hm]
  have hrT : ∀ m, m ≤ sys.deg → r m * weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n ^ (D.N * (sys.deg - m)) =
      algebraMap (MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z)))) (weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n) ((sys.f i).coeff m) := by
    intro m hm
    apply Subtype.ext
    simp only [r, dif_pos hm, Subalgebra.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
    change LaurentPolynomial.C _ * LaurentPolynomial.T _ * LaurentPolynomial.T 1 ^ _ = _
    rw [mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    rw [show (-((D.N * (sys.deg - m) : ℕ) : ℤ) + ((D.N * (sys.deg - m) : ℕ) : ℤ) * 1) = 0 by ring,
      LaurentPolynomial.T_zero, mul_one]
    rfl
  have hrv : ∀ m (hm : m ≤ sys.deg), ((r m : weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n) : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))))) =
      LaurentPolynomial.C ((sys.f i).coeff m) *
        LaurentPolynomial.T (-((D.N * (sys.deg - m) : ℕ) : ℤ)) := fun m hm => by
    simp only [r, dif_pos hm]
  clear_value r
  have hP := genericInitialProof_poly_of_scaled _ hT0 D.N sys.deg (sys.f i) _
    ((Polynomial.natDegree_map_le).trans (sys.natDegree_eq i).le) r hrT hr0 (hcE i)
  haveI := hfinT
  have hDVR := genericCharpoly_quotient_span_singleton hT0 hE (vertexX _ _ D.N D.n i) _ hP
  have hC := hcT i (F.f i) (hF.2 i)
  have heq := Polynomial.map_injective _ (IsFractionRing.injective _ _) (hDVR.trans hC.symm)
  refine Polynomial.ext fun m => ?_
  rw [genericInitialProof_initialSystem_coeff, Polynomial.coeff_map, ← hεω]
  have hcm := congrArg (fun p => Polynomial.coeff p m) heq
  simp only [Polynomial.coeff_map] at hcm
  rw [← hcm]
  have hPm : (∑ k ∈ Finset.range (sys.deg + 1), Polynomial.monomial k (r k)).coeff m = r m := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_eq_single m (fun k _ hk => if_neg hk) (fun hm => by
      rw [Finset.mem_range, not_lt] at hm
      rw [if_pos rfl, hr0 m (by omega)]), if_pos rfl]
  rw [hPm]
  split_ifs with h1 h2
  · have hr1 : r m = 1 := by
      apply Subtype.ext
      rw [hrv m h1.le, h1, hmon, Nat.sub_self, mul_zero]
      simp
    exact (congrArg (fun y => ε (Ideal.Quotient.mk _ y)) hr1).trans
      ((congrArg ε (map_one _)).trans (map_one ε))
  · rw [hεmk (D.N * (sys.deg - m)) _ (r m) (hrv m h2.le),
      genericInitialProof_weightedPart_eq D.n D.N D.N_pos _ _ h2]
  · exact (congrArg (fun y => ε (Ideal.Quotient.mk _ y)) (hr0 m (by omega))).trans
      ((congrArg ε (map_zero _)).trans (map_zero ε))

theorem genericZeroInv_psi_isLocalCompletion (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) {f : ℕ}
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))))
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z))))
    [(D.primeR z).IsPrime] :
    ∃ ψ : Localization.AtPrime (D.primeR z) →+*
        MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))),
      LocalInvariant.IsLocalCompletion ψ ∧
      ψ.comp (algebraMap D.polyRing (Localization.AtPrime (D.primeR z))) =
        MvPolynomial.eval₂Hom ((genericInitialLiftU _ D.e f).toRingHom.comp α)
          fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _) := by
  have : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl (Localization.AtPrime z) inferInstance
  have : IsNoetherianRing (Completion (Localization.AtPrime z)) :=
    LargeCharacteristic.CharZero.completion_isNoetherianRing _
  have hs := D.genericPsi_theta_surjective z φ hY hsurj
  have hθ : Function.Bijective (D.genericPsi_theta z φ) :=
    ⟨genericPsi_theta_injective φ hφ _ (D.genericPsi_PD_le_radical z φ hY) hs, hs⟩
  have hR0 := D.genericPsi_theta_alpha z φ α hα
  have : (z.map (Ideal.Quotient.mk D.P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hz
  obtain ⟨ψ, hψ, hψc⟩ := genericPsi_exists_isLocalCompletion (z.map (Ideal.Quotient.mk D.P)) α
    (D.genericPsi_alpha_isUnit z φ α hθ hR0) (D.genericPsi_alpha_mem_maximalIdeal z φ α hz hθ hR0)
    (D.genericPsi_alpha_pow_mem z φ α hz hθ hR0) (D.genericPsi_alpha_approx z φ α hz hθ hR0)
    (D.primeR z) rfl
  refine ⟨ψ, hψ, ?_⟩
  have hL : (genericInitialLiftU (ResidueField (Completion (Localization.AtPrime z))) D.e f).toRingHom =
      (MvPowerSeries.rename (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f)).toRingHom :=
    RingHom.ext fun g => genericPsi_liftU_eq_rename D.e f g
  rw [hψc, hL]
  rfl

end GenericData

end Descent

end LargeCharacteristic.Excellent

end
