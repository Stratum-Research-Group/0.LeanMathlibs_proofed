import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthoPBasisSeparableExtension
universe u

private lemma Desingularization.LogResolution.norm_mul_norm_sum_le_sq_mul_norm_sum {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {m : ℕ}
    (hv : Fin m → P) (A : Matrix (Fin m) (Fin m) P) (hA : ∀ a l, A a l ∈ K') (hdiag : ∀ a, A a a ≠ 0)
    (x : Fin m → P) (hx : ∀ a, x a = ∑ l, A a l * hv l) (hxle : ∀ a, ‖x a‖ ≤ 1)
    (horth : ∀ c : Fin m → P, (∀ a, c a ∈ K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * x b‖)
    (N N' M1 : Matrix (Fin m) (Fin m) P) (hN : ∀ a l, N a l ∈ K') (hNN : N * N' = 1)
    (hM1 : M1 = N * Matrix.of (fun a l => (A a a)⁻¹ * A a l)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hNb : ∀ a l, ‖N a l‖ ≤ ρ * (‖A a a‖⁻¹ / ‖A l l‖⁻¹))
    (hN'b : ∀ a l, ‖N' a l‖ ≤ ρ * (‖A a a‖⁻¹ / ‖A l l‖⁻¹))
    (b : Fin m → P) (hb : ∀ l, b l ∈ K') (l : Fin m) :
    ‖b l‖ * ‖∑ l', M1 l l' * hv l'‖ ≤ ρ ^ 2 * ‖∑ l₀, b l₀ * ∑ l', M1 l₀ l' * hv l'‖ := by
  have hc : ∀ a, 0 < ‖A a a‖⁻¹ := fun a => inv_pos.2 (norm_pos_iff.2 (hdiag a))
  have hAn : ∀ a, ‖A a a‖ ≠ 0 := fun a => (norm_pos_iff.2 (hdiag a)).ne'
  set S := ‖∑ l₀, b l₀ * ∑ l', M1 l₀ l' * hv l'‖ with hSdef
  have hy : ∀ l₀, ∑ l', M1 l₀ l' * hv l' = ∑ a, N l₀ a * ((A a a)⁻¹ * x a) := by
    intro l₀
    simp only [hM1, Matrix.mul_apply, Matrix.of_apply, hx, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l' _ => ?_
    ring
  set d : Fin m → P := Matrix.vecMul b N with hd
  have hS : ∑ l₀, b l₀ * ∑ l', M1 l₀ l' * hv l' = ∑ a, (d a * (A a a)⁻¹) * x a := by
    simp only [hy, hd, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l₀ _ => ?_
    ring
  have hdK : ∀ a, d a * (A a a)⁻¹ ∈ K' := fun a =>
    K'.mul_mem (show (∑ l₀, b l₀ * N l₀ a) ∈ K' from
      K'.sum_mem fun l₀ _ => K'.mul_mem (hb l₀) (hN l₀ a)) (K'.inv_mem (hA a a))
  have hdS : ∀ a, ‖d a‖ * ‖A a a‖⁻¹ ≤ S := by
    intro a
    have h1 := horth (fun a => d a * (A a a)⁻¹) hdK a
    rw [← hS] at h1
    simpa [norm_mul, norm_inv] using h1
  have hbd : b l = ∑ a, d a * N' a l := by
    have : Matrix.vecMul d N' = b := by
      rw [hd, Matrix.vecMul_vecMul, hNN, Matrix.vecMul_one]
    rw [← this]
    rfl
  have hbl : ‖b l‖ ≤ ρ * S / ‖A l l‖⁻¹ := by
    rw [hbd]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg hρ (le_trans (by positivity) (hdS l))) (hc l).le) fun a _ => ?_
    rw [norm_mul]
    calc ‖d a‖ * ‖N' a l‖ ≤ ‖d a‖ * (ρ * (‖A a a‖⁻¹ / ‖A l l‖⁻¹)) :=
          mul_le_mul_of_nonneg_left (hN'b a l) (norm_nonneg _)
      _ = ρ * (‖d a‖ * ‖A a a‖⁻¹) / ‖A l l‖⁻¹ := by ring
      _ ≤ ρ * S / ‖A l l‖⁻¹ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdS a) hρ) (hc l).le
  have hyl : ‖∑ l', M1 l l' * hv l'‖ ≤ ρ * ‖A l l‖⁻¹ := by
    rw [hy]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hρ (hc l).le) fun a _ => ?_
    rw [norm_mul, norm_mul, norm_inv]
    calc ‖N l a‖ * (‖A a a‖⁻¹ * ‖x a‖) ≤ (ρ * (‖A l l‖⁻¹ / ‖A a a‖⁻¹)) * (‖A a a‖⁻¹ * 1) :=
          mul_le_mul (hNb l a) (mul_le_mul_of_nonneg_left (hxle a) (hc a).le)
            (mul_nonneg (hc a).le (norm_nonneg _)) (mul_nonneg hρ (div_nonneg (hc l).le (hc a).le))
      _ = ρ * ‖A l l‖⁻¹ := by have h1 := hAn a; have h2 := hAn l; field_simp
  calc ‖b l‖ * ‖∑ l', M1 l l' * hv l'‖ ≤ (ρ * S / ‖A l l‖⁻¹) * (ρ * ‖A l l‖⁻¹) :=
        mul_le_mul hbl hyl (norm_nonneg _)
          (div_nonneg (mul_nonneg hρ (le_trans (by positivity) (hdS l))) (hc l).le)
    _ = ρ ^ 2 * S := by have h2 := hAn l; field_simp

private theorem Desingularization.LogResolution.completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

private lemma Desingularization.LogResolution.isPBasis_map_ringEquiv (p : ℕ) {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun a' ha' => ?_⟩
  · have := congrArg e ha
    rw [RingEquiv.apply_symm_apply] at this
    show f = ∑ I, (∏ i, e (t i) ^ (I i : ℕ)) * e (a I) ^ p
    rw [this]; simp only [map_sum, map_mul, map_prod, map_pow]
  · have ha'' : f = ∑ I, (∏ i, e (t i) ^ (I i : ℕ)) * a' I ^ p := ha'
    have h1 : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (a' I)) ^ p := by
      rw [ha'']; simp only [map_sum, map_mul, map_prod, map_pow, RingEquiv.symm_apply_apply]
    have h2 := hu (fun I => e.symm (a' I)) h1
    funext I
    have h3 : e.symm (a' I) = a I := congrFun h2 I
    rw [← h3, RingEquiv.apply_symm_apply]

private lemma Desingularization.LogResolution.prod_pow_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [Fintype ι'] (p : ℕ) (σ : ι' ≃ ι)
    (t : ι → R) (I : ι → Fin p) :
    ∏ i', t (σ i') ^ (I (σ i') : ℕ) = ∏ i, t i ^ (I i : ℕ) :=
  Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))

private lemma Desingularization.LogResolution.isPBasis_comp_equiv (p : ℕ) {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι) (t : ι → R) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i' => t (σ i')) := by
  let E : (ι → Fin p) ≃ (ι' → Fin p) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin p))
  have hE : ∀ I i', E I i' = I (σ i') := fun I i' => by simp [E, Equiv.arrowCongr_apply]
  have hsum : ∀ b : (ι' → Fin p) → R, ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * b (E I) ^ p := by
    intro b
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [hE]
    rw [Desingularization.LogResolution.prod_pow_comp_equiv p σ t I]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (E.symm I'), ?_, fun a' ha' => ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (E.symm I')) ^ p
    rw [hsum (fun I' => a (E.symm I'))]; simpa using ha
  · have ha'' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * a' I' ^ p := ha'
    rw [hsum] at ha''
    have h2 := hu (fun I => a' (E I)) ha''
    funext I'
    have h3 := congrFun h2 (E.symm I')
    simp only [Equiv.apply_symm_apply] at h3
    exact h3

private lemma Desingularization.LogResolution.norm_monomial_mul_pow_le_norm_sum_comp_equiv (p : ℕ) {R : Type u} [NormedField R] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (σ : ι' ≃ ι) (t : ι → R)
    (h : ∀ (a : (ι → Fin p) → R) (J : ι → Fin p),
      ‖∏ i, t i ^ (J i : ℕ)‖ * ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p‖)
    (a : (ι' → Fin p) → R) (J : ι' → Fin p) :
    ‖∏ i', t (σ i') ^ (J i' : ℕ)‖ * ‖a J‖ ^ p ≤ ‖∑ I, (∏ i', t (σ i') ^ (I i' : ℕ)) * a I ^ p‖ := by
  let E : (ι → Fin p) ≃ (ι' → Fin p) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin p))
  have hE : ∀ I i', E I i' = I (σ i') := fun I i' => by simp [E, Equiv.arrowCongr_apply]
  have hsum : ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * a I' ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * a (E I) ^ p := by
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [hE]
    rw [Desingularization.LogResolution.prod_pow_comp_equiv p σ t I]
  rw [hsum]
  have h1 := h (fun I => a (E I)) (E.symm J)
  have h2 : ∏ i', t (σ i') ^ (J i' : ℕ) = ∏ i, t i ^ ((E.symm J) i : ℕ) := by
    rw [← Desingularization.LogResolution.prod_pow_comp_equiv p σ t (E.symm J)]
    refine Finset.prod_congr rfl fun i' _ => ?_
    have := hE (E.symm J) i'
    rw [Equiv.apply_symm_apply] at this
    rw [this]
  rw [h2]
  simpa using h1

private lemma Desingularization.LogResolution.map_subfieldClosure {A B : Type*} [Field A] [Field B] (f : A →+* B) (s : Set A) :
    (Subfield.closure s).map f = Subfield.closure (f '' s) :=
  le_antisymm (Subfield.map_le_iff_le_comap.2 (Subfield.closure_le.2 fun x hx => Subfield.subset_closure ⟨x, hx, rfl⟩))
    (Subfield.closure_le.2 fun _ ⟨x, hx, hxy⟩ => ⟨x, Subfield.subset_closure hx, hxy⟩)

private lemma Desingularization.LogResolution.finiteDimensional_and_isSeparable_of_isSeparable_generator {E L : Type*} [Field E] [Field L] [Algebra E L] (θ : L) (hs : IsSeparable E θ)
    (htop : ∀ S : Subfield L, Set.range (algebraMap E L) ⊆ S → θ ∈ S → S = ⊤) :
    FiniteDimensional E L ∧ Algebra.IsSeparable E L := by
  haveI : FiniteDimensional E (IntermediateField.adjoin E {θ}) :=
    IntermediateField.adjoin.finiteDimensional hs.isIntegral
  haveI : Algebra.IsSeparable E (IntermediateField.adjoin E {θ}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E L).2 hs
  have h1 : (IntermediateField.adjoin E {θ}).toSubfield = ⊤ :=
    htop _ (fun _ ⟨c, hc⟩ => hc ▸ IntermediateField.algebraMap_mem _ c)
      (IntermediateField.mem_adjoin_simple_self E θ)
  have h2 : IntermediateField.adjoin E {θ} = ⊤ := by
    rw [eq_top_iff]; intro x _
    have : x ∈ (IntermediateField.adjoin E {θ}).toSubfield := by rw [h1]; trivial
    exact this
  let eT : IntermediateField.adjoin E {θ} ≃ₐ[E] L := (IntermediateField.equivOfEq h2).trans IntermediateField.topEquiv
  exact ⟨LinearEquiv.finiteDimensional eT.toLinearEquiv, Algebra.IsSeparable.of_algHom _ _ eT.symm.toAlgHom⟩

private lemma Desingularization.LogResolution.le_of_forall_one_lt_le_mul {X Y : ℝ} (hY : 0 ≤ Y) (h : ∀ c : ℝ, 1 < c → X ≤ c * Y) : X ≤ Y := by
  by_contra hlt
  push_neg at hlt
  rcases hY.lt_or_eq with hY0 | hY0
  · have h1 := h ((X / Y + 1) / 2) (by
      have : 1 < X / Y := (one_lt_div hY0).2 hlt
      linarith)
    have h2 : (X / Y + 1) / 2 * Y = (X + Y) / 2 := by field_simp
    linarith
  · have h1 := h 2 (by norm_num)
    rw [← hY0] at h1 hlt
    linarith

private lemma Desingularization.LogResolution.det_eq_one_of_lowerTriangular_of_diag_eq_one {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (h1 : ∀ a, M a a = 1) (h0 : ∀ a l, a < l → M a l = 0) : M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M (fun a l hal => h0 a l hal)]
  simp [h1]

open scoped NNReal
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsGaussLayoutIndependentValues : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ G η n t j _} s e' _ => e' = 0 → j = s → j < n →
  ∃ d0 r : ℕ, s = G.e + d0 + r ∧
    (∀ (N : ℕ) (cf : Fin N → G.kap) (a : Fin N → Fin d0 → ℕ) (b : Fin N → Fin r → ℕ),
      Function.Injective (fun i => (a i, b i)) →
      ‖∑ i, η (cf i) * (∏ l : Fin d0, η (extendByZero t (G.e + (l : ℕ))) ^ a i l) *
        ∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖ =
        ⨆ i, ‖η (cf i)‖ * ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖) ∧
    ∀ b : Fin r → ℤ, ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b l‖ = 1 → b = 0

def ResidueAlgIndependentNormalizedGenerators : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  ∀ (π : Multiplicative ℝ →* Pˣ), (∀ a, ((π a : Pˣ) : P) ∈ Y.T.P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)) →
  ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (tK : Fin j → Y.T.K'),
    (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) →
    (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
      {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
    (∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖(x : P) - η h‖ < ε) →
    (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ a, tK a ∈ K₂) →
    ∀ (F' : Subfield P) (r : ℕ) (x'' : Fin r → P), F' ≤ K₂.map Y.T.K'.subtype →
      (∀ l, x'' l ∈ K₂.map Y.T.K'.subtype) → (∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) → (∀ l, x'' l ≠ 0) →
      (∀ (N : ℕ) (f : Fin N → F') (b : Fin N → Fin r → ℤ), Function.Injective b →
        ‖∑ i, (f i : P) * intMonomial x'' (b i)‖ = ⨆ i, ‖(f i : P)‖ * ‖intMonomial x'' (b i)‖) →
      (∀ b : Fin r → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0) →
      (∀ y ∈ K₂.map Y.T.K'.subtype, y ≠ 0 → ∃ b : Fin r → ℤ, ‖y‖ = ‖intMonomial x'' b‖) →
      (∀ y ∈ K₂.map Y.T.K'.subtype, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set P) ∪ Set.range x''), ‖y - z‖ < ε) →
      ∀ Gp : MvPolynomial (Fin r) P, (∀ I, Gp.coeff I ∈ F') → Gp ≠ 0 →
        ‖MvPolynomial.eval (fun l => x'' l / ((π (Multiplicative.ofAdd (Real.log ‖x'' l‖)) : Pˣ) : P)) Gp‖ = 1

set_option maxHeartbeats 1000000 in
theorem gaussSectionAndNormFormula_of_gaussSectionOfResidueIndependent [CharP k p] (hGaussSection : GaussSectionOfResidueIndependent.{u} p) (hResidueValueBasis : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p)
    (hFI : UnitriangularApproxOfPairWeightedBounds.{u} p) (hTO : IsOrthoPBasisBaseGenerators k p) (hXL : ExistsGaussLayoutIndependentValues k p) (hT1 : ResidueAlgIndependentNormalizedGenerators k p) : GaussSectionAndNormFormula k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn hDk F Δ hO hW π hπ B K₂ θ tK aK mmK htK haK hmmK
    hB hcl hsep hK₂ happ hkap htKm hZC h5
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI hK'c : CompleteSpace Y.T.K' := Desingularization.LogResolution.completeSpace_of_sphericallyComplete Y.T.sph
  have hK'cl : IsClosed (Y.T.K' : Set P) := (completeSpace_coe_iff_isComplete.1 hK'c).isClosed
  refine h5.elim fun tK2 htK2 => ?_
  have hGauss : IsGaussSection (K₂.map Y.T.K'.subtype) π := by
    haveI hKtc : CompleteSpace K₂ := hcl.completeSpace_coe
    set f₂ : K₂ →+* P := Y.T.K'.subtype.comp K₂.subtype with hf₂
    haveI : CharP K₂ p := (RingHom.charP_iff_charP f₂ p).2 inferInstance
    have hf₂n : ∀ y : K₂, ‖f₂ y‖ = ‖y‖ := fun y => rfl
    obtain ⟨d0, r, hsd, hgs, hind⟩ := hXL K P v G η n t s e' j hj hη hF hsj Y he hjs hjn
    have hj' : j = G.e + d0 + r := hjs.trans hsd
    have hGs : ∀ i : Fin G.e, (G.s i : K) = extendByZero t i := by
      intro i
      obtain ⟨e0, d0', r', he0, -, -, hsI, -⟩ := hF.lay
      have h1 := hsI i
      have h2 : (i : ℕ) < e0 := by omega
      rw [if_pos h2] at h1
      exact h1
    have htK2η : ∀ (m : ℕ) (hm : m < j), f₂ (tK2 ⟨m, hm⟩) = η (extendByZero t m) := by
      intro m hm
      have h1 := htK2.1 ⟨m, hm⟩
      have h2 : extendByZero t m = t (Fin.castLE hj ⟨m, hm⟩) := by
        unfold extendByZero; rw [dif_pos (by omega)]; rfl
      rw [h2]; exact h1
    have hmemR : ∀ c : G.kap, η (c : K) ∈ f₂.fieldRange := fun c => by
      obtain ⟨y, hy, hyη⟩ := hkap c c.2
      exact ⟨⟨y, hy⟩, hyη⟩
    let ηk : G.kap →+* P := η.toRingHom.comp G.kap.subtype
    let ψ : G.kap →+* K₂ := (f₂.rangeRestrictFieldEquiv.symm : f₂.fieldRange →+* K₂).comp
      (ηk.codRestrict f₂.fieldRange hmemR)
    have hψ : ∀ c, f₂ (ψ c) = η c := fun c =>
      RingHom.rangeRestrictFieldEquiv_apply_symm_apply f₂ ⟨η c, hmemR c⟩
    let κ : Subfield K₂ := ψ.fieldRange
    let sκ : Fin G.e → κ := fun i => ⟨ψ (G.s i), G.s i, rfl⟩
    have hspb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p sκ := by
      have h := Desingularization.LogResolution.isPBasis_map_ringEquiv p ψ.rangeRestrictFieldEquiv G.s G.pb
      have h2 : (fun i => ψ.rangeRestrictFieldEquiv (G.s i)) = sκ := funext fun i => Subtype.ext rfl
      rw [h2] at h; exact h
    have hκ1 : ∀ x ∈ κ, x ≠ 0 → ‖x‖ = 1 := by
      rintro _ ⟨c, rfl⟩ hc
      rw [← hf₂n, hψ, hη]
      have h1 := G.triv c c.2 (fun h0 => hc (by rw [show c = 0 from Subtype.ext h0, map_zero]))
      rw [h1, NNReal.coe_one]
    let W : Fin d0 → K₂ := fun i => tK2 ⟨G.e + i, by omega⟩
    let x' : Fin r → K₂ := fun i => tK2 ⟨G.e + d0 + i, by omega⟩
    let σ : Fin G.e ⊕ Fin d0 ⊕ Fin r ≃ Fin j :=
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
    have hσ1 : ∀ i, ((σ (Sum.inl i)) : ℕ) = i := fun i => by simp [σ]
    have hσ2 : ∀ i, ((σ (Sum.inr (Sum.inl i))) : ℕ) = G.e + i := fun i => by simp [σ]
    have hσ3 : ∀ i, ((σ (Sum.inr (Sum.inr i))) : ℕ) = G.e + d0 + i := fun i => by simp [σ]; omega
    have hu : (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) = fun z => tK2 (σ z) := by
      funext z
      rcases z with i | i | i
      · apply f₂.injective
        have h1 : f₂ (tK2 (σ (Sum.inl i))) = η (extendByZero t i) := by
          rw [show σ (Sum.inl i) = ⟨i, by omega⟩ from Fin.ext (hσ1 i)]; exact htK2η _ _
        rw [h1, ← hGs]; exact hψ _
      · exact congrArg tK2 (Fin.ext (hσ2 i).symm)
      · exact congrArg tK2 (Fin.ext (hσ3 i).symm)
    have hpbU : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) := by
      rw [hu]; exact Desingularization.LogResolution.isPBasis_comp_equiv p σ tK2 htK2.2.1
    have hO : ∀ (c : (Fin j → Fin p) → K₂) (J : Fin j → Fin p),
        ‖∏ i, tK2 i ^ (J i : ℕ)‖ * ‖c J‖ ^ p ≤ ‖∑ I, (∏ i, tK2 i ^ (I i : ℕ)) * c I ^ p‖ := by
      intro c J
      have h := htK2.2.2 c J
      rw [← hf₂n, ← hf₂n, ← hf₂n]
      simpa [monomial, map_prod, map_pow, map_sum, map_mul, f₂] using h
    have hortU : ∀ (a : (Fin G.e ⊕ Fin d0 ⊕ Fin r → Fin p) → K₂) (J : Fin G.e ⊕ Fin d0 ⊕ Fin r → Fin p),
        ‖monomial p (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) J‖ * ‖a J‖ ^ p ≤
          ‖∑ I, monomial p (Sum.elim (fun i => (sκ i : K₂)) (Sum.elim W x')) I * a I ^ p‖ := by
      intro a J
      rw [hu]
      exact Desingularization.LogResolution.norm_monomial_mul_pow_le_norm_sum_comp_equiv p σ tK2 hO a J
    have hzx : ∀ b : Fin r → ℤ, f₂ (intMonomial x' b) = ∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b l := by
      intro b
      simp only [intMonomial, map_prod, map_zpow₀]
      exact Finset.prod_congr rfl fun l _ => by rw [htK2η]
    have hzind : ∀ b : Fin r → ℤ, ‖intMonomial x' b‖ = 1 → b = 0 := by
      intro b hb
      rw [← hf₂n, hzx] at hb
      exact hind b hb
    have hWη : ∀ l : Fin d0, f₂ (W l) = η (extendByZero t (G.e + (l : ℕ))) := fun l => htK2η _ _
    have hxη : ∀ l : Fin r, f₂ (x' l) = η (extendByZero t (G.e + d0 + (l : ℕ))) := fun l => htK2η _ _
    have hGU : ∀ (N : ℕ) (cf : Fin N → κ) (a : Fin N → Fin d0 → ℕ) (b : Fin N → Fin r → ℕ),
        Function.Injective (fun i => (a i, b i)) →
        ‖∑ i, (cf i : K₂) * (∏ l, W l ^ a i l) * ∏ l, x' l ^ b i l‖ =
          ⨆ i, ‖(cf i : K₂)‖ * ‖∏ l, x' l ^ b i l‖ := by
      intro N cf a b hab
      choose c hc using fun i => (cf i).2
      have h := hgs N c a b hab
      have e1 : ∀ i, f₂ (cf i : K₂) = η (c i) := fun i => by rw [← hc i]; exact hψ _
      simp only [← hf₂n, map_sum, map_mul, map_prod, map_pow, e1, hWη, hxη]
      exact h
    have hθK : θ ∈ K₂ := by rw [hK₂]; exact (le_sup_right : Subfield.closure {θ} ≤ B ⊔ _) (Subfield.subset_closure rfl)
    have hBK : B ≤ K₂ := by rw [hK₂]; exact le_sup_left
    let Bt : Subfield K₂ := B.comap K₂.subtype
    have hZS : K₂.subtype '' ((κ : Set K₂) ∪ Set.range W ∪ Set.range x') =
        ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
          {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hz with (⟨c, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · exact Or.inl ⟨c, c.2, hψ c⟩
        · exact Or.inr ⟨⟨G.e + i, by omega⟩, show G.e ≤ G.e + (i : ℕ) by omega, show G.e + (i : ℕ) < s by omega, htK2.1 _⟩
        · exact Or.inr ⟨⟨G.e + d0 + i, by omega⟩, show G.e ≤ G.e + d0 + (i : ℕ) by omega,
            show G.e + d0 + (i : ℕ) < s by omega, htK2.1 _⟩
      · rintro (⟨x, hx, hxy⟩ | ⟨i, hi1, hi2, hiy⟩)
        · exact ⟨ψ ⟨x, hx⟩, Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩), Subtype.ext ((hψ _).trans hxy.symm)⟩
        · have hy : K₂.subtype (tK2 i) = y := Subtype.ext ((htK2.1 i).trans hiy.symm)
          by_cases hi3 : (i : ℕ) < G.e + d0
          · refine ⟨W ⟨i - G.e, by omega⟩, Or.inl (Or.inr ⟨_, rfl⟩), ?_⟩
            rw [← hy]; exact congrArg _ (congrArg tK2 (Fin.ext (by simp; omega)))
          · refine ⟨x' ⟨i - G.e - d0, by omega⟩, Or.inr ⟨_, rfl⟩, ?_⟩
            rw [← hy]; exact congrArg _ (congrArg tK2 (Fin.ext (by simp; omega)))
    have hBt : (Bt : Set K₂) = closure ((Subfield.closure ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')) : Set K₂) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      have h1 := Desingularization.LogResolution.map_subfieldClosure K₂.subtype ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')
      rw [hZS] at h1
      have h2 : Subtype.val '' ((Subfield.closure ((κ : Set K₂) ∪ Set.range W ∪ Set.range x')) : Set K₂) =
          ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
          {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) :
            Subfield Y.T.K') : Set Y.T.K') := by
        rw [← h1]; rfl
      rw [h2, ← hB]; rfl
    let θ' : K₂ := ⟨θ, hθK⟩
    let φ : B →+* Bt :=
      { toFun := fun b => ⟨⟨b, hBK b.2⟩, b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hroot : Polynomial.aeval θ' ((minpoly B θ).map φ) = 0 := by
      apply K₂.subtype.injective
      rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      have h1 : K₂.subtype.comp ((algebraMap Bt K₂).comp φ) = algebraMap B Y.T.K' := by ext; rfl
      rw [h1, ← Polynomial.aeval_def]
      exact minpoly.aeval B θ
    have hsep' : IsSeparable Bt θ' :=
      Polynomial.Separable.of_dvd ((show (minpoly B θ).Separable from hsep).map) (minpoly.dvd Bt θ' hroot)
    have hFS := Desingularization.LogResolution.finiteDimensional_and_isSeparable_of_isSeparable_generator θ' hsep' (by
      intro S hS hθS
      rw [eq_top_iff]
      intro x _
      have hL : B ⊔ Subfield.closure {θ} ≤ S.map K₂.subtype := by
        refine sup_le ?_ ((Subfield.closure_le).2 ?_)
        · intro b hb
          exact ⟨⟨b, hBK hb⟩, hS ⟨⟨⟨b, hBK hb⟩, hb⟩, rfl⟩, rfl⟩
        · rintro _ rfl
          exact ⟨θ', hθS, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hL (show (x : Y.T.K') ∈ B ⊔ Subfield.closure {θ} by rw [← hK₂]; exact x.2)
      have : z = x := Subtype.ext hzx
      rw [← this]; exact hz)
    obtain ⟨F', r', x'', hF'1, hx0, hmax, hind'', hval, hdense⟩ :=
      hResidueValueBasis K₂ κ G.e d0 r sκ W x' hκ1 hspb hpbU hortU hzind hGU Bt hBt hFS.1 hFS.2
    let xP : Fin r' → P := fun l => f₂ (x'' l)
    have hzP : ∀ b, f₂ (intMonomial x'' b) = intMonomial xP b := fun b => by simp only [intMonomial, map_prod, map_zpow₀, xP]
    have hF'PK : F'.map f₂ ≤ K₂.map Y.T.K'.subtype := by
      rintro _ ⟨y, -, rfl⟩; exact ⟨(y : Y.T.K'), y.2, rfl⟩
    have hxPK : ∀ l, xP l ∈ K₂.map Y.T.K'.subtype := fun l => ⟨(x'' l : Y.T.K'), (x'' l).2, rfl⟩
    have hF'P1 : ∀ f ∈ F'.map f₂, f ≠ 0 → ‖f‖ = 1 := by
      rintro _ ⟨y, hy, rfl⟩ h0
      rw [hf₂n]; exact hF'1 y hy (fun h => h0 (by rw [h, map_zero]))
    have hxP0 : ∀ l, xP l ≠ 0 := fun l h => hx0 l (f₂.injective (h.trans (map_zero f₂).symm))
    have hmaxP : ∀ (N : ℕ) (f : Fin N → F'.map f₂) (b : Fin N → Fin r' → ℤ), Function.Injective b →
        ‖∑ i, (f i : P) * intMonomial xP (b i)‖ = ⨆ i, ‖(f i : P)‖ * ‖intMonomial xP (b i)‖ := by
      intro N f b hb
      choose g hg using fun i => (f i).2
      have h := hmax N (fun i => ⟨g i, (hg i).1⟩) b hb
      have e1 : ∀ i, (f i : P) = f₂ (g i) := fun i => (hg i).2.symm
      simp only [e1, ← hzP, ← map_mul, ← map_sum, hf₂n]
      exact h
    have hindP : ∀ b, ‖intMonomial xP b‖ = 1 → b = 0 := fun b h => hind'' b (by rw [← hf₂n, hzP]; exact h)
    have hvalP : ∀ y ∈ K₂.map Y.T.K'.subtype, y ≠ 0 → ∃ b : Fin r' → ℤ, ‖y‖ = ‖intMonomial xP b‖ := by
      rintro _ ⟨y, hy, rfl⟩ h0
      obtain ⟨b, hb⟩ := hval ⟨y, hy⟩ (fun h => h0 (by
        have := congrArg Subtype.val h; simp only at this; rw [this]; rfl))
      exact ⟨b, by rw [← hzP, hf₂n, ← hb]; rfl⟩
    have hdenseP : ∀ y ∈ K₂.map Y.T.K'.subtype, ∀ ε > 0,
        ∃ z ∈ Subfield.closure (((F'.map f₂ : Subfield P) : Set P) ∪ Set.range xP), ‖y - z‖ < ε := by
      rintro _ ⟨y, hy, rfl⟩ ε hε
      obtain ⟨z, hz, hzε⟩ := hdense ⟨y, hy⟩ ε hε
      refine ⟨f₂ z, ?_, ?_⟩
      · have h1 : f₂ z ∈ (Subfield.closure ((F' : Set K₂) ∪ Set.range x'')).map f₂ := ⟨z, hz, rfl⟩
        rw [Desingularization.LogResolution.map_subfieldClosure, Set.image_union, ← Set.range_comp] at h1
        exact h1
      · have : Y.T.K'.subtype y - f₂ z = f₂ (⟨y, hy⟩ - z) := by rw [map_sub]; rfl
        rw [this, hf₂n]; exact hzε
    have hT1' := hT1 K P v G η n t s e' j hj hη hF hsj Y he hjs hjn π hπ B K₂ θ tK htK hB hcl hsep hK₂ happ hkap
      htKm (F'.map f₂) r' xP hF'PK hxPK hF'P1 hxP0 hmaxP hindP hvalP hdenseP
    intro nn a γ hγ
    exact hGaussSection P (K₂.map Y.T.K'.subtype) π (F'.map f₂) r' xP (fun a => (hπ a).2) hF'P1 hF'PK hxPK hdenseP hxP0
      hT1' nn a γ hγ
  refine ⟨hGauss, ?_⟩
  have htt : (fun i => (tK2 i : Y.T.K')) = tK := funext fun i => Subtype.ext ((htK2.1 i).trans (htK i).symm)
  have hTO' := hTO K P v G η n t s e' j hj hη hF hsj Y he hjs tK htK
  have hc : ∀ a, 0 < ‖F.A a a‖⁻¹ := fun a => inv_pos.2 (norm_pos_iff.2 (F.diag a).2)
  have hmm1 : ∀ a, mmK a a = 1 := fun a => Subtype.ext (by rw [hmmK]; exact inv_mul_cancel₀ (F.diag a).2)
  have hmm0 : ∀ a l, a < l → mmK a l = 0 := fun a l h => Subtype.ext (by rw [hmmK, F.tri a l h, mul_zero]; rfl)
  have hEmbeddingPairs : ForallIsometricEmbeddingPairs K₂ (fun _ _ ι₁ ι₂ =>
      PairAgreesWithWeightedTransition (fun _ : Fin 0 => (0 : Y.T.K')) (fun a => ‖F.A a a‖⁻¹) mmK ι₁ ι₂) := by
    intro Ω _ _ ι₁ ι₂ hiso hag
    have h := hZC Ω ι₁ ι₂ hiso hag
    exact ⟨fun a => a.elim0, h.1.2.1, h.1.2.2⟩
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (tK2 i : Y.T.K')) := by rw [htt]; exact hTO'.1
  have hort : ∀ (a : (Fin j → Fin p) → Y.T.K') (J : Fin j → Fin p),
      ‖monomial p (fun i => (tK2 i : Y.T.K')) J‖ * ‖a J‖ ^ p ≤
        ‖∑ I, monomial p (fun i => (tK2 i : Y.T.K')) I * a I ^ p‖ := by
    intro a J
    rw [htt]
    exact hTO'.2 a J
  have hFI' := hFI Y.T.K' K₂ j F.M tK2 (fun a => ‖F.A a a‖⁻¹) mmK hcl htK2.2.1 hpb hort hc hmm1 hmm0 hEmbeddingPairs
  have hK2K : ∀ x ∈ K₂.map Y.T.K'.subtype, x ∈ Y.T.K' := by rintro _ ⟨y, -, rfl⟩; exact y.2
  intro nn w γ hγ
  have hup : ‖∑ i, ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) * ∑ l, (w i l : P) * η (F.h l)‖ ≤
      ⨆ i, Real.exp (γ i) * ‖∑ l, (w i l : P) * η (F.h l)‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (Real.iSup_nonneg fun i => by positivity) fun i _ => ?_
    rw [norm_mul, (hπ _).2, toAdd_ofAdd]
    exact le_ciSup (f := fun i => Real.exp (γ i) * ‖∑ l, (w i l : P) * η (F.h l)‖)
      (Set.finite_range _).bddAbove i
  refine le_antisymm hup (Desingularization.LogResolution.le_of_forall_one_lt_le_mul (norm_nonneg _) fun ρ₁ hρ₁ => ?_)
  have hsq : 1 < Real.sqrt ρ₁ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hρ₁
  obtain ⟨mm₁, hm1K, hm11, hm10, hm1b⟩ := hFI' (Real.sqrt ρ₁) hsq
  have hdet : IsUnit mmK.det := by rw [Desingularization.LogResolution.det_eq_one_of_lowerTriangular_of_diag_eq_one mmK hmm1 hmm0]; exact isUnit_one
  have hdet1 : IsUnit mm₁.det := by rw [Desingularization.LogResolution.det_eq_one_of_lowerTriangular_of_diag_eq_one mm₁ hm11 hm10]; exact isUnit_one
  have hNN : (mm₁ * mmK⁻¹).map Y.T.K'.subtype * (mmK * mm₁⁻¹).map Y.T.K'.subtype = 1 := by
    have h1 : (mm₁ * mmK⁻¹) * (mmK * mm₁⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc mmK⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hdet1]
    have h2 := congrArg (RingHom.mapMatrix Y.T.K'.subtype) h1
    rwa [map_mul, map_one] at h2
  have hM1 : mm₁.map Y.T.K'.subtype = (mm₁ * mmK⁻¹).map Y.T.K'.subtype *
      Matrix.of (fun a l => (F.A a a)⁻¹ * F.A a l) := by
    have h1 : mm₁ = (mm₁ * mmK⁻¹) * mmK := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    have h3 : mmK.map Y.T.K'.subtype = Matrix.of (fun a l => (F.A a a)⁻¹ * F.A a l) := by
      ext a l; exact hmmK a l
    rw [← h3]
    have h2 := congrArg (RingHom.mapMatrix Y.T.K'.subtype) h1
    rw [map_mul] at h2
    exact h2.trans rfl
  set f₂ : K₂ →+* P := Y.T.K'.subtype.comp K₂.subtype with hf₂
  set M₂ : Matrix (Fin F.M) (Fin F.M) K₂ := Matrix.of fun a l => ⟨mm₁ a l, hm1K a l⟩ with hM₂
  have hdet2 : IsUnit M₂.det := by
    rw [Desingularization.LogResolution.det_eq_one_of_lowerTriangular_of_diag_eq_one M₂ (fun a => Subtype.ext (by simp [hM₂, hm11])) (fun a l h => Subtype.ext (by simp [hM₂, hm10 a l h]))]
    exact isUnit_one
  have hM1f : mm₁.map Y.T.K'.subtype = M₂.map f₂ := by ext a l; rfl
  set Minv : Matrix (Fin F.M) (Fin F.M) P := M₂⁻¹.map f₂ with hMinv
  have hMM : Minv * mm₁.map Y.T.K'.subtype = 1 := by
    have h2 := congrArg (RingHom.mapMatrix f₂) (Matrix.nonsing_inv_mul M₂ hdet2)
    rw [map_mul, map_one] at h2
    rw [hM1f]; exact h2
  have hMinvK : ∀ a l, Minv a l ∈ K₂.map Y.T.K'.subtype := fun a l => ⟨(M₂⁻¹ a l : Y.T.K'), (M₂⁻¹ a l).2, rfl⟩
  set W : Matrix (Fin nn) (Fin F.M) P := Matrix.of fun i l => (w i l : P) with hW
  set U : Matrix (Fin nn) (Fin F.M) P := W * Minv with hU
  have hUK : ∀ i l, U i l ∈ K₂.map Y.T.K'.subtype := fun i l => by
    rw [hU, Matrix.mul_apply]
    exact Subfield.sum_mem _ fun l' _ => Subfield.mul_mem _ (w i l').2 (hMinvK l' l)
  set hv : Fin F.M → P := fun l => η (F.h l) with hhv
  set Y1 : Fin F.M → P := (mm₁.map Y.T.K'.subtype).mulVec hv with hY1
  have hVU : ∀ i, ∑ l, (w i l : P) * η (F.h l) = ∑ l', U i l' * Y1 l' := by
    intro i
    have h1 : U.mulVec Y1 = W.mulVec hv := by
      rw [hU, hY1, Matrix.mulVec_mulVec, Matrix.mul_assoc, hMM, Matrix.mul_one]
    have h2 := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct] at h2
    exact h2.symm
  set pv : Fin nn → P := fun i => ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) with hpv
  set bv : Fin F.M → P := Matrix.vecMul pv U with hbv
  have hS : ∑ i, ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) * ∑ l, (w i l : P) * η (F.h l) =
      ∑ l₀, bv l₀ * ∑ l', (mm₁.map Y.T.K'.subtype) l₀ l' * hv l' := by
    have h1 : pv ⬝ᵥ U.mulVec Y1 = bv ⬝ᵥ Y1 := Matrix.dotProduct_mulVec pv U Y1
    simp only [Matrix.mulVec, dotProduct] at h1
    simp only [hVU]
    exact h1
  have hbK : ∀ l, bv l ∈ Y.T.K' := fun l => by
    rw [hbv]; simp only [Matrix.vecMul, dotProduct]
    exact Y.T.K'.sum_mem fun i _ => Y.T.K'.mul_mem (Y.T.le₁ (hπ _).1) (hK2K _ (hUK i l))
  have key := Desingularization.LogResolution.norm_mul_norm_sum_le_sq_mul_norm_sum Y.T.K' hv F.A F.A_mem (fun a => (F.diag a).2) F.x F.x_eq F.x_le F.orth
    ((mm₁ * mmK⁻¹).map Y.T.K'.subtype) ((mmK * mm₁⁻¹).map Y.T.K'.subtype) (mm₁.map Y.T.K'.subtype)
    (fun a l => ((mm₁ * mmK⁻¹) a l).2) hNN hM1 (Real.sqrt ρ₁) (Real.sqrt_nonneg _)
    (fun a l => (hm1b a l).1) (fun a l => (hm1b a l).2) bv hbK
  rw [Real.sq_sqrt (by linarith), ← hS] at key
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (by linarith) (norm_nonneg _))
  rw [hVU i]
  have hei : 0 < Real.exp (γ i) := Real.exp_pos _
  have hterm : ∀ l' ∈ Finset.univ, ‖U i l' * Y1 l'‖ ≤
      (ρ₁ * ‖∑ i, ((π (Multiplicative.ofAdd (γ i)) : Pˣ) : P) * ∑ l, (w i l : P) * η (F.h l)‖) / Real.exp (γ i) := by
    intro l' _
    have hg := hGauss nn (fun i => ⟨U i l', hUK i l'⟩) γ hγ
    have hb' : ‖bv l'‖ = ⨆ i, ‖U i l'‖ * Real.exp (γ i) := by
      rw [← hg]; congr 1
      simp only [hbv, Matrix.vecMul, dotProduct, hpv]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hle : ‖U i l'‖ * Real.exp (γ i) ≤ ‖bv l'‖ := by
      rw [hb']; exact le_ciSup (f := fun i => ‖U i l'‖ * Real.exp (γ i)) (Set.finite_range _).bddAbove i
    rw [le_div_iff₀ hei, norm_mul]
    calc ‖U i l'‖ * ‖Y1 l'‖ * Real.exp (γ i) = (‖U i l'‖ * Real.exp (γ i)) * ‖Y1 l'‖ := by ring
      _ ≤ ‖bv l'‖ * ‖Y1 l'‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ ≤ _ := key l'
  have h3 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) hei.le) hterm
  rw [le_div_iff₀ hei] at h3
  linarith

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
