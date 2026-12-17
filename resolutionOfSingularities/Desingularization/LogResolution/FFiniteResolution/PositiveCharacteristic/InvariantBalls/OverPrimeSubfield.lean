import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
import Desingularization.LogResolution.ThickLocalUniformization.SharpFamilyRepresentation
import Desingularization.LogResolution.ThickLocalUniformization.ThickOfEtaleBallInvariance
open scoped NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]
theorem mem_overPrimeSubfield {L : IntermediateField k Ω} {z : Ω} : z ∈ overPrimeSubfield L ↔ z ∈ L := Iff.rfl
theorem IsImageOf.eq_overPrimeSubfield_fieldRange {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω} (h : IsImageOf P L) : L = overPrimeSubfield P.fieldRange :=
  IntermediateField.ext fun z => (h z).trans (AlgHom.mem_fieldRange (f := P)).symm
theorem isImageField_fieldRange (P : K →ₐ[k] Ω) : IsImageField P P.fieldRange := fun _ => AlgHom.mem_fieldRange
theorem adjoinTuple_overPrimeSubfield (L : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) : adjoinTuple (overPrimeSubfield L) a = overPrimeSubfield (adjoinTuple L a) := by
  apply le_antisymm
  · refine sup_le (fun x hx => (le_sup_left : L ≤ adjoinTuple L a) hx) (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact (le_sup_right : _ ≤ adjoinTuple L a) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  · let M : IntermediateField k Ω := (adjoinTuple (overPrimeSubfield L) a).toSubfield.toIntermediateField fun c =>
      (le_sup_left : overPrimeSubfield L ≤ adjoinTuple (overPrimeSubfield L) a) (L.algebraMap_mem c)
    have : adjoinTuple L a ≤ M := by
      refine sup_le (fun x hx => (le_sup_left : overPrimeSubfield L ≤ adjoinTuple (overPrimeSubfield L) a) hx) (IntermediateField.adjoin_le_iff.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact (le_sup_right : _ ≤ adjoinTuple (overPrimeSubfield L) a) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    exact fun x hx => this hx
theorem isGaussTuple_overPrimeSubfield_iff {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} :
    IsGaussTuple (normValuation Ω) (overPrimeSubfield L).val a r ↔ IsGaussTuple (normValuation Ω) L.val a r := Iff.rfl

theorem norm_eval₂_le_of_coeff_le {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) {σ : Type} (a : σ → Ω) (ha : ∀ i, ‖a i‖ ≤ 1)
    (F : MvPolynomial σ K) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ d, η.v (F.coeff d) ≤ ε) :
    ‖MvPolynomial.eval₂ (P : K →+* Ω) a F‖ ≤ ε := by
  rw [MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)).trans ?_
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)
  · exact (hP.2 _).trans_le (h d)

theorem apply_eq_eval₂_of_approxRepresents {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) {N M : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple (normValuation Ω) P.fieldRange.val a 1) (e : Fin M ↪ Fin N) {τ : K → MvPowerSeries (Fin M) K} {g : Ω ≃+* Ω}
    (hr : ApproxRepresents η P (fun i => a (e i)) τ g) (f : K) (F : MvPolynomial (Fin M) K) (hF : τ f = F) :
    g (P f) = MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) F := by
  classical
  have ha1 : ∀ i, ‖a (e i)‖ ≤ 1 := fun i => (congrArg NNReal.toReal (ha.1 (e i))).le
  refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨N', Q, hQ0, h1, h2⟩ := hr f ε hε
  have h3 : ‖MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) (F * Q - N')‖ ≤ ε :=
    norm_eval₂_le_of_coeff_le hP _ ha1 _ hε.le fun d => by
      have e1 : ((F * Q - N' : MvPolynomial (Fin M) K) : MvPowerSeries (Fin M) K) = τ f * Q - N' := by
        rw [hF, ← MvPolynomial.coe_mul]; exact map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin M) (R := K)) (F * Q) N'
      rw [← MvPolynomial.coeff_coe, e1]; exact h1 d
  have hQ : 1 ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) Q‖ := by
    let ρ : K →+* P.fieldRange := (P : K →+* Ω).codRestrict P.fieldRange.toSubfield fun x => ⟨x, rfl⟩
    have h0 := ha.2 (MvPolynomial.rename e (MvPolynomial.map ρ Q)) 0
    have e0 : MvPolynomial.coeff 0 (MvPolynomial.rename e (MvPolynomial.map ρ Q)) = 1 := by
      have := MvPolynomial.constantCoeff_rename e (MvPolynomial.map ρ Q)
      rw [MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq] at this
      rw [this, MvPolynomial.coeff_map, hQ0, map_one]
    have e2 : MvPolynomial.eval₂ (P.fieldRange.val : P.fieldRange →+* Ω) a (MvPolynomial.rename e (MvPolynomial.map ρ Q)) =
        MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) Q :=
      (MvPolynomial.eval₂_rename _ _ _ _).trans (MvPolynomial.eval₂_map _ _ _ _)
    rw [e0, e2, map_one, map_one, one_mul, Finset.prod_eq_one fun i _ => by simp] at h0
    exact NNReal.one_le_coe.2 h0
  rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul] at h3
  set q := MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) Q
  set n := MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) N'
  set x := MvPolynomial.eval₂ (P : K →+* Ω) (fun i => a (e i)) F
  have h4 : ‖(g (P f) - x) * q‖ ≤ ε := by
    rw [show (g (P f) - x) * q = (g (P f) * q - n) + -(x * q - n) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rwa [norm_neg]))
  rw [norm_mul] at h4
  rw [zero_add]
  exact (le_mul_of_one_le_right (norm_nonneg _) hQ).trans h4
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem imageIsThickOfBallInvariant : ImageIsThickOfBallInvariant k := by
  intro K _ _ Ω _ _ _ η P L hP hL hF
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  exact Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.isThickOfInvariantUnderEtaleBall k η P _ hP (isImageField_fieldRange P) hF

theorem embeddingExtendsToGaussExtension_of_isometric (h : IsometricEmbeddingExtendsToGauss k) : EmbeddingExtendsToGaussExtension k := by
  intro K K' _ _ _ _ Ω _ _ _ _ s η η' i v c P L u hP hL hV hG hc hu
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  obtain ⟨P', h1, h2, h3⟩ := h η η' i v c P _ u hP (isImageField_fieldRange P) hV hG hc (isGaussTuple_overPrimeSubfield_iff.1 hu)
  exact ⟨P', h1, fun z => by rw [adjoinTuple_overPrimeSubfield]; exact h2 z, h3⟩

theorem familyGivesAmbientFamily : FamilyGivesAmbientFamily k := by
  intro K _ _ Ω _ _ _ _ N c η P L a R₀ S p e hB hc hP hL hK ha hcen hF
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  have ha' := isGaussTuple_overPrimeSubfield_iff.1 ha
  obtain ⟨g, hiso, hfix, hlink, hrep⟩ := Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.existsIsometricAutomorphismRepresenting k c η P _ a R₀ S p e hB.extS hc hP (isImageField_fieldRange P) ha' hcen hF
  have hh := Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.preservesSharpClosureOfRepresents k η P _ a R₀ S p e g hP (isImageField_fieldRange P) hK ha' hcen hF hiso hfix hlink hrep
  obtain ⟨cc, hcc, hgrp⟩ := Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.satisfiesGroupLawOfRepresents k η P _ a R₀ S p e g hP (isImageField_fieldRange P) ha' hcen hF hrep
  have e1 : (adjoinTuple (overPrimeSubfield P.fieldRange) a).toSubfield = (adjoinTuple P.fieldRange a).toSubfield := by rw [adjoinTuple_overPrimeSubfield]; rfl
  have e2 : groundField k Ω ⊓ (adjoinTuple P.fieldRange a).toSubfield = (algebraMap k Ω).fieldRange :=
    inf_eq_left.2 (by rintro _ ⟨x, rfl⟩; exact (adjoinTuple P.fieldRange a).algebraMap_mem x)
  refine ⟨⟨primeSubfieldAlgEquiv g, hiso, hfix, ?_, ?_⟩, hrep, cc, hcc, fun a' a'' hg Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  · unfold Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver
    rw [e1, e2]; exact hh
  · obtain ⟨ρ, h1, h2⟩ := hlink
    exact ⟨ρ, h1, by rintro _ ⟨x, rfl⟩; exact h2 x⟩
  · obtain ⟨j₁, h1⟩ := h1
    obtain ⟨j₂, h2⟩ := h2
    obtain ⟨j₃, h3⟩ := h3
    exact hgrp a' a'' hg Q₁.toRingHom Q₂.toRingHom Q₃.toRingHom ⟨j₁.toRingEquiv, h1⟩ ⟨j₂.toRingEquiv, h2⟩
      ⟨j₃.toRingEquiv, h3⟩

theorem torusMapsToTorus : TorusMapsToTorus k := by
  intro K _ _ Ω _ _ _ N j η P L a K₀ χ i₀ p e Φ hP hL ha ⟨l, h1, h2⟩ hr
  obtain rfl := hL.eq_overPrimeSubfield_fieldRange
  have ha' := isGaussTuple_overPrimeSubfield_iff.1 ha
  refine ⟨e l, ?_, fun i' => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    simpa using apply_eq_eval₂_of_approxRepresents hP ha' e hr f (MvPolynomial.C f) (by rw [h1 f hf, MvPolynomial.coe_C])
  · split_ifs with h
    · have := apply_eq_eval₂_of_approxRepresents hP ha' e hr (χ i') (MvPolynomial.C (χ i') * (1 + MvPolynomial.X l))
        (by rw [h2, if_pos h]; simp)
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_one,
        MvPolynomial.eval₂_X] at this
      exact this
    · simpa using apply_eq_eval₂_of_approxRepresents hP ha' e hr (χ i') (MvPolynomial.C (χ i')) (by rw [h2, if_neg h, MvPolynomial.coe_C])
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
