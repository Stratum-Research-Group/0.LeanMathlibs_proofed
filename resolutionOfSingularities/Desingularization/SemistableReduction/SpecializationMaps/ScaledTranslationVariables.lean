import Desingularization.SemistableReduction.SpecializationMaps.LaurentMonomialNorms
import Desingularization.SemistableReduction.EquivariantFamilies.CompatibleAutomorphism
import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingParameter
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.GaussBallOntoCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall Desingularization.SemistableReduction.EquivariantActions.UnitNormMap

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}
open Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall

variable {A : Subalgebra k Ω}

theorem variables_zero (Z : LaterGaussExtension Y) : parameterAndGaussVariables Z 0 = Y.u := rfl

theorem variables_succ (Z : LaterGaussExtension Y) (i : Fin Z.m) : parameterAndGaussVariables Z i.succ = Z.b i := by simp [TowerExtensions.parameterAndGaussVariables]

theorem map_scaledTranslation_eq (Z : LaterGaussExtension Y) (hA : Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.ContainsPushedGenerators Y A) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (s : Fin X.e → Ω) (ψ : A →ₐ[k] Ω)
    (hψR : ∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π f₁)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = s i * ψ ⟨parameterAndGaussVariables Z 0, hvA 0⟩) (i : Fin X.e) :
    (ψ : A →+* Ω) (Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.scaledTranslation hA i) = π ⟨secondChartRingHom Y X.ν₂, secondChartRingHom_mem_productChartRing Z X.ν₂⟩ * s i := by
  have hu : Y.u ≠ 0 := LocalHenselizationBoundary.parameter_ne_zero Y
  have hm : (secondChartRingHom Y X.ν₂ / Y.u) * parameterAndGaussVariables Z 0 = secondChartRingHom Y X.ν₂ := by rw [variables_zero]; exact div_mul_cancel₀ _ hu
  have e1 : Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.scaledTranslation hA i = (⟨secondChartRingHom Y X.ν₂ / Y.u, hA.nu⟩ : A) * ⟨Y.c i, hA.c i⟩ := Subtype.ext rfl
  have e2 : ψ ⟨Y.c i, hA.c i⟩ = s i * ψ ⟨parameterAndGaussVariables Z 0, hvA 0⟩ := hψc i _ rfl
  have e3 : ψ ((⟨secondChartRingHom Y X.ν₂ / Y.u, hA.nu⟩ : A) * ⟨parameterAndGaussVariables Z 0, hvA 0⟩) = π ⟨secondChartRingHom Y X.ν₂, secondChartRingHom_mem_productChartRing Z X.ν₂⟩ := by
    refine hψR _ _ ?_ ?_
    · exact hm
    · show (secondChartRingHom Y X.ν₂ / Y.u) * parameterAndGaussVariables Z 0 ∈ Z.R₁.R
      rw [hm]; exact secondChartRingHom_mem_chart Z _
  show ψ (Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.scaledTranslation hA i) = _
  rw [e1, map_mul, e2, ← e3, map_mul]
  ring

theorem apply_eq_letterMove_of_isHenselianCompatibleAt [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g) (hA : Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.ContainsPushedGenerators Y A) (_hvR : ∀ i, parameterAndGaussVariables Z i ∈ Z.R₁.R) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (Q₀ : productChartRing X.C₁ a →ₐ[k] Ω) (hU : Z.IsPointUnder π Q₀)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (ψ : A →ₐ[k] Ω)
    (hψR : ∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π f₁)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = s i * ψ ⟨parameterAndGaussVariables Z 0, hvA 0⟩)
    (Hs : Set Ω) (Γ : Algebra.adjoin k Hs →ₐ[k] Ω) (hΓ : IsHenselianCompatibleAt A ψ Hs g.symm Γ) :
    ∀ (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hy : Z.Qb y ∈ Algebra.adjoin k Hs) (y₀ : productChartRing X.C₁ a),
      (y : Ω) ∈ X.C₁.R → (y : Ω) = y₀ → Γ ⟨_, hy⟩ = X.mΘ false s Q₀ y₀ := by
  intro y hy y₀ hyC hyy₀
  have hK : (y : Ω) ∈ K := MonomialElements.mem_of_mem_localRing X.C₁ hyC
  obtain ⟨b, hbv⟩ : ∃ b : chartSubring X.C₁, ((b : K) : Ω) = y := ⟨⟨⟨y, hK⟩, hyC⟩, rfl⟩
  have hyb : ∀ h, (⟨((b : K) : Ω), h⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = y := fun _ => Subtype.ext hbv
  have e1 : Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.pulledBackFunction hA b (A.val : A →+* Ω) = g.symm ((⟨_, hy⟩ : Algebra.adjoin k Hs) : Ω) := by
    rw [pulledBackFunction_val_eq_symm_extendedEmbedding Z g hg hA b, hyb]
  have hχr : ∀ r : chartSubring X.C₂, (ψ : A →+* Ω) (Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.chartSubringHom hA r) = π ⟨secondChartRingHom Y r, secondChartRingHom_mem_productChartRing Z r⟩ :=
    fun r => hψR (Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.chartSubringHom hA r) ⟨secondChartRingHom Y r, secondChartRingHom_mem_productChartRing Z r⟩ rfl (secondChartRingHom_mem_chart Z r)
  have h2 := (hΓ ⟨_, hy⟩).2 (Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.pulledBackFunction hA b) ⟨_, Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.isHenselianFunctionWithResidue_pulledBackFunction Z hA b⟩ e1
  rw [← h2, pulledBackFunction_eq_letterMove hB Z hGaussAdjoin hGQ hA π hπ Q₀ hU s hs (ψ : A →+* Ω) hχr
    (map_scaledTranslation_eq Z hA hvA π s ψ hψR hψc) b]
  congr 1
  exact Subtype.ext (hbv.trans hyy₀)

theorem shiftedParam_mul_parameter (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParam Z j c i * Y.u = Y.s' i - polynomialConstants Z j c i := by
  have hu : Y.u ≠ 0 := LocalHenselizationBoundary.parameter_ne_zero Y
  show (Y.s' i / Y.u - Polynomial.aeval (parameterAndGaussVariables Z j.succ / parameterAndGaussVariables Z 0) (c i) / parameterAndGaussVariables Z 0) * Y.u = _
  rw [variables_zero, variables_succ, sub_mul, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
  rfl

theorem extendedEmbedding_eq_variables_of_coe_eq (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hi : (y : Ω) = parameterAndGaussVariables Z i) :
    Z.Qb y = parameterAndGaussVariables Z i := by
  rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩
  · rw [h] at hi ⊢
    have : y = ⟨Y.u, LocalHenselizationBoundary.parameter_mem_adjoinTuple_gaussVariables Z⟩ := Subtype.ext hi
    rw [this]; exact LocalHenselizationBoundary.extendedEmbedding_parameter Z
  · rw [h] at hi ⊢
    exact Z.Qb_b l y hi

theorem apply_eq_specializationMap_of_isHenselianCompatibleAt [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω)
    (hTh : IsSpecializationMap Z j c ϑ)
    (S : Subalgebra k Ω) (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S) (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (hL2 : P₀.1 ∈ X.Lev 2)
    (π₁ : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁) (ho₁ : LiesOver Z π₁ (actParameter Z true (shiftedParam Z j c) P₀))
    (hc' : ∀ i, ‖shiftedParam Z j c i‖₊ ≤ X.ρ) (hA : Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall.ContainsPushedGenerators Y A) (hvR : ∀ i, parameterAndGaussVariables Z i ∈ Z.R₁.R) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A)
    (ψ₀ : A →ₐ[k] Ω) (hψR : ∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = Y.s' i - polynomialConstants Z j c i)
    (Hs : Set Ω) (hHsR : Hs ⊆ Z.R₁.R) (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Hs)
    (hHsv : ∀ i, parameterAndGaussVariables Z i ∈ Hs) (Γ₀ : Algebra.adjoin k Hs →ₐ[k] Ω) (hΓ₀ : IsHenselianCompatibleAt A ψ₀ Hs g.symm Γ₀) :
    ∀ (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hy : Z.Qb y ∈ Algebra.adjoin k Hs), Γ₀ ⟨_, hy⟩ = ϑ y := by
  have hvv : ∀ i, ψ₀ ⟨parameterAndGaussVariables Z i, hvA i⟩ = parameterAndGaussVariables Z i := fun i => by
    rw [hψR ⟨parameterAndGaussVariables Z i, hvA i⟩ ⟨parameterAndGaussVariables Z i, MonomialElements.localRing_le_productChartRing Z.R₁ a (hvR i)⟩ rfl (hvR i), ho₁.2 i _ rfl]
    show P₀.2 i = parameterAndGaussVariables Z i
    exact hP₀.2.2 i ⟨parameterAndGaussVariables Z i, hvS i⟩ rfl
  have hψc' : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = shiftedParam Z j c i * ψ₀ ⟨parameterAndGaussVariables Z 0, hvA 0⟩ := fun i f hf => by
    rw [hψc i f hf, hvv 0, variables_zero, shiftedParam_mul_parameter]
  have hG1 := apply_eq_letterMove_of_isHenselianCompatibleAt hB Z hGaussAdjoin hGQ hg hA hvR hvA π₁ hπ₁ (X.mΘ true (shiftedParam Z j c) P₀.1) ho₁.1 (shiftedParam Z j c) hc' ψ₀ hψR hψc'
    Hs Γ₀ hΓ₀
  have hinv := (X.m_inv P₀.1 hL2 true).1 (shiftedParam Z j c) hc'
  simp only [Bool.not_true] at hinv
  have hgv : ∀ i (y : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (y : Ω) = parameterAndGaussVariables Z i →
      ∃ hy : Z.Qb y ∈ Algebra.adjoin k Hs, Γ₀ ⟨_, hy⟩ = ϑ y := by
    intro i y hi
    have hQ := extendedEmbedding_eq_variables_of_coe_eq Z i y hi
    have hy : Z.Qb y ∈ Algebra.adjoin k Hs := by rw [hQ]; exact Algebra.subset_adjoin (hHsv i)
    refine ⟨hy, ?_⟩
    have hF : (fun χ : A →+* Ω => χ ⟨parameterAndGaussVariables Z i, hvA i⟩) (A.val : A →+* Ω) =
        g.symm ((⟨_, hy⟩ : Algebra.adjoin k Hs) : Ω) := by
      show parameterAndGaussVariables Z i = g.symm (Z.Qb y)
      rw [hQ]; exact ((g.symm_apply_eq).2 (apply_variables_of_isCompatibleAut Z hg i).symm).symm
    have h2 := (hΓ₀ ⟨_, hy⟩).2 _ ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := idealNormLtOne A) ⟨parameterAndGaussVariables Z i, hvA i⟩⟩ hF
    rw [← h2, hTh.2 i y hi]
    exact hvv i
  refine apply_eq_of_eq_on_generators Z ϑ Hs hHsR Γ₀ (Z.A₁ : Set Ω) (Algebra.adjoin_eq Z.A₁).symm ?_ ?_
  · intro f hf
    have h1 : f ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := le_localizationAtCenterSubalgebra Z.A₁ hf
    rw [← Z.hA₁.2] at h1
    exact mem_adjoinTuple_of_mem_thirdChart Z (secondChart_le_thirdChart X (firstChart_le_secondChart X h1))
  · intro y hy
    rcases hy with hyA | hyv
    · have hyC : (y : Ω) ∈ X.C₁.R := by
        have h1 : (y : Ω) ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := le_localizationAtCenterSubalgebra Z.A₁ hyA
        rw [← Z.hA₁.2] at h1; exact h1
      refine ⟨Algebra.subset_adjoin (hHs1 y hyA), ?_⟩
      rw [hG1 y _ ⟨y, MonomialElements.localRing_le_productChartRing X.C₁ a hyC⟩ hyC rfl, hinv]
      exact hP₀.1 y _ ⟨ϑ y, hϑS y hyC⟩ hyC rfl rfl
    · obtain ⟨i, hi⟩ : ∃ i, (y : Ω) = parameterAndGaussVariables Z i := by
        rcases hyv with h | ⟨j, hj⟩
        · exact ⟨0, h⟩
        · exact ⟨j.succ, by rw [variables_succ]; exact hj.symm⟩
      exact hgv i y hi

end
end Desingularization.SemistableReduction.EquivariantActions.GaussBallOntoCharts
