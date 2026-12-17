import Desingularization.SemistableReduction.SpecializationMaps.ScaledTranslationVariables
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

variable {A : Subalgebra k Ω}

theorem norm_map_eq_one_of_mul_eq_one {B : Subalgebra k Ω} (π : B →ₐ[k] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1) (e einv : B)
    (h : (e : Ω) * einv = 1) : ‖π e‖ = 1 := by
  have h1 : e * einv = 1 := Subtype.ext (by simpa using h)
  have h2 : π e * π einv = 1 := by rw [← map_mul, h1, map_one]
  have h3 : ‖π e‖ * ‖π einv‖ = 1 := by rw [← norm_mul, h2, norm_one]
  have a1 := hπ e
  have a2 := hπ einv
  by_contra hne
  have hlt : ‖π e‖ < 1 := lt_of_le_of_ne a1 hne
  have hlt2 : ‖π e‖ * ‖π einv‖ < 1 := by
    calc ‖π e‖ * ‖π einv‖ ≤ ‖π e‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  linarith

theorem extendedEmbedding_apply_eq_variables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = parameterAndGaussVariables Z i) :
    Z.Qb f = parameterAndGaussVariables Z i := by
  refine Fin.cases (motive := fun i => (f : Ω) = parameterAndGaussVariables Z i → Z.Qb f = parameterAndGaussVariables Z i)
    (fun h => ?_) (fun j h => ?_) i hf
  · have e : f = ⟨Y.u, Desingularization.SemistableReduction.EquivariantActions.LocalHenselizationBoundary.parameter_mem_adjoinTuple_gaussVariables Z⟩ := Subtype.ext (by simpa [TowerExtensions.parameterAndGaussVariables] using h)
    rw [e, Desingularization.SemistableReduction.EquivariantActions.LocalHenselizationBoundary.extendedEmbedding_parameter]
    simp [TowerExtensions.parameterAndGaussVariables]
  · have h' : (f : Ω) = Z.b j := by simpa [TowerExtensions.parameterAndGaussVariables] using h
    rw [Z.Qb_b j f h']
    simp [TowerExtensions.parameterAndGaussVariables]

theorem exists_adjoin_algHom_close_to_specializationMap [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (hGH : ExistsHomOfHenselianRepresentation k Ω) (Z : LaterGaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g) (j : Fin Z.m) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ)
    (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) (hpsi : ∃ hr : C'.r = Z.R₁.r, ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i))
    (S : Subalgebra k Ω) (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S) (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (hL2 : P₀.1 ∈ X.Lev 2)
    (Q'' : Point Z) (π₁ π₁' : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁)
    (hπ₁' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁') (ho₁ : LiesOver Z π₁ (actParameter Z true (shiftedParam Z j c) P₀)) (ho₁' : LiesOver Z π₁' Q'')
    (hIsInUnitBallOf : InUnitBallOf Z.R₁.x π₁ π₁') (hc' : ∀ i, ‖shiftedParam Z j c i‖₊ ≤ X.ρ)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : IsIntegrallyClosed A) (hA : ContainsPushedGenerators Y A)
    (hvR : ∀ i, parameterAndGaussVariables Z i ∈ Z.R₁.R) (hvA : ∀ i, parameterAndGaussVariables Z i ∈ A) (hRA : Z.R₁.R ≤ A)
    (ψ₀ ψ : A →ₐ[k] Ω) (hAdm₀ : Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ₀ : A →+* Ω)) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ : A →+* Ω))
    (hcl : ∀ f, ‖ψ f - ψ₀ f‖ < 1)
    (hψ₀R : ∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁)
    (hψR : ∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π₁' f₁)
    (hψ₀c : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = Y.s' i - polynomialConstants Z j c i)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = shiftedParam Z j c i * ψ ⟨parameterAndGaussVariables Z 0, hvA 0⟩)
    (Hs : Set Ω) (hHsR : Hs ⊆ Z.R₁.R) (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Hs)
    (hHsv : ∀ i, parameterAndGaussVariables Z i ∈ Hs) (hHsx : ∀ j, Z.R₁.x j ∈ Hs)
    (hrep : ∀ h ∈ Hs, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g.symm h)
    (hw : ∀ j, ∃ (W : (A →+* Ω) → Ω) (w z₀ : Ω) (hz₀ : z₀ ∈ A), Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) W ⟨z₀, hz₀⟩ ∧
      W (A.val : A →+* Ω) = w ∧ g.symm (Z.R₁.x j) = Z.R₁.x j * w ∧ ‖w - z₀‖ < 1 ∧ ‖w‖ = 1 ∧ z₀⁻¹ ∈ A)
    (hε : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : Ω) (m : Fin Z.R₁.r → ℤ) (W : (A →+* Ω) → Ω) (ε z₀ : Ω)
      (hz₀ : z₀ ∈ A), (f : Ω) = X.C₂.x i ∧ e ∈ Z.R₁.R ∧ ‖e‖ = 1 ∧ Z.Qb f = e * ∏ j, Z.R₁.x j ^ m j ∧
      Z.Qb f ∈ Hs ∧ Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = ε ∧ g.symm (Z.Qb f) = Z.Qb f * ε ∧
      ‖ε - z₀‖ < 1 ∧ ‖ε‖ = 1 ∧ z₀⁻¹ ∈ A) :
    ∃ Γ : Algebra.adjoin k Hs →ₐ[k] Ω, (∀ t, ‖Γ t‖ ≤ 1) ∧
      (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1) ∧
      (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs) (f₀ : productChartRing X.C₁ a),
        (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → Γ ⟨_, hf⟩ = X.mΘ false (shiftedParam Z j c) Q''.1 f₀) ∧
      (∀ j, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
        ϑ f = C'.x j ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖) ∧
      (∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
        (f : Ω) = X.C₂.x i ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖) ∧
      (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), (f : Ω) = parameterAndGaussVariables Z i →
        Γ ⟨_, hf⟩ = Q''.2 i) := by
  classical
  have hA₁C : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
    have hc : y ∈ localizationSetAtCenter (normValuation Ω) Z.A₁ := le_localizationAtCenterSubalgebra Z.A₁ hy
    rw [← Z.hA₁.2] at hc
    exact hc
  have hHs1' : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Hs :=
    fun f hf => hHs1 f (hA₁C _ hf)
  obtain ⟨Γ, hΓ⟩ := hGH A hA1 hIC g.symm Hs hrep ψ hAdm
  obtain ⟨Γ₀, hΓ₀⟩ := hGH A hA1 hIC g.symm Hs hrep ψ₀ hAdm₀
  have gΓ : IsHenselianCompatibleAt A ψ Hs g.symm Γ := hΓ
  have gΓ₀ : IsHenselianCompatibleAt A ψ₀ Hs g.symm Γ₀ := hΓ₀
  have h0 := apply_eq_specializationMap_of_isHenselianCompatibleAt hB Z hGaussAdjoin hGQ hg j c ϑ hTh S hϑS hvS P₀ hP₀ hL2 π₁ hπ₁ ho₁ hc' hA hvR hvA ψ₀ hψ₀R hψ₀c
    Hs hHsR hHs1' hHsv Γ₀ gΓ₀
  have h1 := apply_eq_letterMove_of_isHenselianCompatibleAt hB Z hGaussAdjoin hGQ hg hA hvR hvA π₁' hπ₁' Q''.1 ho₁'.1 (shiftedParam Z j c) hc' ψ hψR hψc Hs Γ gΓ
  have hcls := fun h => norm_sub_lt_one_of_isHenselianCompatibleAt A ψ ψ₀ hAdm hAdm₀ hcl Hs g.symm Γ Γ₀ gΓ gΓ₀ h
  have hrel : ∀ (y : Ω) (hy : y ∈ Hs) (w : Ω) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) W ⟨z₀, hz₀⟩ → W (A.val : A →+* Ω) = w → g.symm y = y * w → ‖w - z₀‖ < 1 → ‖w‖ = 1 →
      z₀⁻¹ ∈ A → (∀ (y₁ : productChartRing Z.R₁ a), (y₁ : Ω) = y → ‖π₁' y₁ - π₁ y₁‖ < ‖π₁ y₁‖) →
      ‖Γ ⟨y, Algebra.subset_adjoin hy⟩ - Γ₀ ⟨y, Algebra.subset_adjoin hy⟩‖ <
        ‖Γ₀ ⟨y, Algebra.subset_adjoin hy⟩‖ := by
    intro y hy w W z₀ hz₀ hW hWv hgw hwz hw1 hzi hπ
    have hyR : y ∈ Z.R₁.R := hHsR hy
    have hyA : y ∈ A := hRA hyR
    have hrel' : ‖ψ ⟨y, hyA⟩ - ψ₀ ⟨y, hyA⟩‖ < ‖ψ₀ ⟨y, hyA⟩‖ := by
      rw [hψR ⟨y, hyA⟩ ⟨y, MonomialElements.localRing_le_productChartRing Z.R₁ a hyR⟩ rfl hyR,
        hψ₀R ⟨y, hyA⟩ ⟨y, MonomialElements.localRing_le_productChartRing Z.R₁ a hyR⟩ rfl hyR]
      exact hπ _ rfl
    exact (eq_mul_and_norm_sub_lt_of_isHenselianCompatibleAt A ψ ψ₀ hAdm hAdm₀ hcl Hs g.symm Γ Γ₀ gΓ gΓ₀ ⟨y, Algebra.subset_adjoin hy⟩ hyA w hgw
      W z₀ hz₀ hW hWv hwz hw1 hzi hrel').2.2
  refine ⟨Γ, fun t => (hcls t).2.1, fun f hf => ?_, h1, fun j => ?_, fun i => ?_, fun i f hf hfv => ?_⟩
  · have hc := (hcls ⟨_, hf⟩).1
    rwa [h0 f hf] at hc
  · obtain ⟨hr, hps⟩ := hpsi
    obtain ⟨f, hfq, hfϑ⟩ := hps j
    have hxs : Z.Qb f ∈ Hs := hfq ▸ hHsx _
    obtain ⟨W, w, z₀, hz₀, hW, hWv, hgw, hwz, hw1, hzi⟩ := hw (Fin.cast hr j)
    refine ⟨f, Algebra.subset_adjoin hxs, hfϑ, ?_⟩
    have hc := hrel (Z.Qb f) hxs w W z₀ hz₀ hW hWv (by rw [hfq]; exact hgw) hwz hw1 hzi
      (fun y₁ hy₁ => hIsInUnitBallOf.2 _ y₁ (hy₁.trans hfq))
    rwa [h0 f _] at hc
  · obtain ⟨f, e, m, W, ε, z₀, hz₀, hfx, heR, he1, hmon, hfHs, hW, hWv, hgε, hεz, hε1, hzi⟩ := hε i
    refine ⟨f, Algebra.subset_adjoin hfHs, hfx, ?_⟩
    have key : ∀ y₁ : productChartRing Z.R₁ a, (y₁ : Ω) = Z.Qb f → ‖π₁' y₁ - π₁ y₁‖ < ‖π₁ y₁‖ := by
      intro y₁ hy₁
      have heRa : e ∈ productChartRing Z.R₁ a := MonomialElements.localRing_le_productChartRing Z.R₁ a heR
      have hxRa : ∀ j, Z.R₁.x j ∈ productChartRing Z.R₁ a := fun j => MonomialElements.localRing_le_productChartRing Z.R₁ a (Z.R₁.x_mem j).1
      have he0 : e ≠ 0 := fun hz => by
        rw [hz, norm_zero] at he1
        exact zero_ne_one he1
      have heinv : e⁻¹ ∈ productChartRing Z.R₁ a :=
        ⟨1, one_mem _, e, (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ _) heR, NNReal.eq (by simpa using he1),
          (one_div e).symm⟩
      have hπe : ‖π₁ ⟨e, heRa⟩‖ = 1 :=
        norm_map_eq_one_of_mul_eq_one π₁ (fun f => (hπ₁.1 f).1) ⟨e, heRa⟩ ⟨e⁻¹, heinv⟩ (mul_inv_cancel₀ he0)
      have hx0 : ∀ j, Z.R₁.x j ≠ 0 := fun j => Z.R₁.valIndep.1 j
      refine norm_map_sub_lt_of_eq_mul_prod_zpow π₁' π₁ y₁ ⟨e, heRa⟩ (fun j => ⟨Z.R₁.x j, hxRa j⟩) (fun j => hx0 j)
        (fun j hz => ?_) (fun j hz => ?_) m (by rw [hy₁, hmon]) (by rw [hπe]; exact hIsInUnitBallOf.1 _)
        (fun j => hIsInUnitBallOf.2 j _ rfl)
      · have hn := hπ₁'.2 j ⟨_, hxRa j⟩ rfl
        rw [hz, norm_zero] at hn
        exact hx0 j (norm_eq_zero.mp hn.symm)
      · have hn := hπ₁.2 j ⟨_, hxRa j⟩ rfl
        rw [hz, norm_zero] at hn
        exact hx0 j (norm_eq_zero.mp hn.symm)
    have hc := hrel (Z.Qb f) hfHs ε W z₀ hz₀ hW hWv hgε hεz hε1 hzi key
    rwa [h0 f _] at hc
  · have hq : Z.Qb f = parameterAndGaussVariables Z i := extendedEmbedding_apply_eq_variables Z i f hfv
    have hgs : g.symm (parameterAndGaussVariables Z i) = parameterAndGaussVariables Z i := by
      rw [AlgEquiv.symm_apply_eq]
      exact (Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall.apply_variables_of_isCompatibleAut Z hg i).symm
    have hF : Desingularization.HenselianFunctions.IsHenselianFunction (idealNormLtOne A) (fun π : A →+* Ω => π ⟨parameterAndGaussVariables Z i, hvA i⟩) :=
      ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩
    have e1 := (gΓ ⟨Z.Qb f, hf⟩).2 _ hF (by show parameterAndGaussVariables Z i = g.symm (Z.Qb f); rw [hq, hgs])
    rw [← e1]
    show ψ ⟨parameterAndGaussVariables Z i, hvA i⟩ = Q''.2 i
    rw [hψR ⟨parameterAndGaussVariables Z i, hvA i⟩ ⟨parameterAndGaussVariables Z i, MonomialElements.localRing_le_productChartRing Z.R₁ a (hvR i)⟩ rfl (hvR i)]
    exact ho₁'.2 i _ rfl

end
end Desingularization.SemistableReduction.EquivariantActions.GaussBallOntoCharts
