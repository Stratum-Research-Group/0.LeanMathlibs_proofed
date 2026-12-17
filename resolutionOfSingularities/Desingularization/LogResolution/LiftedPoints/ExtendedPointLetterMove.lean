import Desingularization.LogResolution.LiftedPoints.ShiftedParameterValues
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne Desingularization.LogResolution.AdditiveWords.NormOneApply

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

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
  have : ‖π e‖ * ‖π einv‖ < 1 := by
    calc ‖π e‖ * ‖π einv‖ ≤ ‖π e‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  linarith

theorem extendedPoint_apply_variables (Z : GaussExtension Y) (i : Fin (Z.m + 1)) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = allGaussVars Z i) :
    Z.Qb f = allGaussVars Z i := by
  refine Fin.cases (motive := fun i => (f : Ω) = allGaussVars Z i → Z.Qb f = allGaussVars Z i) (fun h => ?_) (fun j h => ?_) i hf
  · have e : f = ⟨Y.u, Desingularization.LogResolution.AdditiveWords.LocalHenselizationCharts.gaussVariable_mem_adjoinTuple_gaussVars Z⟩ := Subtype.ext (by simpa [ChartDynamics.allGaussVars] using h)
    rw [e, Desingularization.LogResolution.AdditiveWords.LocalHenselizationCharts.extendedPoint_gaussVariable]; simp [ChartDynamics.allGaussVars]
  · have h' : (f : Ω) = Z.b j := by simpa [ChartDynamics.allGaussVars] using h
    rw [Z.Qb_b j f h']; simp [ChartDynamics.allGaussVars]

theorem exists_algHom_adjoin_eq_letterMove [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hGH : ExistsRingHomOfPresentedFunctions k Ω) (Z : GaussExtension Y)
    (hGaussAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g) (j : Fin Z.m) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (hpsi : ∃ hr : C'.r = Z.R₁.r, ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i))
    (S : Subalgebra k Ω) (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S)
    (hvS : ∀ i, allGaussVars Z i ∈ S) (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (hL2 : P₀.1 ∈ X.Lev 2)
    (Q'' : Point Z) (π₁ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁)
    (hπ₁' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁') (ho₁ : LiesOver Z π₁ (thetaMap Z true (shiftedParameter Z j c) P₀)) (ho₁' : LiesOver Z π₁' Q'')
    (hIsInUnitBallOf : IsInUnitBallOf Z.R₁.x π₁ π₁') (hc' : ∀ i, ‖shiftedParameter Z j c i‖₊ ≤ X.ρ)
    (hA1 : ∀ f ∈ A, ‖f‖ ≤ 1) (hIC : HasIdentityPrinciple Y.pushedGround A) (hA : ContainsChartGenerators Y A)
    (hvR : ∀ i, allGaussVars Z i ∈ Z.R₁.R) (hvA : ∀ i, allGaussVars Z i ∈ A) (hRA : Z.R₁.R ≤ A)
    (ψ₀ ψ : A →ₐ[k] Ω) (hAdm₀ : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ₀ : A →+* Ω)) (hAdm : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω))
    (hcl : ∀ f, ‖ψ f - ψ₀ f‖ < 1)
    (hψ₀R : ∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁)
    (hψR : ∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π₁' f₁)
    (hψ₀c : ∀ i (f : A), (f : Ω) = Y.c i → ψ₀ f = Y.s' i - constantsAtRatio Z j c i)
    (hψc : ∀ i (f : A), (f : Ω) = Y.c i → ψ f = shiftedParameter Z j c i * ψ ⟨allGaussVars Z 0, hvA 0⟩)
    (Hs : Set Ω) (hHsR : Hs ⊆ Z.R₁.R) (hHs1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Hs)
    (hHsv : ∀ i, allGaussVars Z i ∈ Hs) (hHsx : ∀ j, Z.R₁.x j ∈ Hs)
    (hrep : ∀ h ∈ Hs, ∃ F, PushedBall.IsPresentedFunction (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g.symm h)
    (hw : ∀ j, ∃ (W : (A →+* Ω) → Ω) (w z₀ : Ω) (hz₀ : z₀ ∈ A), IsPresentedFunctionWithResidue (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧
      W (A.val : A →+* Ω) = w ∧ g.symm (Z.R₁.x j) = Z.R₁.x j * w ∧ ‖w - z₀‖ < 1 ∧ ‖w‖ = 1 ∧ z₀⁻¹ ∈ A)
    (hε : ∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : Ω) (m : Fin Z.R₁.r → ℤ) (W : (A →+* Ω) → Ω) (ε z₀ : Ω)
      (hz₀ : z₀ ∈ A), (f : Ω) = X.C₂.x i ∧ e ∈ Z.R₁.R ∧ ‖e‖ = 1 ∧ Z.Qb f = e * ∏ j, Z.R₁.x j ^ m j ∧
      Z.Qb f ∈ Hs ∧ IsPresentedFunctionWithResidue (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ ∧ W (A.val : A →+* Ω) = ε ∧ g.symm (Z.Qb f) = Z.Qb f * ε ∧
      ‖ε - z₀‖ < 1 ∧ ‖ε‖ = 1 ∧ z₀⁻¹ ∈ A) :
    ∃ Γ : Algebra.adjoin k Hs →ₐ[k] Ω, (∀ t, ‖Γ t‖ ≤ 1) ∧
      (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1) ∧
      ((Y.pushedGround : Set Ω) ⊆ Hs ∧ ∃ θ : ℝ, θ < 1 ∧ ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
        (f : Ω) ∈ κg → ‖Γ ⟨_, hf⟩ - ϑ f‖ ≤ θ) ∧
      (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs) (f₀ : centerSubalgebraSupAdjoin X.C₁ a),
        (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → Γ ⟨_, hf⟩ = X.mΘ false (shiftedParameter Z j c) Q''.1 f₀) ∧
      (∀ j, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
        ϑ f = C'.x j ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖) ∧
      (∀ i, ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs),
        (f : Ω) = X.C₂.x i ∧ ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖) ∧
      (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : Z.Qb f ∈ Algebra.adjoin k Hs), (f : Ω) = allGaussVars Z i →
        Γ ⟨_, hf⟩ = Q''.2 i) := by
  classical
  have hA₁C : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
    have : y ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hy
    rw [← Z.hA₁.2] at this; exact this
  have hHs1' : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ Hs := fun f hf => hHs1 f (hA₁C _ hf)
  have hκs : (Y.pushedGround : Set Ω) ⊆ Hs := by
    intro z hz
    rw [← Z.movedGround_extendedPoint] at hz
    obtain ⟨f, hf, rfl⟩ := hz
    exact hHs1 f (mem_centerRing_of_isCenterOfFiniteType X.G₁ _ hf)
  have hlk : IsUniformlyNearId Y.pushedGround g.symm := by
    refine IsUniformlyNearId.symm ?_ hg.1
    obtain ⟨ρ, h1, h2⟩ := Y.Θp.isUniformlyNearId_toAlgEquiv
    exact ⟨ρ, h1, fun c hc => by rw [hg.2.1 c ((le_sup_left : Y.Q.fieldRange ≤ _) (Y.vff.1.mem_of_mem_ground c hc))]; exact h2 c hc⟩
  obtain ⟨Γ, ⟨θ₁, t1, hθ₁⟩, hΓ⟩ := hGH _ A hA1 hIC g.symm Hs hlk hκs hrep ψ hAdm
  obtain ⟨Γ₀, ⟨θ₀, t0, hθ₀⟩, hΓ₀⟩ := hGH _ A hA1 hIC g.symm Hs hlk hκs hrep ψ₀ hAdm₀
  have gΓ : IsPresentedValueAt Y.pushedGround A ψ Hs g.symm Γ := hΓ
  have gΓ₀ : IsPresentedValueAt Y.pushedGround A ψ₀ Hs g.symm Γ₀ := hΓ₀
  have h0 := apply_eq_of_isPresentedValueAt_of_isSpecialisationAt hB Z hGaussAdjoin hGQ hg j c ϑ hTh S hϑS hvS P₀ hP₀ hL2 π₁ hπ₁ ho₁ hc' hA hvR hvA ψ₀ hψ₀R hψ₀c Hs hHsR
    hHs1' hHsv Γ₀ gΓ₀
  have h1 := apply_eq_letterMove_of_isPresentedValueAt hB Z hGaussAdjoin hGQ hg hA hvR hvA π₁' hπ₁' Q''.1 ho₁'.1 (shiftedParameter Z j c) hc' ψ hψR hψc Hs Γ gΓ
  have hcls := fun h => norm_sub_lt_one_and_norm_le_one_of_near A ψ ψ₀ hAdm hAdm₀ hcl Hs g.symm Γ Γ₀ gΓ gΓ₀ h
  have hrel : ∀ (y : Ω) (hy : y ∈ Hs) (w : Ω) (W : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      IsPresentedFunctionWithResidue (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) W ⟨z₀, hz₀⟩ → W (A.val : A →+* Ω) = w → g.symm y = y * w → ‖w - z₀‖ < 1 → ‖w‖ = 1 →
      z₀⁻¹ ∈ A → (∀ (y₁ : centerSubalgebraSupAdjoin Z.R₁ a), (y₁ : Ω) = y → ‖π₁' y₁ - π₁ y₁‖ < ‖π₁ y₁‖) →
      ‖Γ ⟨y, Algebra.subset_adjoin hy⟩ - Γ₀ ⟨y, Algebra.subset_adjoin hy⟩‖ <
        ‖Γ₀ ⟨y, Algebra.subset_adjoin hy⟩‖ := by
    intro y hy w W z₀ hz₀ hW hWv hgw hwz hw1 hzi hπ
    have hyR : y ∈ Z.R₁.R := hHsR hy
    have hyA : y ∈ A := hRA hyR
    have hrel' : ‖ψ ⟨y, hyA⟩ - ψ₀ ⟨y, hyA⟩‖ < ‖ψ₀ ⟨y, hyA⟩‖ := by
      rw [hψR ⟨y, hyA⟩ ⟨y, MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a hyR⟩ rfl hyR,
        hψ₀R ⟨y, hyA⟩ ⟨y, MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a hyR⟩ rfl hyR]
      exact hπ _ rfl
    exact (isPresentedValueAt_eq_mul_and_norm_sub_lt A ψ ψ₀ hAdm hAdm₀ hcl Hs g.symm Γ Γ₀ gΓ gΓ₀ ⟨y, Algebra.subset_adjoin hy⟩ hyA w hgw W z₀ hz₀
      hW hWv hwz hw1 hzi hrel').2.2
  refine ⟨Γ, fun t => (hcls t).2.1, fun f hf => ?_, ⟨hκs, ?_⟩, h1, fun j => ?_, fun i => ?_, fun i f hf hfv => ?_⟩
  · have := (hcls ⟨_, hf⟩).1
    rwa [h0 f hf] at this
  · obtain ⟨θ₂, t2, hθ₂⟩ := hIsInUnitBallOf.1
    refine ⟨max θ₁ (max θ₂ θ₀), max_lt t1 (max_lt t2 t0), fun f hf hκ => ?_⟩
    have hκ₁ : Z.Qb f ∈ Y.pushedGround := by rw [← Z.movedGround_extendedPoint]; exact ⟨f, hκ, rfl⟩
    have hR : Z.Qb f ∈ Z.R₁.R := mem_centerRing_of_isCenterOfFiniteType Z.chart_isCenterOfFiniteType _ hκ₁
    have a1 := hθ₁ ⟨_, hf⟩ ⟨_, hRA hR⟩ hκ₁ rfl
    have a0 := hθ₀ ⟨_, hf⟩ ⟨_, hRA hR⟩ hκ₁ rfl
    have a2 := hθ₂ ⟨_, MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a hR⟩
    rw [← hψR ⟨_, hRA hR⟩ _ rfl hR, ← hψ₀R ⟨_, hRA hR⟩ _ rfl hR] at a2
    rw [h0 f hf, norm_sub_rev] at a0
    rw [show Γ ⟨_, hf⟩ - ϑ f = (Γ ⟨_, hf⟩ - ψ ⟨_, hRA hR⟩) + ((ψ ⟨_, hRA hR⟩ - ψ₀ ⟨_, hRA hR⟩) + (ψ₀ ⟨_, hRA hR⟩ - ϑ f)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max a1
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max a2 a0)))
  · obtain ⟨hr, hps⟩ := hpsi
    obtain ⟨f, hfq, hfϑ⟩ := hps j
    have hxs : Z.Qb f ∈ Hs := hfq ▸ hHsx _
    obtain ⟨W, w, z₀, hz₀, hW, hWv, hgw, hwz, hw1, hzi⟩ := hw (Fin.cast hr j)
    refine ⟨f, Algebra.subset_adjoin hxs, hfϑ, ?_⟩
    have := hrel (Z.Qb f) hxs w W z₀ hz₀ hW hWv (by rw [hfq]; exact hgw) hwz hw1 hzi
      (fun y₁ hy₁ => hIsInUnitBallOf.2 _ y₁ (hy₁.trans hfq))
    rwa [h0 f _] at this
  · obtain ⟨f, e, m, W, ε, z₀, hz₀, hfx, heR, he1, hmon, hfHs, hW, hWv, hgε, hεz, hε1, hzi⟩ := hε i
    refine ⟨f, Algebra.subset_adjoin hfHs, hfx, ?_⟩
    have key : ∀ y₁ : centerSubalgebraSupAdjoin Z.R₁ a, (y₁ : Ω) = Z.Qb f → ‖π₁' y₁ - π₁ y₁‖ < ‖π₁ y₁‖ := by
      intro y₁ hy₁
      have heRa : e ∈ centerSubalgebraSupAdjoin Z.R₁ a := MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a heR
      have hxRa : ∀ j, Z.R₁.x j ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun j => MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a (Z.R₁.x_mem j).1
      have he0 : e ≠ 0 := fun h0 => by rw [h0, norm_zero] at he1; exact zero_ne_one he1
      have heinv : e⁻¹ ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        ⟨1, one_mem _, e, (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ _) heR, NNReal.eq (by simpa using he1),
          (one_div e).symm⟩
      have hπe : ‖π₁ ⟨e, heRa⟩‖ = 1 :=
        norm_map_eq_one_of_mul_eq_one π₁ (fun f => (hπ₁.1 f).1) ⟨e, heRa⟩ ⟨e⁻¹, heinv⟩ (mul_inv_cancel₀ he0)
      have hx0 : ∀ j, Z.R₁.x j ≠ 0 := fun j => Z.R₁.valIndep.1 j
      refine norm_map_sub_lt_of_eq_mul_prod_zpow π₁' π₁ y₁ ⟨e, heRa⟩ (fun j => ⟨Z.R₁.x j, hxRa j⟩) (fun j => hx0 j) (fun j h0 => ?_)
        (fun j h0 => ?_) m (by rw [hy₁, hmon]) (by rw [hπe]; exact LocalHenselizationNorms.norm_sub_lt_one_of_isInUnitBallOf hIsInUnitBallOf _) (fun j => hIsInUnitBallOf.2 j _ rfl)
      · have := hπ₁'.2 j ⟨_, hxRa j⟩ rfl
        rw [h0, norm_zero] at this
        exact hx0 j (norm_eq_zero.mp this.symm)
      · have := hπ₁.2 j ⟨_, hxRa j⟩ rfl
        rw [h0, norm_zero] at this
        exact hx0 j (norm_eq_zero.mp this.symm)
    have := hrel (Z.Qb f) hfHs ε W z₀ hz₀ hW hWv hgε hεz hε1 hzi key
    rwa [h0 f _] at this
  · have hq : Z.Qb f = allGaussVars Z i := extendedPoint_apply_variables Z i f hfv
    have hgs : g.symm (allGaussVars Z i) = allGaussVars Z i := by
      rw [AlgEquiv.symm_apply_eq]; exact (Desingularization.LogResolution.AdditiveWords.PulledPointFunction.apply_variables_of_isCompatibleAutomorphism Z hg i).symm
    have hF : PushedBall.IsPresentedFunction (groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) (fun π : A →+* Ω => π ⟨allGaussVars Z i, hvA i⟩) := ⟨_, Desingularization.LogResolution.PushedBall.IsPresentedFunction.const _⟩
    have e1 := (gΓ ⟨Z.Qb f, hf⟩).2 _ hF (by show allGaussVars Z i = g.symm (Z.Qb f); rw [hq, hgs])
    rw [← e1]
    show ψ ⟨allGaussVars Z i, hvA i⟩ = Q''.2 i
    rw [hψR ⟨allGaussVars Z i, hvA i⟩ ⟨allGaussVars Z i, MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a (hvR i)⟩ rfl (hvR i)]
    exact ho₁'.2 i _ rfl

end
end Desingularization.LogResolution.AdditiveWords.ShiftedDynamicsSurjectivity
