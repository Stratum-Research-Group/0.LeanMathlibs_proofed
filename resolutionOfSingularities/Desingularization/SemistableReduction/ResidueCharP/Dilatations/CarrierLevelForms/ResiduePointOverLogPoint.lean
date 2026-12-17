import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsInImageSubalgebra
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem exists_monomial_generator_isUnitIn (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K}
    {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h : VerticalSetting A L 𝔰 G Y ξ φ) {O R : Subalgebra L.valuation.integer L.FormField} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y) (hRO : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O)
    (hξO : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O) (hRξ : R ≤ ξ) :
    ∃ γ, φ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {γ} ∧ γ ∈ monomialsAtPoint L R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ γ := by
  have lI := hIL L.toDiscreteSubfieldOver
  have hYY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y Y := ⟨subset_rfl, h.op.2⟩
  have hRY := hOY hRO
  obtain ⟨γ, hγ⟩ := h.phiP R hRY
  have hγφ : γ ∈ φ R := by
    rw [hγ]
    exact Submodule.subset_span rfl
  have hγR : γ ∈ R := (lI.at_pt hYY h.phiI hRY).1 hγφ
  obtain ⟨n, hn⟩ := h.phiN
  have hpn := hn R hRY
  rw [hγ] at hpn
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hpn
    rw [smul_zero] at hc
    exact pow_ne_zero n uniformizerForm_ne_zero hc.symm
  refine ⟨γ, hγ, mem_monomialsAtPoint_iff.2 ⟨hγR, hγ0, n, hpn⟩, ?_⟩
  obtain ⟨S, -, hSO, -, hSgen⟩ := h.phiI O hO hOY
  have h1 := h.unit
  rw [hSgen ξ hξO] at h1
  have hS : S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ {γ} := by
    intro s hs
    have hs' : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {γ} := by
      rw [← hγ, hSgen R hRO]
      exact Submodule.subset_span hs
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hs'
    exact Submodule.mem_span_singleton.2 ⟨⟨c, hRξ c.2⟩, hc⟩
  exact isUnitIn_of_one_mem_span (hRξ hγR) (Submodule.span_le.2 hS h1)

theorem residuePointGoodOverLogPoint_of_residueChartIsEtaleLogChart [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hRC : ResidueChartSpec g)
    (hMR : MonomialResidueIsMonomial g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hResidueChartIsEtaleLogChart : ResidueChartIsEtaleLogChart g) : ResiduePointGoodOverLogPoint g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' c' h hρ hres R' hR' R hb hlg
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aV := ChartAxioms.normalVarietyProperties kk
  have lB := hBL L.toDiscreteSubfieldOver
  obtain ⟨huq, hch⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  have hR'r : R' ∈ normalizedResidueSpace Y ρ := hres.X_eq ▸ hR'
  have hloc' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem aB aV F'.var hR'
  have huq' : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R := fun R₂ h2 => huq R' R₂ R hloc' h2 hb
  obtain ⟨A', ⟨r, s, m, t, e, z, hA'⟩, hRA', hA'Y⟩ := hlg
  have hRloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := (lB.spec_iff.1 hRA').1
  have hA'R : A' ≤ R := (lB.spec_iff.1 hRA').2.1
  obtain ⟨hA'ξ, hNch, hNiff⟩ := hch A' hA'.1 hA'Y (hA'R.trans hb.2.1)
  have hξloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := by
    obtain ⟨A₀, -, hA₀, -⟩ := h.op.2 ξ h.memY
    exact (lB.spec_iff.1 hA₀).1
  have hξA' : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' := lB.spec_iff.2 ⟨hξloc, hA'ξ⟩
  obtain ⟨r', eb, Q, W, a₀, hLC, hlift, hface⟩ := hResidueChartIsEtaleLogChart A.K L A' r s m t e z hA' ξ hξA' h.str K' ρ hρ
  have hN : Desingularization.LogRegularModels.normalization (imageSubalgebra ρ A') = imageSubalgebra ρ A' := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.normalization_eq_self_of_isNormal aB hLC.1.2.2
  have hR'A : R' ∈ Desingularization.LogRegularModels.spec (imageSubalgebra ρ A') := by
    rw [← hN]
    exact (hNiff R').2 ⟨hR'r, R, hRA', hb⟩
  have hĀR' : imageSubalgebra ρ A' ≤ R' := (aB.spec_iff.1 hR'A).2.1
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' := ⟨_, hLC.1, hR'A⟩
  obtain ⟨C, ψ, -, hCQ, -, hψu, -⟩ := ChartAxioms.logChartPointHasLogCoord kk K' _ _ r' 0 s eb Q _ W a₀ hLC R' hR'A
  obtain ⟨γ, hγ, hγM, hγU⟩ := exists_monomial_generator_isUnitIn hIL h hA'.1 hA'Y hRA' hξA' hb.2.1
  have hγR : γ ∈ R := hγM.1
  have hπ : F'.π R' = Desingularization.LogRegularModels.spanIn R' {ρ ⟨γ, hb.2.1 hγR⟩} := by
    rw [hres.π_eq R' hR']
    exact residueIdeal_eq_spanIn_singleton_of_eq_span huq' hb φ hγR hγ
  obtain ⟨-, -, -, -, ⟨hPle, -⟩, -, ha₀Q, hord, -⟩ := id hLC
  have key : Desingularization.LogRegularModels.radical R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀} = Desingularization.LogRegularModels.radical R' (F'.π R') := by
    rw [hπ, radical_spanIn]
    apply Set.Subset.antisymm
    · obtain ⟨q, hq, hq0, hqU⟩ := hLM kk g g.E₀ A.K L A' r s m t e z hA' R hRA' γ hγM
      have hT0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hqU
        exact hqU.2.1 rfl
      have hMonomialUnit : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) := by
        have hdd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = γ / (γ / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) := by
          rw [div_div_cancel₀ hγM.2.1]
        rw [hdd]
        exact valuationRing_isUnitIn_div hγU (valuationRing_isUnitIn_mono hb.2.1 hqU)
      obtain ⟨a, haQ, c, hc0, hce⟩ := hface q ⟨⟨hq, hq0⟩, hMonomialUnit⟩ ⟨_, hMonomialUnit.1⟩ rfl
      obtain ⟨n, hn⟩ := hord a haQ
      refine radical_singleton_subset_of_pow_mem_span (n := n) (Submodule.mem_span_singleton.2 ?_)
      have hvU := isUnitIn_mono hb.2.2.1 (isUnitIn_imageSubalgebra_of_isUnitIn (ρ := ρ) hb.2.1 hqU)
      have hw : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb (n • a₀ - a) ∈ R' :=
        hĀR' (hPle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hn, rfl⟩))))
      have hsplit : ρ ⟨γ, hb.2.1 hγR⟩ = ρ ⟨γ / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q, hb.2.1 hqU.1⟩ * ρ ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q, hMonomialUnit.1⟩ := by
        rw [← map_mul]
        exact congrArg ρ (Subtype.ext (div_mul_cancel₀ _ hT0).symm)
      refine ⟨⟨_, R'.mul_mem hw (R'.mul_mem (isUnitIn_algebraMap R' hc0).2.2 hvU.2.2)⟩, ?_⟩
      show Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb (n • a₀ - a) * ((algebraMap kk K' c)⁻¹ * (ρ ⟨γ / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q, hb.2.1 hqU.1⟩)⁻¹) * ρ ⟨γ, hb.2.1 hγR⟩ = _
      rw [hsplit, hce, ← Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.laurentMonomial_nsmul, Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.laurentMonomial_sub]
      have h1 := hvU.2.1
      have h2 := (isUnitIn_algebraMap R' hc0).2.1
      have h3 := Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.laurentMonomial_ne_zero eb a
      field_simp
    · obtain ⟨x, hxM, hxe⟩ := hlift a₀ ha₀Q
      have hx0 : ρ x ≠ 0 := by
        rw [hxe]
        exact Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.laurentMonomial_ne_zero eb a₀
      have hM := hMR A L 𝔰 G Y ξ φ K' ρ h hρ R' hR'r R hb x (monomialsAtPoint_mono hA'R hxM) hx0
      have hγm : ρ ⟨γ, hb.2.1 hγR⟩ ∈ Desingularization.LogRegularModels.radical R' {ρ x} := by
        apply hM.2.2
        rw [← hres.π_eq R' hR', hπ]
        exact Submodule.subset_span rfl
      rw [hxe] at hγm
      obtain ⟨-, l, hl⟩ := hγm
      exact radical_singleton_subset_of_pow_mem_span hl
  refine ⟨⟨Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.LogCoordinates.ofRadicalEq C key⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, b, hbĀ, hbU, rfl⟩ := (aB.spec_iff.1 hR'A).2.2 y hy
    obtain ⟨a₁, ha₁, rfl⟩ := exists_mem_of_mem_imageSubalgebra hρ ha
    obtain ⟨b₁, hb₁, rfl⟩ := exists_mem_of_mem_imageSubalgebra hρ hbĀ
    have hU := isUnitIn_of_isUnitIn_residueMap hρ hRloc hb.2.1 hb.2.2 b₁ (hA'R hb₁) hbU
    refine ⟨a₁ * ⟨(b₁ : L.FormField)⁻¹, hb.2.1 hU.2.2⟩, R.mul_mem (hA'R ha₁) hU.2.2, ?_⟩
    rw [map_mul, div_eq_mul_inv]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (Subtype.ext (inv_mul_cancel₀ hU.2.1))
  · intro μ hμ
    obtain ⟨b, hbQ, hbU⟩ := ChartAxioms.monomialDivisorUnitTimesMonomial kk K' F'.π R' hPt (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.LogCoordinates.ofRadicalEq C key) μ hμ
    have hbQ' : b ∈ Q.map ψ := hCQ ▸ hbQ
    obtain ⟨a, haQ, rfl⟩ := hbQ'
    obtain ⟨x, hxM, hxe⟩ := hlift a haQ
    refine ⟨x, monomialsAtPoint_mono hA'R hxM, ?_⟩
    rw [hxe]
    have h1 : Desingularization.LogRegularModels.IsUnitIn R' (μ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (ψ a)) := hbU
    have h2 := hψu a
    have hq : μ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a = (μ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (ψ a)) / (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (ψ a)) := by
      have h3 := Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.laurentMonomial_ne_zero C.e (ψ a)
      have h4 := Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems.laurentMonomial_ne_zero eb a
      field_simp
    rw [hq]
    exact isUnitIn_div h1 h2

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
