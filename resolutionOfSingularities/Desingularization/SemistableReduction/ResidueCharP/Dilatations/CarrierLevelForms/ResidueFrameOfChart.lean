import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFrame
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalResolutionFromStability
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem radical_singleton_eq_of_inv_mem {K' : Type u} [Field K'] [Algebra kk K'] {R' : Subalgebra kk K'} {m : K'} (hm : m ∈ R') (hm0 : m ≠ 0) (hmi : m⁻¹ ∈ R') :
    Desingularization.LogRegularModels.radical R' {m} = (R' : Set K') := by
  ext f
  constructor
  · exact fun h => h.1
  · intro hf
    refine ⟨hf, 1, ?_⟩
    rw [pow_one]
    have : (⟨f * m⁻¹, R'.mul_mem hf hmi⟩ : R') • m ∈ Submodule.span R' {m} := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    show f ∈ Submodule.span R' {m}
    simpa [Subalgebra.smul_def, mul_assoc, inv_mul_cancel₀ hm0] using this

theorem goodUnitBoundaryOffLocus_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hRC : ResidueChartSpec g) (hE : ResidueChartIsEtaleLogChart g) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation)
    (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) : GoodUnitBoundaryOffLocus g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hρ R' hR' R hb h1
  have hBk := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk
  have hBL' := hBL L.toDiscreteSubfieldOver
  obtain ⟨hRC1, -⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  obtain ⟨hRG, hcut⟩ := h.mem_good_and_cut_of_one_mem_boundary R hb.1 hb.2.1 h1
  obtain ⟨A', ⟨r, s, m, t, e, z, hlg⟩, hRA', hA'G⟩ := h.gok.lg R hRG
  have hA'R : A' ≤ R := (hBL'.spec_iff.1 hRA').2.1
  have hξA' : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' :=
    (hVL L.toDiscreteSubfieldOver).chart_mem h.ok.var (hA'G.trans h.gok.op.1) (h.gok.op.1 h.memG) (hA'R.trans hb.2.1)
  obtain ⟨r', eb, Q, W, a₀, hLC, hQ, -⟩ := hE A.K L A' r s m t e z hlg ξ hξA' h.str K' ρ hρ
  have hlocR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := (hBL'.spec_iff.1 hRA').1
  have hRimloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (imageSubalgebra ρ R) := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hb.2.1 hz
    rcases hlocR _ hf with hu | hu
    · left
      refine ⟨hz, fun h0 => ?_, ?_⟩
      · have := (hρ.ker f).1 h0
        exact this.2 ⟨f.2, hu.2.1, hb.2.1 hu.2.2⟩
      · have hfi : ρ ⟨(f : L.FormField)⁻¹, hb.2.1 hu.2.2⟩ * ρ f = 1 := by
          rw [← map_mul]
          have : (⟨(f : L.FormField)⁻¹, hb.2.1 hu.2.2⟩ : ξ) * f = 1 := Subtype.ext (inv_mul_cancel₀ hu.2.1)
          rw [this, map_one]
        rw [← eq_inv_of_mul_eq_one_left hfi]
        exact mem_imageSubalgebra _ hu.2.2
    · right
      have hx : ((1 - f : ξ) : L.FormField) = 1 - (f : L.FormField) := by push_cast; ring
      have hu' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R ((1 - f : ξ) : L.FormField) := by rw [hx]; exact hu
      have hz' : 1 - ρ f = ρ (1 - f) := by rw [RingHom.map_sub, map_one]
      rw [hz']
      refine ⟨mem_imageSubalgebra _ (by rw [hx]; exact hu.1), fun h0 => ((hρ.ker _).1 h0).2 ⟨(1 - f).2, hu'.2.1, hb.2.1 hu'.2.2⟩, ?_⟩
      have hfi : ρ ⟨((1 - f : ξ) : L.FormField)⁻¹, hb.2.1 hu'.2.2⟩ * ρ (1 - f) = 1 := by
        rw [← map_mul]
        have : (⟨((1 - f : ξ) : L.FormField)⁻¹, hb.2.1 hu'.2.2⟩ : ξ) * (1 - f) = 1 := Subtype.ext (inv_mul_cancel₀ hu'.2.1)
        rw [this, map_one]
      rw [← eq_inv_of_mul_eq_one_left hfi]
      exact mem_imageSubalgebra _ hu'.2.2
  have hRimA' : imageSubalgebra ρ R ∈ Desingularization.LogRegularModels.spec (imageSubalgebra ρ A') := by
    refine hBk.spec_iff.2 ⟨hRimloc, imageSubalgebra_mono hA'R, fun z hz => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hb.2.1 hz
    obtain ⟨a, ha, b, hbA, hbu, he⟩ := (hBL'.spec_iff.1 hRA').2.2 f hf
    have hb0 : ρ ⟨b, hb.2.1 (hA'R hbA)⟩ ≠ 0 := fun h0 => ((hρ.ker _).1 h0).2 ⟨hb.2.1 (hA'R hbA), hbu.2.1, hb.2.1 hbu.2.2⟩
    refine ⟨ρ ⟨a, hb.2.1 (hA'R ha)⟩, mem_imageSubalgebra _ ha, ρ ⟨b, hb.2.1 (hA'R hbA)⟩, mem_imageSubalgebra _ hbA, ⟨mem_imageSubalgebra _ (hA'R hbA), hb0, ?_⟩, ?_⟩
    · have hfi : ρ ⟨b⁻¹, hb.2.1 hbu.2.2⟩ * ρ ⟨b, hb.2.1 (hA'R hbA)⟩ = 1 := by
        rw [← map_mul]
        have : (⟨b⁻¹, hb.2.1 hbu.2.2⟩ : ξ) * ⟨b, hb.2.1 (hA'R hbA)⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hbu.2.1)
        rw [this, map_one]
      rw [← eq_inv_of_mul_eq_one_left hfi]
      exact mem_imageSubalgebra _ hbu.2.2
    · rw [eq_div_iff hb0, ← map_mul]
      congr 1
      apply Subtype.ext
      show (f : L.FormField) * b = a
      rw [he, div_mul_cancel₀ _ hbu.2.1]
  have hnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (imageSubalgebra ρ R) := (hBk.pt ⟨_, hLC.1, hRimA'⟩).2.1
  have hloc' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := isLocal_of_mem_residueSpace hBk hR'
  obtain ⟨R₁, hb1, hs1⟩ := id hR'
  have e1 : R₁ = R := hRC1 R' R₁ R hloc' hb1 hb
  subst e1
  have hnle : Desingularization.LogRegularModels.normalization (imageSubalgebra ρ R₁) ≤ imageSubalgebra ρ R₁ := Algebra.adjoin_le fun x hx => hnorm x hx
  have hn : Desingularization.LogRegularModels.normalization (imageSubalgebra ρ R₁) = imageSubalgebra ρ R₁ := le_antisymm hnle residueImage_le_normalize
  rw [hn] at hs1
  have hR'eq : R' = imageSubalgebra ρ R₁ :=
    (hBk.centre hloc' hb.2.2.1).unique ⟨hs1, le_rfl, subset_rfl⟩ ⟨hBk.self hRimloc, hb.2.2⟩
  obtain ⟨x, hxA', hxe⟩ := hQ a₀ hLC.2.2.2.2.2.2.1
  have hxR : (x : L.FormField) ∈ monomialsAtPoint L R₁ := by
    obtain ⟨hpA, n, hn⟩ := hxA'.2.2 (show L.uniformizerForm ∈ L.uniformizerIdeal A' from Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨hA'R hxA'.1, hxA'.2.1, fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    change (c : L.FormField) * L.uniformizerForm = w at hc
    change (d : L.FormField) * x = L.uniformizerForm ^ n at hd
    refine ⟨hc ▸ R₁.mul_mem c.2 (hA'R hpA), n, Submodule.mem_span_singleton.2 ⟨c ^ n * ⟨d, hA'R d.2⟩, ?_⟩⟩
    rw [← hc]
    change ((c : L.FormField) ^ n * d) * x = ((c : L.FormField) * L.uniformizerForm) ^ n
    rw [mul_pow, ← hd]
    ring
  have hm0 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀ ≠ 0 := Units.ne_zero _
  have hxu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ (x : L.FormField) := by
    by_contra hn
    exact hm0 (hxe ▸ (hρ.ker x).2 (hcut _ hxR hn))
  have hmR' : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀ ∈ imageSubalgebra ρ R₁ := by rw [← hxe]; exact imageSubalgebra_mono hA'R (mem_imageSubalgebra _ hxA'.1)
  have hmR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀ ∈ R' := hR'eq ▸ hmR'
  have hmi' : (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀)⁻¹ ∈ imageSubalgebra ρ R₁ := by
    have hfi : ρ ⟨(x : L.FormField)⁻¹, hb.2.1 hxu.2.2⟩ * ρ x = 1 := by
      rw [← map_mul]
      have : (⟨(x : L.FormField)⁻¹, hb.2.1 hxu.2.2⟩ : ξ) * x = 1 := Subtype.ext (inv_mul_cancel₀ hxu.2.1)
      rw [this, map_one]
    rw [← hxe, ← eq_inv_of_mul_eq_one_left hfi]
    exact mem_imageSubalgebra _ hxu.2.2
  have hmi : (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀)⁻¹ ∈ R' := hR'eq ▸ hmi'
  obtain ⟨C, -⟩ := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.logChartPointHasLogCoord kk K' (fun _ => {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀}) (imageSubalgebra ρ A') r' 0 s eb Q Fin.elim0 W a₀ hLC R'
    (hR'eq ▸ hRimA')
  obtain ⟨b₀, hb₀, hb₁, hr⟩ := C.bdry
  refine ⟨{ C with bdry := ⟨b₀, hb₀, hb₁, ?_⟩ }⟩
  rw [radical_eq_of_one_mem (Set.mem_singleton (1 : K'))]
  rw [radical_singleton_eq_of_inv_mem hmR hm0 hmi] at hr
  exact hr

end Desingularization.SemistableReduction.LevelIdeals
