import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MatchedCoordinateEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.UnmatchedCoordinateEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalizedBaseSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryTowers
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchedLogCoordinatesEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.UnmatchedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductBaseSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

theorem existsAdaptedProductChart_of_locallyTrivial (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.LocallyTrivialOverEveryChartOfHomogeneous Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension (p := p) Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsAdaptedProductChart (p := p) Λ t := by
  intro K K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι X₃ hT hι hX₃ R hR hRb zc R₀
    hzc hR₀ hRR₀ hRN
  obtain ⟨-, ⟨-, hX1, hon1, hlt1, hp1, hpi1, hgr1, -⟩,
    ⟨-, -, hon2, -, -, -, -, -, -, -, hgr2, -, -, -, hprod⟩,
    ⟨-, -, hon3, hlt3, hp3, hpi3, hgr3, -, -⟩⟩ := hT
  have hX₃' : X₃ = algebraMapFamily K₃ (fun i => (X i : K₂)) := funext hX₃
  subst hX₃'
  obtain ⟨R₂, hR₂, hd₂⟩ := hon3.1 R hR
  obtain ⟨R₁, hR₁, hd₁⟩ := hon2.1 R₂ hR₂
  obtain ⟨R₀', hR₀', hd₀⟩ := hon1.1 R₁ hR₁
  have e0 : R₀' = R₀ := by
    have hloc : IsLocalSubalgebra (R.comap ι) := SurjectiveOverWithBoundaryPullback.isLocalSubalgebra_comap ι (LaurentChartExtendedIdeal.isLocalSubalgebra_of_mem F₃.var hR)
    have hA : Dominates (R.comap ι) R₀ := (SurjectiveOverWithBoundaryPullback.dominates_comap_iff ι).2 ⟨hRR₀, hRN⟩
    have hιeq : ι = ((IsScalarTower.toAlgHom Λ K₂ K₃).comp (IsScalarTower.toAlgHom Λ K₁ K₂)).comp
        (IsScalarTower.toAlgHom Λ K K₁) := by
      ext x; simp [hι]
    have hB : Dominates (R.comap ι) R₀' := by
      rw [hιeq]; exact SurjectiveOverWithBoundaryPullback.dominates_comap_comp (SurjectiveOverWithBoundaryPullback.dominates_comap_comp hd₂ hd₁) hd₀
    exact LaurentChartExtendedIdeal.eq_of_dominates F.var hR₀' (zc.sub hR₀) hloc hB hA
  subst e0
  obtain ⟨h, lh, e₁, e₂, f, hhA, hhl, hh0, -, hfi, hfg, hR₁p, hspec1⟩ :=
    hL K K₁ jj jj F.G F₁.G F.X F₁.X F.var F₁.var hlt1 R₁ hR₁ zc.A R₀' zc.chart hzc.1 zc.sub hR₀ hd₀
  have hsub1 : ∀ R' ∈ spec (awayMixedLaurentExtension zc.A h f), R' ∈ F₁.X := fun R' hR' => (hspec1 ▸ hR').1
  obtain ⟨zc₁, hzc₁, hA₁eq, σ₁, Φ₁, h1t, h1c, h1z, h1m, hσ₁x, -⟩ :=
    hZ K K₁ jj F F₁ zc h lh e₁ e₂ f hzc hhA hhl hh0 hfi hfg hp1 hgr1 hsub1 (fun R' hR' => hpi1 R' (hsub1 R' hR'))
  have hR₁z : R₁ ∈ spec zc₁.A := hA₁eq ▸ hR₁p
  have hR₂b : (1 : K₂) ∉ pullback F₂.X F₂.π R₂ := by
    intro h1; apply hRb; rw [hpi3 R hR]
    exact Submodule.subset_span ⟨1, ⟨R₂, hR₂, hd₂, h1⟩, map_one _⟩
  obtain ⟨a, -, zc₂, ha, -, ha0, -, hR₂z, hzc₂, -, hTO⟩ := hprod R₂ hR₂ hR₂b zc₁ R₁ hzc₁ hR₁z hd₁
  obtain ⟨hle₁, -, I, J₁, μ₁, lam, hJ₁, hun, hlam, hind₂, hA₂, -, σ₂, Φ₂, h2X, h2t, h2l, h2m, h2x, h2α⟩ := hTO
  obtain ⟨h₂, l₂, e₃, e₄, z, hh₂A, hh₂l, hh₂0, -, hzi, hzg, hRp, hspec3⟩ :=
    hL K₂ K₃ (jj + r) (jj + r) F₂.G F₃.G F₂.X F₃.X F₂.var F₃.var hlt3 R hR zc₂.A R₂ zc₂.chart hzc₂.1 zc₂.sub hR₂z hd₂
  have hsub3 : ∀ R' ∈ spec (awayMixedLaurentExtension zc₂.A h₂ z), R' ∈ F₃.X := fun R' hR' => (hspec3 ▸ hR').1
  obtain ⟨zh, hzh, hA₃, σ₃, Φ₃, h3t, h3c, h3z, h3m, h3x, h3α⟩ :=
    hZ K₂ K₃ (jj + r) F₂ F₃ zc₂ h₂ l₂ e₃ e₄ z hzc₂ hh₂A hh₂l hh₂0 hzi hzg hp3 hgr3 hsub3
      (fun R' hR' => hpi3 R' (hsub3 R' hR'))
  have hlam0 : ∀ i ∈ I, lam i ≠ 0 := fun i hi => by simpa [hi] using hind₂.ne_zero i
  have hX0 : ∀ i ∉ I, (X i : K₂) ≠ 0 := fun i hi => by simpa [hi] using hind₂.ne_zero i
  have hA₁le : A₁ ≤ zc₁.A := ProductStructureOfCharts.le_of_spec_subset (hX1 ▸ zc₁.sub)
  have m₁ : ∀ x ∈ zc.A, algebraMap K K₁ x ∈ zc₁.A := fun x hx =>
    hA₁eq ▸ algebraMap_mem_awayMixedLaurentExtension f (HomogeneousOutside.le_adjoinInverse _ _ hx)
  have m₂ : ∀ x ∈ zc₁.A, algebraMap K₁ K₂ x ∈ zc₂.A := fun x hx => by
    rw [hA₂]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hle₁ hx, rfl⟩))
  have m₃ : ∀ x ∈ zc₂.A, algebraMap K₂ K₃ x ∈ zh.A := fun x hx => algebraMap_mem_of_mem hA₃ hx
  obtain ⟨σ, Φ, hσX, hσt, hσl, hσφ, hσm, hσx, hσα⟩ := exists_composite_coordEquiv_and_ringHom (X := fun i => (X i : K₂)) hι m₁ m₂ m₃ Φ₁ Φ₂ Φ₃
    h1t h1z h1m hσ₁x hJ₁ h2X h2t h2l h2m h2x h2α h3t h3c h3z h3m h3x h3α
  refine ⟨zh, hA₃ ▸ hRp, hzh, ⟨hzh, exists_embedding_logCoords_eq_of_equiv σ _ hσX hσx hσα⟩, ?_⟩
  obtain ⟨μ, hμ⟩ := exists_equiv_matchedCoords_of_lam hι h1c hσ₁x hJ₁ hzc hgr1 hgr3 hlam hlam0
  obtain ⟨B₀, hB₀, h₀, hh₀B, hh₀0, hzhA⟩ := exists_localizedBaseSubalgebra_adjoin_inv_eq hι hA₁eq hhA hh0 (fun i => hfi.ne_zero i) hA₁le ha ha0 hle₁
    hA₂ hA₃ hh₂A hh₂0 (fun i => hzi.ne_zero i)
  refine ⟨I, matchedCoords J₁ σ₁, μ, e₁ + e₂ + (e₃ + e₄), algebraMapFamily K₃ lam, fiberCoords K₂ f z, h₀, matchedCoords_subset_logCoords hσ₁x hJ₁, ?_, ?_, ?_, ?_,
    eq_zero_of_eval₂_eq_zero hι hfi hind₂ hzi, ⟨σ, Φ, hσX, hσt, hσl, hσφ, hσm, hσx, hσα⟩, ⟨B₀, hB₀, hh₀B, hh₀0, hzhA⟩⟩
  · intro l hl hlJ
    have hl₁x : σ₁.symm (Sum.inl l) ∈ zc₁.C.xs := (hσ₁x _).2 ⟨l, by simp, hl⟩
    have hl₁J : σ₁.symm (Sum.inl l) ∉ J₁ := fun h' => hlJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    obtain ⟨hn0, hinv⟩ := hun _ hl₁x hl₁J
    have hco : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (σ₁.symm (Sum.inl l)) = algebraMap K K₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l) :=
      h1c _ l (by simp) hl
    have hιl : ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l) =
        algebraMap K₂ K₃ (algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (σ₁.symm (Sum.inl l)))) := by
      rw [hι, hco]
    rw [hιl]
    refine ⟨(map_ne_zero _).2 ((map_ne_zero _).2 hn0), ?_⟩
    rw [← map_inv₀, ← map_inv₀]; exact algebraMap_algebraMap_mem_of_mem_adjoinInverse hA₂ hA₃ hinv
  · intro i hi
    obtain ⟨hμ1, hμ2⟩ := hμ i hi
    have hlamA : lam i ∈ zc₂.A := hA₂ ▸ Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inl rfl⟩))
    have hlamiA : (lam i)⁻¹ ∈ zc₂.A := hA₂ ▸ Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩))
    refine ⟨algebraMap_mem_of_mem hA₃ hlamA, (map_ne_zero _).2 (hlam0 i hi), ?_, hμ1, hμ2⟩
    show (algebraMap K₂ K₃ (lam i))⁻¹ ∈ zh.A
    rw [← map_inv₀]; exact algebraMap_mem_of_mem hA₃ hlamiA
  · intro i hi
    have hXA : (X i : K₂) ∈ zc₂.A := hA₂ ▸ Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inl rfl⟩)
    have hXiA : (X i : K₂)⁻¹ ∈ zc₂.A := hA₂ ▸ Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inr rfl⟩)
    refine ⟨algebraMap_mem_of_mem hA₃ hXA, (map_ne_zero _).2 (hX0 i hi), ?_⟩
    show (algebraMap K₂ K₃ (X i : K₂))⁻¹ ∈ zh.A
    rw [← map_inv₀]; exact algebraMap_mem_of_mem hA₃ hXiA
  · intro k
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates.fiberCoords_mem_subalgebra hA₁eq hle₁ hA₂ hA₃ k, ?_⟩
    simp only [fiberCoords]
    rcases finSumFinEquiv.symm k with c | c
    · obtain ⟨g, hg⟩ := hfg c; exact ⟨_, hgr3 _ _ (hgr2 _ _ hg)⟩
    · exact hzg c

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
