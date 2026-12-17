import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MatchedCoordinates
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchedLogCoordinatesEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}
  {zc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₂.X F₂.π) F₂.X}
  {zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

theorem matchedCoords_subset_logCoords (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs) :
    matchedCoords J₁ σ₁ ⊆ zc.C.xs := by
  intro l hl
  have h1 : σ₁.symm (Sum.inl l) ∈ J₁ := (Finset.mem_filter.1 hl).2
  obtain ⟨l', he, hl'⟩ := (hσ₁x _).1 (hJ₁ h1)
  rw [Equiv.apply_symm_apply] at he
  cases he
  exact hl'

noncomputable def matchedCoordEquiv (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs) :
    {l // l ∈ matchedCoords J₁ σ₁} ≃ {l // l ∈ J₁} :=
  Equiv.ofBijective (fun l => ⟨σ₁.symm (Sum.inl l.1), (Finset.mem_filter.1 l.2).2⟩) (by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at hab
      exact Subtype.ext hab
    · rintro ⟨l₁, hl₁⟩
      obtain ⟨l', he, -⟩ := (hσ₁x _).1 (hJ₁ hl₁)
      have hs : σ₁.symm (Sum.inl l') = l₁ := by rw [← he, Equiv.symm_apply_apply]
      refine ⟨⟨l', Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hs]; exact hl₁⟩⟩, ?_⟩
      exact Subtype.ext hs)

theorem matchedCoordEquiv_apply (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs)
    (l : {l // l ∈ matchedCoords J₁ σ₁}) : ((matchedCoordEquiv hσ₁x hJ₁ l : {l // l ∈ J₁}) : Fin zc₁.n) = σ₁.symm (Sum.inl l.1) := rfl

theorem exists_equiv_matchedCoords_of_lam (hι : ∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)))
    (hσ₁c : ∀ l l', σ₁ l = Sum.inl l' → l' ∈ zc.C.xs → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l = algebraMap K K₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l'))
    (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs)
    (hzcH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsHomogeneousZariskiChart F zc) (hg₀₁ : ∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → algebraMap K K₁ x ∈ F₁.G.pc l)
    (hg₂₃ : ∀ (l : Fin (jj + r) → ℤ) (x : K₂), x ∈ F₂.G.pc l → algebraMap K₂ K₃ x ∈ F₃.G.pc l)
    (hlam : ∀ i (hi : i ∈ I), lam i * algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ₁ ⟨i, hi⟩).1) = X i ∧
      zc₁.C.α (μ₁ ⟨i, hi⟩).1 = α i ∧
      ∃ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ₁ ⟨i, hi⟩).1 ∈ F₁.G.pc l ∧ lam i ∈ F₂.G.pc (torusWeight jj r i - extendWeight jj r l))
    (hlam0 : ∀ i ∈ I, lam i ≠ 0) :
    ∃ μ : {i // i ∈ I} ≃ {l // l ∈ matchedCoords J₁ σ₁}, ∀ i (hi : i ∈ I),
      ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (μ ⟨i, hi⟩).1) = algebraMapFamily K₃ X i / algebraMapFamily K₃ lam i ∧
      ∃ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc (μ ⟨i, hi⟩).1 ∈ F.G.pc l ∧ algebraMapFamily K₃ lam i ∈ F₃.G.pc (torusWeight jj r i - extendWeight jj r l) := by
  refine ⟨μ₁.trans (matchedCoordEquiv hσ₁x hJ₁).symm, fun i hi => ?_⟩
  set l := (μ₁.trans (matchedCoordEquiv hσ₁x hJ₁).symm ⟨i, hi⟩) with hl
  have hμ : (μ₁ ⟨i, hi⟩ : Fin zc₁.n) = σ₁.symm (Sum.inl l.1) := by
    rw [← matchedCoordEquiv_apply hσ₁x hJ₁ l, hl]
    simp
  have hlx : l.1 ∈ zc.C.xs := matchedCoords_subset_logCoords hσ₁x hJ₁ l.2
  have hco : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ₁ ⟨i, hi⟩).1 = algebraMap K K₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l.1) :=
    hσ₁c _ _ (by rw [hμ, Equiv.apply_symm_apply]) hlx
  obtain ⟨h1, -, l', hl1, hl2⟩ := hlam i hi
  rw [hco] at h1 hl1
  refine ⟨?_, ?_⟩
  · rw [hι]
    simp only [algebraMapFamily]
    rw [← h1, map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 (hlam0 i hi))]
  · obtain ⟨-, 𝒢, hwt, -⟩ := hzcH
    have hw : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l.1 ∈ F.G.pc (𝒢.wt l.1) := hwt _ hlx
    by_cases h0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc l.1 = 0
    · exact ⟨l', by rw [h0]; exact zero_mem _, hg₂₃ _ _ hl2⟩
    · have he : 𝒢.wt l.1 = l' := eq_of_mem_piece_of_ne_zero F₁.G (by simpa using h0) (hg₀₁ _ _ hw) hl1
      exact ⟨l', he ▸ hw, hg₂₃ _ _ hl2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MatchedCoordinates
