import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherenceOfLiftIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem image_spanIn_subset_spanIn_image (ι : K →ₐ[k] K') {R₀ : Subalgebra k K} {R' : Subalgebra k K'} (h : ∀ x ∈ R₀, ι x ∈ R')
    (S : Set K) : ι '' spanIn R₀ S ⊆ spanIn R' (ι '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Submodule.span R₀ S at hx
  change ι x ∈ Submodule.span R' (ι '' S)
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have e : ι (a • y) = (⟨ι (a : K), h _ a.2⟩ : R') • ι y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem spanIn_subset_spanIn_of_le {R₀ R₁ : Subalgebra k K} (h : R₀ ≤ R₁) (S : Set K) : spanIn R₀ S ⊆ spanIn R₁ S := by
  have := image_spanIn_subset_spanIn_image (AlgHom.id k K) (R₀ := R₀) (R' := R₁) (fun x hx => h hx) S
  simpa using this

theorem spanIn_spanIn_of_le {R₀ R₁ : Subalgebra k K} (h : R₀ ≤ R₁) (S : Set K) :
    spanIn R₁ (spanIn R₀ S) = spanIn R₁ S := by
  apply le_antisymm
  · change Submodule.span R₁ (spanIn R₀ S) ≤ Submodule.span R₁ S
    rw [Submodule.span_le]
    exact spanIn_subset_spanIn_of_le h S
  · change Submodule.span R₁ S ≤ Submodule.span R₁ (spanIn R₀ S)
    apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span hx

theorem isLocalSubalgebra_comap (ι : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap ι) := by
  have aux : ∀ x : K, IsUnitIn R' (ι x) → IsUnitIn (R'.comap ι) x := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by rw [h0, map_zero]), ?_⟩
    change ι x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h3
  intro x hx
  rcases h (ι x) hx with h1 | h1
  · exact Or.inl (aux x h1)
  · exact Or.inr (aux (1 - x) (by rw [map_sub, map_one]; exact h1))

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem isCoherentIdeal_liftIdeal (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (J : IdealSheaf Λ KV) (hI : IsCoherentIdeal V J) : IsCoherentIdeal yy.tiltData.T.F.X (liftIdeal yy J) := by
  classical
  obtain ⟨-, -, -, hdom, -, -, -, -, -, -, -, hAAc, -, hXAA, -⟩ := yy.tiltData.clauses
  have hVvar : IsNormalVariety V := yy.FV_X ▸ yy.FV.var
  apply hIΛ.loc
  intro R hR
  obtain ⟨R₀, hR₀, hsub, hnon⟩ := hdom R hR
  rw [yy.FV_X] at hR₀
  obtain ⟨A₀, hA₀c, hR₀A, hA₀V⟩ := hVar.pt hVvar hR₀
  obtain ⟨S₀, -, hS₀A, ⟨f₀, hf₀S, hf₀⟩, hJS⟩ := hI A₀ hA₀c hA₀V
  obtain ⟨G, hG⟩ := hA₀c.1
  have hRs : R ∈ spec yy.tiltData.AA := hXAA ▸ hR
  have hlo := (hB.spec_iff.1 hRs).2
  have hden : ∀ g ∈ G, ∃ b, b ∈ yy.tiltData.AA ∧ IsUnitIn R b ∧ b * yy.tiltData.ι g ∈ yy.tiltData.AA := by
    intro g hg
    have hgA : g ∈ A₀ := hG ▸ Algebra.subset_adjoin hg
    obtain ⟨a, ha, b, hb, hbU, he⟩ := hlo.2 _ (hsub g ((hB.spec_iff.1 hR₀A).2.1 hgA))
    refine ⟨b, hb, hbU, ?_⟩
    rw [he, mul_div_cancel₀ _ hbU.2.1]
    exact ha
  choose! d hdA hdU hdm using hden
  set f := ∏ g ∈ G, d g with hfdef
  have hfA : f ∈ yy.tiltData.AA := Subalgebra.prod_mem _ fun g hg => hdA g hg
  have hfU : IsUnitIn R f := by
    refine ⟨Subalgebra.prod_mem _ fun g hg => (hdU g hg).1,
      Finset.prod_ne_zero_iff.2 fun g hg => (hdU g hg).2.1, ?_⟩
    rw [hfdef, ← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun g hg => (hdU g hg).2.2
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAc, hspecA⟩ := hB.away_chart hAAc hfA hf0
  have hRA : R ∈ spec (away yy.tiltData.AA f) := by
    rw [hspecA]
    exact ⟨hRs, hfU⟩
  have hGA : ∀ g ∈ G, yy.tiltData.ι g ∈ away yy.tiltData.AA f := by
    intro g hg
    rw [hB.mem_away hfA hf0]
    refine ⟨1, ?_⟩
    rw [pow_one, hfdef, ← Finset.mul_prod_erase G d hg, mul_comm (d g), mul_assoc]
    exact Subalgebra.mul_mem _
      (Subalgebra.prod_mem _ fun g' hg' => hdA g' (Finset.mem_of_mem_erase hg')) (hdm g hg)
  have hA₀A : ∀ x ∈ A₀, yy.tiltData.ι x ∈ away yy.tiltData.AA f := by
    intro x hx
    have hle : (A₀.map yy.tiltData.ι) ≤ away yy.tiltData.AA f := by
      rw [← hG, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨g, hg, rfl⟩
      exact hGA g hg
    exact hle ⟨x, hx, rfl⟩
  refine ⟨away yy.tiltData.AA f, yy.tiltData.ι '' S₀, hAc, hRA, ⟨?_, ?_⟩, yy.tiltData.ι f₀, ⟨f₀, hf₀S, rfl⟩,
    (map_ne_zero yy.tiltData.ι).2 hf₀⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hA₀A s (hS₀A hs)
  · intro R' hR'
    have hR'l := hB.spec_iff.1 hR'
    have hA₀R' : A₀ ≤ R'.comap yy.tiltData.ι := fun x hx => hR'l.2.1 (hA₀A x hx)
    have hloc' : IsLocalSubalgebra (R'.comap yy.tiltData.ι) := isLocalSubalgebra_comap yy.tiltData.ι hR'l.1
    obtain ⟨R'', ⟨hR''A₀, hdR''⟩, -⟩ := hB.centre hloc' hA₀R'
    have hpull := hIΛ.pull_at (J := J) hVvar (hA₀V hR''A₀) hloc' hdR''
    change spanIn R' (yy.tiltData.ι '' pullback V J (R'.comap yy.tiltData.ι) : Set yy.tiltData.Kh) = _
    rw [hpull, hJS R'' hR''A₀, spanIn_spanIn_of_le hdR''.1]
    apply le_antisymm
    · change Submodule.span R' (yy.tiltData.ι '' spanIn (R'.comap yy.tiltData.ι) S₀) ≤
        Submodule.span R' (yy.tiltData.ι '' S₀)
      rw [Submodule.span_le]
      exact image_spanIn_subset_spanIn_image yy.tiltData.ι (fun x hx => hx) S₀
    · change Submodule.span R' (yy.tiltData.ι '' S₀) ≤
        Submodule.span R' (yy.tiltData.ι '' spanIn (R'.comap yy.tiltData.ι) S₀)
      apply Submodule.span_mono
      exact Set.image_mono (fun x hx => Submodule.subset_span hx)

end
end LiftedIdealNormBounds

namespace TiltIdealCorrespondence

theorem liftIdealIsCoherent_of_chartAxioms (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) : LiftIdealIsCoherent p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om _hstd yy J hJ _hC
  exact LiftedIdealNormBounds.isCoherentIdeal_liftIdeal hB hVar hIΛ yy J hJ

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
