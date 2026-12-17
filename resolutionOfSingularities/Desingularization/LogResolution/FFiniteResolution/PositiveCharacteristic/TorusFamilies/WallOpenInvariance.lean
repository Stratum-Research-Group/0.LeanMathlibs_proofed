import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogeneousElements
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k]

lemma exists_generator_in_set_of_pullbackIdeal_eq_spanIn (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {D : Subalgebra k K} (hDX : spec D ⊆ X) {J : IdealSheaf k K}
    {S : Set K} (hJ : ∀ R ∈ spec D, J R = spanIn R S) {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R')
    (hD : D ≤ R'.comap i) {f' : K'} (hf' : f' ≠ 0) (h : pullbackIdeal i X J R' = spanIn R' {f'}) :
    ∃ s ∈ S, i s ≠ 0 ∧ (∀ x ∈ S, i x / i s ∈ R') ∧ IsUnitIn R' (i s / f') := by
  rw [pullbackIdeal_eq_spanIn_image hB hV i hX hDX hJ hl hD] at h
  obtain ⟨t, ⟨s, hs, rfl⟩, ht0, hts⟩ := hB.gen_of_princ hl hf' h
  refine ⟨s, hs, ht0, fun x hx => div_mem_of_mem_spanIn_singleton ht0 ?_, isUnitIn_div_of_spanIn_eq ht0 hf' (hts.symm.trans h)⟩
  rw [← hts]
  exact Submodule.subset_span ⟨x, hx, rfl⟩
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_invariant_isAffineChart_subset_wall (hB : SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hΞ : B.IsStable Ξ)
    {R' : Subalgebra k B.K} (hR' : R' ∈ wall A B i μ M a b Ξ) :
    ∃ E : Subalgebra k B.K, GlobalPresentations.IsAffineChart E ∧ B.F.G.IsGradedSubalgebra E ∧ R' ∈ spec E ∧ spec E ⊆ wall A B i μ M a b Ξ := by
  obtain ⟨hnbl, f', g', hfa, hgb, hu'⟩ := hR'
  have hAX : IsNormalSeparatedVariety A.space := A.F.var
  have hBX : IsNormalSeparatedVariety B.space := B.F.var
  have hf'0 : f' ≠ 0 := by intro h0; apply hu'.2.1; rw [h0, div_zero]
  have hg'0 : g' ≠ 0 := by intro h0; apply hu'.2.1; rw [h0, mul_zero, zero_div]
  obtain ⟨E0, hE0c, hE0i, hR'E0, hE0sub⟩ :=
    (hN.var hBX hΞ.1.1).2.2.2 B.F.G B.F.inv hΞ.1.2.1 R' hnbl
  have hl : BirationalSubalgebras.IsLocalSubalgebra R' := (hB.spec_iff.mp hR'E0).1
  obtain ⟨f0, -, ⟨R, hRX, hdR, -⟩, -, -⟩ := exists_generator_of_pullbackIdeal_eq_spanIn_singleton hB hl hf'0 hfa
  obtain ⟨D, hDc, hDi, hRD, hDX⟩ := A.F.inv R hRX
  have hDR' : D ≤ R'.comap i := fun x hx => (dominates_comap_of_dominates_map i hdR).1 ((hB.spec_iff.mp hRD).2.1 hx)
  obtain ⟨Sa, hSaf, ⟨-, hSa⟩, hSah, -, -⟩ := hI.inv_fin ha.1.1 ha.1.2.1 hDc hDi hDX
  obtain ⟨Sb, hSbf, ⟨-, hSb⟩, hSbh, -, -⟩ := hI.inv_fin hb.1.1 hb.1.2.1 hDc hDi hDX
  obtain ⟨Gs, hGsf, hGsh, hDeq⟩ := hG.gens hDi hDc.1
  obtain ⟨sa, hsa, hsa0, hsaq, hua⟩ := exists_generator_in_set_of_pullbackIdeal_eq_spanIn hB hV i hAX hDX hSa hl hDR' hf'0 hfa
  obtain ⟨sb, hsb, hsb0, hsbq, hub⟩ := exists_generator_in_set_of_pullbackIdeal_eq_spanIn hB hV i hAX hDX hSb hl hDR' hg'0 hgb
  set u := μ ^ M * i sb / i sa with hu
  have hU : IsUnitIn R' u := by
    have : u = (μ ^ M * g' / f') * (i sb / g') * (i sa / f')⁻¹ := by
      rw [hu]; field_simp
    rw [this]
    exact isUnitIn_mul (isUnitIn_mul hu' hub) (isUnitIn_inv hua)
  let T : Set B.K := i '' Gs ∪ (fun x => i x / i sa) '' Sa ∪ (fun x => i x / i sb) '' Sb ∪ {u, u⁻¹}
  have hTf : T.Finite :=
    (((hGsf.image _).union (hSaf.image _)).union (hSbf.image _)).union ((Set.finite_singleton _).insert _)
  have hGsD : ∀ x ∈ Gs, x ∈ D := fun x hx => by rw [hDeq]; exact Algebra.subset_adjoin hx
  have hTR : T ⊆ R' := by
    rintro x (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hDR' (hGsD y hy)
    · exact hsaq y hy
    · exact hsbq y hy
    · rcases hx with rfl | rfl
      · exact hU.1
      · exact hU.2.2
  have hAh : ∀ x, BirationalSubalgebras.IsHomogeneous A.F.G x → BirationalSubalgebras.IsHomogeneous B.F.G (i x) := fun x hx => isHomogeneous_apply_of_isCubeOneVariable hc hx
  have hsah := hAh sa (hSah sa hsa)
  have hsbh := hAh sb (hSbh sb hsb)
  have huh : BirationalSubalgebras.IsHomogeneous B.F.G u := isHomogeneous_div _ (isHomogeneous_mul _ (isHomogeneous_pow _ (isHomogeneous_variable_of_isCubeOneVariable hc) M) hsbh) hsah
  have hTh : ∀ x ∈ T, BirationalSubalgebras.IsHomogeneous B.F.G x := by
    rintro x (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hAh y (hGsh y hy)
    · exact isHomogeneous_div _ (hAh y (hSah y hy)) hsah
    · exact isHomogeneous_div _ (hAh y (hSbh y hy)) hsbh
    · rcases hx with rfl | rfl
      · exact huh
      · exact isHomogeneous_inv _ huh
  have hBi : B.F.G.IsGradedSubalgebra (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T)) :=
    hG.adjoin (isGradedSubalgebra_bot _) hTh
  have hBeq : Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T) = Algebra.adjoin k T := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k B.K) ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  have hBfg : (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T)).FG := by
    rw [hBeq]
    exact ⟨hTf.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hBle : Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ T) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k B.K) ≤ R') hx) hTR)
  obtain ⟨h, hhE, hhh, hhU, hBa⟩ := hG.spread hE0i hBi hBfg hR'E0 hBle
  have hTa : T ⊆ localizationAway E0 h := fun x hx => hBa (Algebra.subset_adjoin (Set.mem_union_right _ hx))
  obtain ⟨hac, hspec⟩ := hB.away_chart hE0c hhE hhU.2.1
  refine ⟨localizationAway E0 h, hac,
    hG.adjoin hE0i (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact isHomogeneous_inv _ hhh),
    by rw [hspec]; exact ⟨hR'E0, hhU⟩, ?_⟩
  intro R'' hR''
  have hR''a : localizationAway E0 h ≤ R'' := (hB.spec_iff.mp hR'').2.1
  rw [hspec] at hR''
  obtain ⟨hR''E0, -⟩ := hR''
  have hl'' : BirationalSubalgebras.IsLocalSubalgebra R'' := (hB.spec_iff.mp hR''E0).1
  have hT'' : ∀ x ∈ T, x ∈ R'' := fun x hx => hR''a (hTa hx)
  have hD'' : D ≤ R''.comap i := by
    rw [hDeq]
    exact Algebra.adjoin_le
      (fun x hx => show i x ∈ R'' from hT'' _ (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  refine ⟨hE0sub hR''E0, i sa, i sb, ?_, ?_, ?_⟩
  · exact (pullbackIdeal_eq_spanIn_image hB hV i hAX hDX hSa hl'' hD'').trans
      (spanIn_image_eq_spanIn_singleton i hsa (fun x hx => hT'' _ (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))) hsa0)
  · exact (pullbackIdeal_eq_spanIn_image hB hV i hAX hDX hSb hl'' hD'').trans
      (spanIn_image_eq_spanIn_singleton i hsb (fun x hx => hT'' _ (Or.inl (Or.inr ⟨x, hx, rfl⟩))) hsb0)
  · exact ⟨hT'' u (Or.inr (Or.inl rfl)), hU.2.1, hT'' u⁻¹ (Or.inr (Or.inr rfl))⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeWalls

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallIsOpenInvariant (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) :
    WallIsOpenInvariant k := by
  intro A B i μ N M a b Ξ hc _ ha hb hΞ
  have key := fun R' (h : R' ∈ wall A B i μ M a b Ξ) => CubeWalls.exists_invariant_isAffineChart_subset_wall hB hV hG hI hN hc ha hb hΞ h
  refine ⟨⟨fun R h => h.1, fun R h => ?_⟩, fun R h => key R h⟩
  obtain ⟨E, hE, -, hRE, hEs⟩ := key R h
  exact ⟨E, hE, hRE, hEs⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
