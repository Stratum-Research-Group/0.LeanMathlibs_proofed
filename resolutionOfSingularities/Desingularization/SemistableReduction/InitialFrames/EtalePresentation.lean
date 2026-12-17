import Desingularization.SemistableReduction.InitialFrames.SeparableFinsetGeneration
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.EtaleGenerators

theorem existsEtalePresentation {p : ℕ} [hp : Fact p.Prime] : ExistsEtalePresentation.{u} p := by
  intro B K _ _ _ _ _ m y S _ hsep
  classical
  obtain ⟨σ, hσ⟩ := (‹Algebra.EssFiniteType B K›).cond
  rw [Algebra.essFiniteType_cond_iff] at hσ
  have hA := fun z : K => exists_finset_mem_monomialFrobeniusSubalgebra_of_isSeparable (p := p) y z (hsep z)
  choose D hD1 hD2 using hA
  set Z : Finset K := S ∪ σ
  set G : Finset K := Z ∪ Finset.univ.image y ∪ (Z.biUnion D).image (·⁻¹) with hG
  have hZG : ∀ z ∈ Z, z ∈ G := fun z hz => by simp [hG, hz]
  have hyG : ∀ l, y l ∈ G := fun l => by
    simp only [hG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨l, rfl⟩)
  have hDG : ∀ z ∈ Z, ∀ d ∈ D z, d⁻¹ ∈ G := fun z hz d hd => by
    simp only [hG, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨z, hz, hd⟩))
  refine ⟨G, fun s hs => hZG s (Finset.mem_union_left _ hs), hyG, ?_, ?_⟩
  · intro g
    obtain ⟨t, ht, htu, hgt⟩ := hσ g
    have hle : Algebra.adjoin B (σ : Set K) ≤ Algebra.adjoin B (G : Set K) :=
      Algebra.adjoin_mono fun x hx => hZG x (Finset.mem_union_right _ hx)
    exact ⟨t, htu.ne_zero, hle ht, hle hgt⟩
  · intro g hg
    set R := Algebra.adjoin B (G : Set K)
    have hyR : ∀ i, y i ∈ R := fun i => Algebra.subset_adjoin (hyG i)
    have hle : R ≤ monomialFrobeniusSubalgebra (p := p) y R hyR := by
      refine Algebra.adjoin_le fun x hx => ?_
      simp only [hG, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_biUnion] at hx
      rcases hx with (hx | ⟨l, rfl⟩) | ⟨d, ⟨z, hz, hd⟩, rfl⟩
      · exact hD2 x R hyR (Algebra.subset_adjoin (hZG x hx))
          fun d hd => Algebra.subset_adjoin (hDG x hx d hd)
      · exact generator_mem_monomialFrobeniusSubalgebra y R hyR l
      · exact inv_mem_monomialFrobeniusSubalgebra y R hyR d (hD1 z d hd) (Algebra.subset_adjoin (hDG z hz d hd))
    obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.mp ((mem_monomialFrobeniusSubalgebra_iff y R hyR g).mp (hle hg))
    choose J r hr hgr using fun i => (gg i).2
    refine ⟨n, f, J, r, hr, ?_⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [hgr i]

end Desingularization.SemistableReduction.AffinoidFrames
