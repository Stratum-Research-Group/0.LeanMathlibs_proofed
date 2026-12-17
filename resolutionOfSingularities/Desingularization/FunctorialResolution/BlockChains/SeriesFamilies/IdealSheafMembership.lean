import Desingularization.SemistableReduction.SeriesFamilies.IdealSheafMembership
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RankAndRestrictionConditions
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RatioIndependence.exists_pow_mul_residue_div_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hRB : NormalizedClosureProperties k) (hCB : ConsequencesOfCut k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {K' : Type u}
    [Field K'] [Algebra k K'] {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X} {ξ : Subalgebra k A.K} {ρ : ξ →ₐ[k] K'}
    {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {r c : ℕ} (hRes : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ) (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ)
    (hCut : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) {z : Subalgebra k A.K} {z' : Subalgebra k K'}
    (hz' : z' ∈ F'.X) (hbel : LiesOverPoint A.space ρ z' z) {g : K'} (hg : F'.π z' = Desingularization.LogRegularModels.spanIn z' {g}) {a b : A.K}
    (ha : a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) z) (hb : b ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback A.space A.F.π) z) (hab : Desingularization.LogRegularModels.IsUnitIn ξ (a / b)) :
    ∃ M : ℕ, g ^ M * ρ ⟨a / b, hab.1⟩ ∈ z' := by
  have hgz' : g ∈ z' := apply_subset_of_isIdealSheaf hB hV F'.var F'.idl hz' (by rw [hg]; exact Submodule.subset_span rfl)
  obtain ⟨O', hO', hz'O', hO'X⟩ := hV.pt F'.var hz'
  obtain ⟨S', -, -, -, hS'⟩ := F'.idl O' hO' hO'X
  obtain ⟨O, hO, hzO, hOX⟩ := hV.pt A.F.var hbel.1
  have hOz : IsLocalizationOf O z := (hB.spec_iff.mp hzO).2
  have hOξ : O ≤ ξ := hOz.1.trans hbel.2.1
  obtain ⟨-, huniq, -, hcharts, -, -⟩ := hRB A.space ξ ρ A.F.var hRes.mem hRes.res
  obtain ⟨-, -, hiff, -⟩ := hcharts O hO hOX hOξ
  have hz'N : z' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) :=
    (hiff z').mpr ⟨by rw [← hRes.X_eq]; exact hz', z, hzO, hbel⟩
  refine exists_pow_mul_mem_of_forall_mem_localizationAt ⟨g, hgz'⟩ _ fun P hP hgP => ?_
  have h1 : Desingularization.LogRegularModels.localizationAt z' P ∈ Desingularization.LogRegularModels.spec z' := ⟨P, hP, rfl⟩
  have hloc1 : IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt z' P) := (hB.spec_iff.mp h1).1
  have hz'R : z' ≤ Desingularization.LogRegularModels.localizationAt z' P := le_localizationAt z' P
  have hgU : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt z' P) g := isUnitIn_localizationAt_of_not_mem hgP
  have hR'X : Desingularization.LogRegularModels.localizationAt z' P ∈ F'.X := ((hV.gen F'.var hz').mp h1).1
  have hR'O' : Desingularization.LogRegularModels.localizationAt z' P ∈ Desingularization.LogRegularModels.spec O' := hB.trans hz'O' h1
  have h1π : (1 : K') ∈ F'.π (Desingularization.LogRegularModels.localizationAt z' P) := by
    have hgπ : g ∈ F'.π (Desingularization.LogRegularModels.localizationAt z' P) := by
      rw [hS' _ hR'O']
      apply spanIn_mono hz'R
      rw [← hS' z' hz'O', hg]
      exact Submodule.subset_span rfl
    rw [hS' _ hR'O'] at hgπ ⊢
    have := mul_mem_spanIn hgU.2.2 hgπ
    rwa [inv_mul_cancel₀ hgU.2.1] at this
  rw [hRes.π_eq _ hR'X] at h1π
  have hgen : ∃ R₁, ∃ f : ξ, LiesOverPoint A.space ρ (Desingularization.LogRegularModels.localizationAt z' P) R₁ ∧ (f : A.K) ∈ φ R₁ ∧ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt z' P) (ρ f) := by
    by_contra hno
    push_neg at hno
    have hsub : {w | ∃ R, LiesOverPoint A.space ρ (Desingularization.LogRegularModels.localizationAt z' P) R ∧ w ∈ residueImageSet ρ (φ R)} ⊆ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt z' P) := by
      rintro w ⟨R, hbR, f, hf, rfl⟩
      refine ⟨hbR.2.2.1 ?_, hno R f hbR hf⟩
      exact mem_residueImage ρ hbR.2.1 (apply_subset_of_isIdealSheaf hB hV A.F.var hφ hbR.1 hf)
    have h2 : (1 : K') ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt z' P) := by
      rw [← hB.nonU_add hloc1]
      exact (Submodule.span_mono hsub) h1π
    exact h2.2 ⟨(Desingularization.LogRegularModels.localizationAt z' P).one_mem, one_ne_zero, by rw [inv_one]; exact (Desingularization.LogRegularModels.localizationAt z' P).one_mem⟩
  obtain ⟨R₁, f, hbel1, hfφ, hfU⟩ := hgen
  have hloc : IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem hB hV A.F.var hbel1.1
  have hfR : (f : A.K) ∈ R₁ := apply_subset_of_isIdealSheaf hB hV A.F.var hφ hbel1.1 hfφ
  have hfU1 : Desingularization.LogRegularModels.IsUnitIn R₁ f := isUnitIn_of_dominates_residueImage ρ hRes.res hbel1.2.1 hloc hbel1.2.2 hfR hfU
  have h1φ : (1 : A.K) ∈ φ R₁ := one_mem_of_isUnitIn_mem hV A.F.var hφ hbel1.1 hfφ hfU1
  have hcut1 := hCut R₁ hbel1.1 hbel1.2.1 h1φ
  obtain ⟨-, -, -, -, hunit, -⟩ := hCB A.F.π ξ R₁ ρ r c (isEssentiallyFiniteType_of_mem hV A.F.var hbel1.1)
    ((hV.gen A.F.var hbel1.1).mpr ⟨hRes.mem, hbel1.2.1⟩) hRes.res hcut1
  obtain ⟨-, R₂, hR₂O, hbel2⟩ := (hiff _).mp (hB.trans hz'N h1)
  have hR₁O : R₁ ∈ Desingularization.LogRegularModels.spec O := by rw [huniq _ R₁ R₂ hloc1 hbel1 hbel2]; exact hR₂O
  have hOR₁ : O ≤ R₁ := (hB.spec_iff.mp hR₁O).2.1
  have hzR₁ : z ≤ R₁ :=
    le_of_dominates_residueImage ρ hRes.res hOz hOR₁ hbel1.2.1 hloc hbel.2.1 hbel.2.2.1 hz'R hbel1.2.2
  have hU1 := hunit a (mem_monomials_of_mem_monomials_pull_of_le A.F.idl hO hOX hzO hR₁O hzR₁ ha) b
    (mem_monomials_of_mem_monomials_pull_of_le A.F.idl hO hOX hzO hR₁O hzR₁ hb) hab
  exact hbel1.2.2.1 (mem_residueImage ρ hbel1.2.1 hU1.1)

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
