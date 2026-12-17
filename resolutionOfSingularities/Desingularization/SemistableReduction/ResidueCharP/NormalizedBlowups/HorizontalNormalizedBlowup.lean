import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormsOfVarietiesAndIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

theorem memOfHorizontalMemNormalizedBlowup : MemOfHorizontalMemNormalizedBlowup.{u} := by
  intro kk _ g K _ _ X 𝔱 hV hI hc R' hR' hv
  obtain ⟨R, hR, j, hj, hj0, A, rfl, hsp, hd⟩ := hR'
  obtain ⟨s, -, -, hch, hW⟩ := hV.1
  have hR2 : R ∈ ⋃ A ∈ s, spec A := hW ▸ hR
  simp only [Set.mem_iUnion] at hR2
  obtain ⟨C, hC, hRC⟩ := hR2
  have hsub : spec C ⊆ X := by rw [hW]; exact Set.subset_biUnion_of_mem (u := spec) hC
  obtain ⟨T, -, hTC, -, hT⟩ := hI C (hch C hC) hsub
  have hCR : C ≤ R := le_of_mem_spec hRC
  have hloc : IsLocalSubalgebra R := (mem_spec_iff.1 hRC).1
  have hnorm : IsNormal R := by
    obtain ⟨p, hp, rfl⟩ := hRC
    exact mem_localizationAt_of_isIntegral hp (hch C hC).2.2
  have hϖR : algebraMap g.Eb K g.π ∈ R := R.algebraMap_mem (⟨g.π, le_of_lt g.π_lt⟩ : g.vE.integer)
  have hU' : IsUnitIn R' (algebraMap g.Eb K g.π) := by
    by_contra h
    exact hv ⟨hd.1 hϖR, h⟩
  have hU : IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h
    exact (hd.2 ⟨hϖR, h⟩).2 hU'
  have htR : 𝔱 R ⊆ R := by
    rw [hT R hRC]
    intro x hx
    refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => hCR (hTC hy)) R.zero_mem
      (fun _ _ _ _ => R.add_mem) (fun a y _ hy => ?_) hx
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hy
  have h1 : (1 : K) ∈ 𝔱 R := by
    obtain ⟨-, n, hn⟩ := hc R hR (Submodule.subset_span (Set.mem_singleton _))
    rw [hT R hRC] at hn ⊢
    have e : span R (span R T) = span R T :=
      congrArg (fun N : Submodule R K => (N : Set K)) (Submodule.span_eq _)
    rw [e] at hn
    have h2 : ((algebraMap g.Eb K g.π)⁻¹) ^ n * (algebraMap g.Eb K g.π) ^ n ∈ span R T :=
      mul_mem_span (pow_mem hU.2.2 n) hn
    rwa [← mul_pow, inv_mul_cancel₀ hU.2.1, one_pow] at h2
  have hjR : j ∈ R := htR hj
  have hle : Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' 𝔱 R) ≤ R' :=
    le_trans (fun x hx => mem_normalization_iff.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin g.vE.integer
      ((R : Set K) ∪ (fun f => f / j) '' 𝔱 R))))) (le_of_mem_spec hsp)
  have hjU : IsUnitIn R j := by
    by_contra h
    refine (hd.2 ⟨hjR, h⟩).2 ⟨hd.1 hjR, hj0, hle (Algebra.subset_adjoin (Or.inr ⟨1, h1, ?_⟩))⟩
    simp
  have e1 : Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' 𝔱 R) = R := by
    refine le_antisymm (Algebra.adjoin_le ?_) (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · show f / j ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem (htR hf) hjU.2.2
  have e2 : normalization R = R :=
    le_antisymm (fun x hx => hnorm x (mem_normalization_iff.1 hx))
      (fun x hx => mem_normalization_iff.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  rw [e1, e2] at hsp
  have hloc' : IsLocalSubalgebra R' := (mem_spec_iff.1 hsp).1
  have e3 : R' = R := (existsUnique_mem_spec_dominates hloc' hd.1).unique ⟨hsp, dominates_refl R'⟩ ⟨mem_spec_self hloc, hd⟩
  rw [e3]
  exact hR

end Desingularization.SemistableReduction.LevelIdeals
