import Desingularization.SemistableReduction.WeightedGaussCompletion.OrthogonalPBasisReindex
import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableStability
open Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AdditivePolynomials.UnramifiedResidueBasis Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem separableSubextensionUnramified_of_existsDenseOrthonormalFamilyOfSeparable {p : ℕ} [Fact p.Prime] (hS : Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsDenseOrthonormalFamilyOfSeparable.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p) :
    SeparableSubextensionUnramified.{u} p := by
  intro Kb _ _ _ _ K'' Kc j e u s θ₀ hsph hval hu hus hKc hsep
  set L : Subfield Kb := K'' ⊔ Subfield.closure (Set.range s) with hL
  have hLc : L ≤ Kc := fun x hx => by rw [← SetLike.mem_coe, hKc]; exact subset_closure hx
  have hK''L : K'' ≤ L := le_sup_left
  have hc : IsClosed (Kc : Set Kb) := by rw [hKc]; exact isClosed_closure
  have hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r := by
    intro r hr
    obtain ⟨x, hx, hxr, -⟩ := hval r hr.le
    refine ⟨x, hLc (hK''L hx), ?_, hxr.le⟩
    rintro rfl; rw [norm_zero] at hxr; linarith
  have hnt := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_one_lt_norm_of_small Kc hsmall
  have hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε := by
    intro x hx ε hε
    rw [← SetLike.mem_coe, hKc, Metric.mem_closure_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨y, hy, by rwa [dist_eq_norm] at hxy⟩
  obtain ⟨θ₁, hθ₁s, hK⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_isSeparable_generator_of_dense Kc L hLc hc hsmall hdense θ₀ hsep
  let zc : Fin j ⊕ Fin e → Kc := fun i => ⟨Sum.elim (fun a => (u a : Kb)) s i, by
    rcases i with a | a
    · exact hLc (hK''L (u a).2)
    · exact hLc ((le_sup_right : Subfield.closure _ ≤ L) (Subfield.subset_closure ⟨a, rfl⟩))⟩
  obtain ⟨hzcPB, hGauss⟩ := hPB.2.2.1 Kb K'' Kc j e u s zc hu hus hKc (fun i => rfl)
  have hs1 : ∀ i, ‖s i‖ ≤ 1 := fun i =>
    (hus.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 (Sum.inr i)
  have hθ₁K : θ₁ ∈ Kc ⊔ Subfield.closure {θ₀} := hK ▸ Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.mem_sup_closure_self Kc θ₁
  have hθ₁int : IsIntegral Kc θ₁ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isIntegral_of_mem_sup_closure Kc hsep.isIntegral hθ₁K
  have hK1c : IsClosed ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb) :=
    Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isClosed_sup_closure_of_isIntegral Kc hc hnt hθ₁int
  have hK1F := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_eq_closure_sup_closure_insert K'' Kc s θ₁ hKc hK1c
  obtain ⟨r, β, -, hBD⟩ := hS Kb K'' (K'' ⊔ Subfield.closure (insert θ₁ (Set.range s)))
    (Kc ⊔ Subfield.closure {θ₁}) hsph
    (fun r hr => by obtain ⟨x, hx, hxr, -⟩ := hval r hr; exact ⟨x, hx, hxr⟩) j e u s θ₁ hu hGauss hs1
    hθ₁s rfl hK1F
  have hob := isOrthonormalBasis_of_isDenseOrthonormalFamily K'' Kc _ s β hs1 hc hnt hKc hBD
  let eqv := finSumFinEquiv (m := j) (n := e)
  let z' : Fin (j + e) → Kc := zc ∘ eqv.symm
  have hz'1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z' := orthogonalPBasis_comp_equiv p eqv zc hzcPB
  have hz'2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z' i : Kb)) :=
    orthogonalPBasis_comp_equiv p eqv (Sum.elim (fun a => (u a : Kb)) s) hus
  have hKcK1 : Kc ≤ Kc ⊔ Subfield.closure {θ₁} := le_sup_left
  have hsepK1 : ∀ x ∈ Kc ⊔ Subfield.closure {θ₁}, IsSeparable Kc x := by
    intro x hx
    rw [hK, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin] at hx
    haveI : Algebra.IsSeparable Kc (IntermediateField.adjoin Kc {θ₀}) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable Kc Kb).2 hsep
    have h1 := Algebra.IsSeparable.isSeparable Kc (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ₀})
    have h2 : minpoly Kc x = minpoly Kc (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ₀}) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin Kc {θ₀}) Kb).injective
        (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ₀})
    show (minpoly Kc x).Separable
    rw [h2]; exact h1
  have hzK1 := hPB.2.1 Kb Kc (Kc ⊔ Subfield.closure {θ₁}) (j + e) z' hKcK1 hz'1 hz'2 hsepK1
  obtain ⟨θ, g, hθ, hgm, hgc, hg0, hgd⟩ := exists_monic_simple_root_generator_of_isIntegral p Kc L hLc hc hnt hdense θ₁ hθ₁int
    (Kc ⊔ Subfield.closure {θ₁}) rfl β hob _ hzK1 (fun i => (z' i).2)
  exact ⟨θ, g, hθ.trans hK, hgm, hgc, hg0, hgd⟩

end Desingularization.SemistableReduction.AdditivePolynomials
