import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.AdjoinMonomialsFG
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
universe u

theorem logChartSaturatedExtension_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : LogChartSaturatedExtension k := by
  intro K _ _ π π' A r c d e Q Q' y W a₀ hLC hQQ' hQ'fg hsat' hrad
  show IsNormal (adjoinMonomials A e Q') ∧ IsEtaleLogChart π' (adjoinMonomials A e Q') e Q' y W a₀
  obtain ⟨hchart, -, -, hQ, ⟨hPA, hE⟩, hLI, ha₀, hord, -⟩ := hLC
  have hLtop := linearIndependent_evalMonomial_of_closure_eq_top e Q y W hQ hLI
  have hPP' := monomialSubalgebra_mono (k := k) e y W hQQ'
  have hP'L := monomialSubalgebra_mono (k := k) e (Q := Q') y W le_top
  have hPL := monomialSubalgebra_mono (k := k) e (Q := Q) y W le_top
  have hAA' := le_adjoinMonomials A e Q'
  have hP'A' := monomialSubalgebra_le_adjoinMonomials A e (Q := Q) (Q' := Q') y W hPA
  have hmA : ∀ b ∈ Q, laurentMonomial e b ∈ A := fun b hb => hPA (laurentMonomial_mem_monomialSubalgebra e y W hb)
  have hgen : ∀ x ∈ adjoinMonomials A e Q', x ∈ Algebra.adjoin k ((A : Set K) ∪ monomialSubalgebra (k := k) e Q' y W) := by
    intro x hx
    refine (Algebra.adjoin_le ?_ : adjoinMonomials A e Q' ≤ _) hx
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact Algebra.subset_adjoin (Or.inr (laurentMonomial_mem_monomialSubalgebra e y W ha))
  have hE' : IsEtaleInclusion (monomialSubalgebra (k := k) e Q' y W) (adjoinMonomials A e Q') hP'A' := by
    refine isEtaleInclusion_of_le_adjoin_union _ _ _ A _ hPP' hP'L hPL hPA hAA' hP'A' hgen ?_ hE
    intro t
    letI : Algebra (monomialSubalgebra (k := k) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
    obtain ⟨b, -, x, hx⟩ := monomialLocalization_injective_of_le_of_le e y W hQ _ le_rfl hPL (X := A) t
    exact ⟨_, x, laurentMonomial_ne_zero e (-b), hx⟩
  obtain ⟨b₀, hb₀, hle⟩ := exists_adjoinMonomials_le_away A e Q Q' hQ hQ'fg hmA
  have hnorm : ∀ x : K, IsIntegral (adjoinMonomials A e Q') x → x ∈ adjoinMonomials A e Q' := by
    refine mem_of_isIntegral_of_isEtaleInclusion hB _ _ A _ hP'L hP'A' hAA' hchart (laurentMonomial e b₀) (hmA b₀ hb₀) (laurentMonomial_ne_zero e b₀) hle
      ?_ ?_ ?_ hE'
    · rw [laurentMonomial_inv]; exact laurentMonomial_mem_monomialSubalgebra e y W (AddSubmonoid.mem_top _)
    · exact monomialSubalgebra_integrallyClosed_of_saturated e Q' y W hLtop hsat' hP'L
    · intro t
      letI : Algebra (monomialSubalgebra (k := k) e Q' y W) (adjoinMonomials A e Q') :=
        (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
      obtain ⟨b, -, x, hx⟩ := monomialLocalization_surjective_of_le_of_le e y W hQ _ hPP' hP'L (X := adjoinMonomials A e Q') t
      exact ⟨x, _, laurentMonomial_ne_zero e (-b), hx⟩
  refine ⟨hnorm, ⟨adjoinMonomials_fg A e Q' hchart.1 hQ'fg, ?_, hnorm⟩, hQ'fg, hsat', closure_eq_top_of_le hQ hQQ',
    ⟨hP'A', hE'⟩, monomialsLinearIndependent_of_linearIndependent e Q' y W hLtop, hQQ' ha₀, exists_nsmul_sub_mem_of_le hQ hQQ' hord, hrad⟩
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hchart.2.1 x
  exact ⟨a, hAA' ha, b, hAA' hb, hb0, rfl⟩
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
