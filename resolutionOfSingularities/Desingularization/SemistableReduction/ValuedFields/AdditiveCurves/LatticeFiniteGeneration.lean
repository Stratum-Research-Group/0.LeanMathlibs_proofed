import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowLatticeGeneration
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GradedFiniteGeneration
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FieldDecomposition
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem lattice_fg {p : ℕ} [Fact p.Prime] : LatticeFiniteGeneration.{u} p := by
  unfold LatticeFiniteGeneration
  intro κ _ _ j u hspan _ e N M d F _ _ _ A hinj
  obtain ⟨J, _, b, hb⟩ := GradedFiniteGeneration.decompose_degree (ι := Fin j → Fin p) (fun I => monomial u I) hspan e d
  have : CharP F p := charP_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin e) κ) F).comp C)
    ((IsFractionRing.injective (MvPolynomial (Fin e) κ) F).comp (C_injective (Fin e) κ)) p
  obtain ⟨Δ, C, hΔ, hbd⟩ := GradedFiniteGeneration.denominator_bound b d hb A hinj
  let Λ : ℕ → (Fin N → F) → Prop := fun m y => ∃ z : Fin M → MvPolynomial (Fin e) κ,
    (∀ b', ∑ a, A a b' * y a ^ p ^ d = algebraMap _ F (z b')) ∧ ∀ b', (z b').totalDegree ≤ p ^ d * m
  obtain ⟨t, lam, lev, h1, h2, h3⟩ := GradedFiniteGeneration.fg_of_graded Λ Δ hΔ C
    (fun m y ⟨z, hz, hzd⟩ => hbd m y z hz hzd)
  choose π hπ hπd using h1
  exact ⟨Δ, C, t, lam, lev, π, hΔ, fun i b' => ⟨hπ i b', hπd i b'⟩, h2,
    fun m y z hz hzd => h3 m y ⟨z, hz, hzd⟩⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
