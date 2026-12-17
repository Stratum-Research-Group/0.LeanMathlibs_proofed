import Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.NormalizedBlowupPowersDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenterDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.NormalizedBlowupPowers
section

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.le_normalize (B : Subalgebra k K) : B ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.normalize_mono {B B' : Subalgebra k K} (h : B ≤ B') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B' :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.normalization_le_of_le (h.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.le_normalize B')) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.mem_normalization_of_isIntegral B')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.div_pow_mem_of_mem_span_pow (R B : Subalgebra k K) (hRB : R ≤ B) (I : Set K) (j : K)
    (hI : ∀ f ∈ I, f / j ∈ B) (n : ℕ) :
    ∀ g ∈ (Submodule.span R I) ^ n, g / j ^ n ∈ B := by
  induction n with
  | zero =>
    intro g hg
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hg
    simpa using hRB y.2
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro m hm s hs
      have h1 := ih m hm
      have h2 : s / j ∈ B := by
        refine Submodule.span_induction (p := fun s _ => s / j ∈ B) (fun f hf => hI f hf)
          (by simp) (fun x y _ _ hx hy => by rw [add_div]; exact B.add_mem hx hy) (fun r x _ hx => ?_) hs
        show (r : K) * x / j ∈ B
        rw [mul_div_assoc]; exact B.mul_mem (hRB r.2) hx
      have : m * s / j ^ (n + 1) = (m / j ^ n) * (s / j) := by rw [pow_succ, mul_div_mul_comm]
      rw [this]; exact B.mul_mem h1 h2
    · intro x y hx hy; rw [add_div]; exact B.add_mem hx hy

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.normalizedBlowupSubsetPow : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.NormalizedBlowupSubsetPow.{u} := by
  intro k K _ _ _ W J D hD R' hR'
  obtain ⟨R, hRW, j, hj, hj0, A, hA, hspec, hdom⟩ := hR'
  have hjD : j ^ D ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealPow J D R := by
    show j ^ D ∈ ((Submodule.span R (J R)) ^ D : Submodule R K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hj) D
  refine ⟨R, hRW, j ^ D, hjD, pow_ne_zero _ hj0, _, rfl, ?_, hdom⟩
  set B := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)
  set B₁ := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j ^ D) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealPow J D R)
  have hRB : R ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h1 : B₁ ≤ B := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact hRB hx
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.div_pow_mem_of_mem_span_pow R B hRB (J R) j (fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)) D g hg
  have h2 : B ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B₁ := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.le_normalize B₁ (Algebra.subset_adjoin (Or.inl hx))
    · apply Algebra.subset_adjoin
      show IsIntegral B₁ (f / j)
      apply IsIntegral.of_pow (n := D) (by omega)
      have hm : (f / j) ^ D ∈ B₁ := by
        rw [div_pow]
        refine Algebra.subset_adjoin (Or.inr ⟨f ^ D, ?_, rfl⟩)
        show f ^ D ∈ ((Submodule.span R (J R)) ^ D : Submodule R K)
        exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) D
      exact isIntegral_algebraMap (x := (⟨_, hm⟩ : B₁))
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B₁ = A := by
    rw [hA]
    exact le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.normalize_mono h1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.normalization_le_of_le h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.mem_normalization_of_isIntegral B₁))
  rw [heq]; exact hspec

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.NormalizedBlowupPowers
