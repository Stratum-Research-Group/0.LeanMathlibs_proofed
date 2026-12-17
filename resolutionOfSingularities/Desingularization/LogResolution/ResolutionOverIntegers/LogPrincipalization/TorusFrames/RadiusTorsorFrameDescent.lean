import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LevelConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalTorusFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricTorusFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalizingTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorFrameDescent

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem isSncDomain_const_true {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop} {V : PointSpace Λ K} (h : IsSncDomain F eqv V) :
    IsSncDomain F (fun _ => True) V :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩

theorem descentOpenOfOpen_of_true {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)} (h : DescentOpenOfOpen F F₂ (fun _ => True))
    (eqv₂ : PointSpace Λ K₂ → Prop) : DescentOpenOfOpen F F₂ eqv₂ := by
  intro T r₀ V₁ O' hr hPr hRad hDom hU hO hinv
  exact h T r₀ V₁ O' hr hPr hRad (isSncDomain_const_true hDom) hU hO hinv

theorem descentOpenInLogBlowup_of_true {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)} (h : DescentOpenInLogBlowup F F₂ (fun _ => True))
    (eqv : PointSpace Λ K → Prop) : DescentOpenInLogBlowup F F₂ eqv := by
  intro V T r₀ m O' hDom hPr hr hRad hmI hmInv hmMono hsnc hO' hO'ne hO'inv
  exact h V T r₀ m O' (isSncDomain_const_true hDom) hPr hr hRad hmI hmInv hmMono hsnc hO' hO'ne hO'inv

theorem spanIn_eq_spanIn_one_of_one_mem_of_subset {R : Subalgebra Λ K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    spanIn R S = spanIn R {1} := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.unitIdeal_eq_spanIn_one]
  ext x
  constructor
  · intro hx
    change x ∈ Submodule.span R S at hx
    refine Submodule.span_induction (fun y hy => hS hy) (R.zero_mem) (fun _ _ _ _ ha hb => R.add_mem ha hb)
      (fun a _ _ hb => ?_) hx
    rw [Algebra.smul_def]
    exact R.mul_mem a.2 hb
  · intro hx
    change x ∈ Submodule.span R S
    have : x = (⟨x, hx⟩ : R) • (1 : K) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem pullToExtension_unitIdeal {X : PointSpace Λ K} {R : Subalgebra Λ K₂} {R₃ : Subalgebra Λ K} (hR₃ : R₃ ∈ X)
    (hd : Dominates (comapBase (K := K) R) R₃) : pullToExtension X (unitIdeal : IdealSheaf Λ K) R = spanIn R {algebraMap K K₂ 1} := by
  rw [map_one]
  unfold pullToExtension
  refine spanIn_eq_spanIn_one_of_one_mem_of_subset ⟨1, ⟨R₃, hR₃, hd, R₃.one_mem⟩, map_one _⟩ ?_
  rintro _ ⟨f, ⟨R₂, -, hd₂, hf⟩, rfl⟩
  exact hd₂.1 hf
end

end RadiusTorsorFrameDescent
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
