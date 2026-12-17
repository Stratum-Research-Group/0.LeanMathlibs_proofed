import Desingularization.LogResolution.PolydiscSubstitutions.IsometricAlgEquivExtension
import Desingularization.LogResolution.PolydiscSubstitutions.PolydiscAutomorphism
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q]

@[simp] lemma topEquiv_apply (h : (⊤ : IntermediateField k K)) :
    IntermediateField.topEquiv h = (h : K) := rfl

@[simp] lemma topEquiv_symm_apply (h : K) :
    ((IntermediateField.topEquiv (F := k) (E := K)).symm h : K) = h := rfl

noncomputable def expansionOfHullTop {η : K →ₐ[k] Q} {B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η ⊤ B₀ m) :
    K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom

lemma expansionOfHullTop_apply {η : K →ₐ[k] Q} {B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η ⊤ B₀ m) (h : K) :
    expansionOfHullTop H h = H.ex ⟨h, trivial⟩ := rfl

lemma isContractingPolydisc_expansionOfHullTop {η : K →ₐ[k] Q} {B₀ B : IntermediateField k K} {m : ℕ} (H : PolydiscHull η ⊤ B₀ m)
    (hB : B = B₀) : IsContractingPolydisc B η (expansionOfHullTop H) where
  const h := by rw [expansionOfHullTop_apply, H.const]
  contr h I := by
    rw [expansionOfHullTop_apply]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero]; simp
    exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  cst b hb := by rw [expansionOfHullTop_apply, H.base ⟨b, trivial⟩ (hB ▸ hb)]

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
