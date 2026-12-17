import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.NormalHull
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.AlgebraicIndependenceTransfer
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma trdeg_eq {F : Type u} [Field F] [Algebra F K] {m : ℕ} (y : Fin m → K)
    (hi : AlgebraicIndependent F y)
    (hs : ∀ g : K, IsSeparable (IntermediateField.adjoin F (Set.range y)) g) :
    Algebra.trdeg F K = m := by
  have hal : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range y)) K :=
    ⟨fun g => (IsSeparable.isIntegral (hs g)).isAlgebraic⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hal
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.2 hal
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

lemma trdeg_adjoin {n : ℕ} {t : Fin n → K} (ht : IsSeparatingBasis k t) : (n : Cardinal.{u}) = Algebra.trdeg k K :=
  (trdeg_eq t ht.1 ht.2).symm

end

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q]

@[simp] lemma topEquiv_apply (h : (⊤ : IntermediateField k K)) :
    IntermediateField.topEquiv h = (h : K) := rfl

@[simp] lemma topEquiv_symm_apply (h : K) :
    ((IntermediateField.topEquiv (F := k) (E := K)).symm h : K) = h := rfl

noncomputable def extensionField {η : K →ₐ[k] Q} {B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η ⊤ B₀ m) :
    K →ₐ[k] series m Q := H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom

lemma extendScalars_apply {η : K →ₐ[k] Q} {B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η ⊤ B₀ m) (h : K) :
    extensionField H h = H.ex ⟨h, trivial⟩ := rfl

lemma center_of_hull {η : K →ₐ[k] Q} {B₀ B : IntermediateField k K} {m : ℕ} (H : NormalHull η ⊤ B₀ m)
    (hB : B = B₀) : IsContraction B η (extensionField H) where
  const h := by rw [extendScalars_apply, H.const]
  contr h I := by
    rw [extendScalars_apply]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero]; simp
    exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  cst b hb := by rw [extendScalars_apply, H.base ⟨b, trivial⟩ (hB ▸ hb)]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.NormalHullTransfer
