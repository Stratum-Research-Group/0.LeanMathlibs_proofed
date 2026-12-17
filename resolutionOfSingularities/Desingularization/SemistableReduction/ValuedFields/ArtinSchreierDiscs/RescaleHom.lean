import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TranslationNorm
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PowerSeriesOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LinearSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.CompatibleSetting T)
  (ψ : subalgebra T →+* PowerSeries Z.E.Q) (τ : Fin n → PowerSeries Z.E.Q)

include hT in
lemma mem_ideal_of_mem_integralSubring {y : Z.E.Q} (hy : y ∈ subalgebra T) : y ∈ Z.N := by
  rw [← hT.KK]
  exact subalgebra_le_ambient T hy

def baseAlgebra : subalgebra T := ⟨Z.b₀, constant_mem_integralClosure hT⟩

noncomputable def fiberMap : PowerSeries Z.E.Q := ψ (baseAlgebra hT) - PowerSeries.C (Z.b₀ : Z.E.Q)

noncomputable def leadingLinear : Fin n ⊕ Fin 1 → PowerSeries Z.E.Q := Sum.elim τ fun _ => fiberMap hT ψ

variable {ψ τ}

lemma leadingTerm_apply_zero (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
    (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0) : zeroSet (leadingLinear hT ψ τ) := by
  rintro (m | a)
  · exact hτ m
  · show PowerSeries.constantCoeff (fiberMap hT ψ) = 0
    rw [fiberMap, map_sub, hψ0, PowerSeries.constantCoeff_C]
    simp [baseAlgebra]

include hT in
lemma scalar_mem_integralSubring : Z.E.i (W.lam : P) ∈ subalgebra T := by
  obtain ⟨y, hy, e⟩ := lambda_mem_roots hT 0
  rw [← e]
  simpa using hy

variable (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma rescale_const (y : Z.N) :
    PowerSeries.constantCoeff (subst (leadingLinear hT ψ τ) (Z.taylorExpansion y) : PowerSeries Z.E.Q) = y := by
  show constantCoeff (subst (leadingLinear hT ψ τ) (Z.taylorExpansion y)) = _
  rw [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero (leadingTerm_apply_zero hT hψ0 hτ), Z.taylorExpansion_coeff]

lemma rescale_apply_generator (h : K) (hy : (Z.E.i.comp η) h ∈ Z.N) :
    (subst (leadingLinear hT ψ τ) (Z.taylorExpansion ⟨_, hy⟩) : PowerSeries Z.E.Q) = subst τ (T.Φ h) := by
  have hZ := leadingTerm_apply_zero hT hψ0 hτ
  rw [← hT.taylorExpansion ⟨_, T.L_le h⟩ ⟨_, hy⟩ rfl, T.taylorExpansion_length h,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hZ.hasSubst]
  congr 1
  funext m
  rw [subst_X hZ.hasSubst]
  rfl

lemma rescale_apply_basePoint : (subst (leadingLinear hT ψ τ) (Z.taylorExpansion Z.b₀) : PowerSeries Z.E.Q) = ψ (baseAlgebra hT) := by
  have hZ := leadingTerm_apply_zero hT hψ0 hτ
  have e : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  rw [e, Z.taylorExpansion_approx, ← coe_substAlgHom hZ.hasSubst, map_add, coe_substAlgHom, subst_C,
    subst_X hZ.hasSubst, ← e]
  show PowerSeries.C (Z.b₀ : Z.E.Q) + fiberMap hT ψ = _
  rw [fiberMap]
  ring

noncomputable def restrictionHom : Z.N →+* PowerSeries Z.E.Q :=
  (substAlgHom (leadingTerm_apply_zero hT hψ0 hτ).hasSubst).toRingHom.comp Z.taylorExpansion

lemma rescaleHom_apply (y : Z.N) : restrictionHom hT hψ0 hτ y = subst (leadingLinear hT ψ τ) (Z.taylorExpansion y) := by
  simp [restrictionHom, coe_substAlgHom]

include hT in
lemma subst_apply_scalar [CharP Z.E.Q p] [Fact p.Prime] :
    ψ ⟨_, scalar_mem_integralSubring hT⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  isInvariant_of_mem_roots p ψ (subalgebra T).subtype hψ0 (⟨_, scalar_mem_integralSubring hT⟩ : subalgebra T) fun M => by
    obtain ⟨y, hy, e⟩ := lambda_mem_roots hT M
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using e)⟩

lemma rescaleHom_apply_scalar [CharP Z.E.Q p] [Fact p.Prime] :
    restrictionHom hT hψ0 hτ ⟨_, mem_ideal_of_mem_integralSubring hT (scalar_mem_integralSubring hT)⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  isInvariant_of_mem_roots p (restrictionHom hT hψ0 hτ) Z.N.subtype
    (fun y => by rw [rescaleHom_apply]; exact rescale_const hT hψ0 hτ y)
    (⟨_, mem_ideal_of_mem_integralSubring hT (scalar_mem_integralSubring hT)⟩ : Z.N) fun M => by
    obtain ⟨y, hy, e⟩ := lambda_mem_roots hT M
    exact ⟨⟨y, mem_ideal_of_mem_integralSubring hT hy⟩, Subtype.ext (by simpa using e)⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
