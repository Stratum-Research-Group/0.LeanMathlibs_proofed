import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TranslationHom
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {F₁ F₂ : Type u} [NormedField F₁] [IsUltrametricDist F₁] [NormedField F₂] [IsUltrametricDist F₂]

def valuationRingMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) :
    (NormedField.valuation (K := F₁)).valuationSubring →+* (NormedField.valuation (K := F₂)).valuationSubring where
  toFun a := ⟨θ a, mem_valuationSubring.2 (by rw [hθ]; exact mem_valuationSubring.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomValuationRingMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) : IsLocalHom (valuationRingMap θ hθ) :=
  ⟨fun a ha => (isUnit_valuationSubring a).2 (by rw [← hθ]; exact (isUnit_valuationSubring _).1 ha)⟩

noncomputable def residueMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) : residue F₁ →+* residue F₂ :=
  IsLocalRing.ResidueField.map (valuationRingMap θ hθ)

lemma residueMap_residue (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖)
    (a : (NormedField.valuation (K := F₁)).valuationSubring) :
    residueMap θ hθ (IsLocalRing.residue _ a) = restrictScalars (θ a) := by
  rw [residueMap, IsLocalRing.ResidueField.map_residue, ← residue_coe]; rfl

lemma residueMap_comp (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) {x : F₁} (hx : ‖x‖ ≤ 1) :
    residueMap θ hθ (restrictScalars x) = restrictScalars (θ x) := by
  rw [residue_of hx, residueMap_residue]
end

section
variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_lt_one {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (G : GlobalFrame p j P)

lemma integers_le : U.O ≤ G.O := fun f hf => (G.O_eq f).2 ((U.O_eq f).1 hf)

noncomputable def unitChartMap : U.O →+* G.E := G.ψ.comp (Subalgebra.inclusion (integers_le U G)).toRingHom

lemma norm_psi_unit (f : U.O) : ‖unitChartMap U G f‖ = supNorm (f : series j P) := G.iso _

lemma isIntegral_psi_unit {f : U.O} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f : series j P)) : ‖unitChartMap U G f‖ ≤ 1 := by
  rw [norm_psi_unit]; exact supNorm_le_of_isIntegral hf

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
