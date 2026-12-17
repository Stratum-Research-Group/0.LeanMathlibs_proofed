import Desingularization.LogResolution.AdditivePolynomials.TransitionMatrix
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {F₁ F₂ : Type u} [NormedField F₁] [IsUltrametricDist F₁] [NormedField F₂] [IsUltrametricDist F₂]

def valuationSubringMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) :
    (NormedField.valuation (K := F₁)).valuationSubring →+* (NormedField.valuation (K := F₂)).valuationSubring where
  toFun a := ⟨θ a, mem_valuationSubring_iff.2 (by rw [hθ]; exact mem_valuationSubring_iff.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomValuationSubringMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) : IsLocalHom (valuationSubringMap θ hθ) :=
  ⟨fun a ha => (isUnit_iff_norm_eq_one a).2 (by rw [← hθ]; exact (isUnit_iff_norm_eq_one _).1 ha)⟩

noncomputable def residueMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField F₁ →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F₂ :=
  IsLocalRing.ResidueField.map (valuationSubringMap θ hθ)

lemma residueMap_residue_valuationSubring (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖)
    (a : (NormedField.valuation (K := F₁)).valuationSubring) :
    residueMap θ hθ (IsLocalRing.residue _ a) = residue (θ a) := by
  rw [residueMap, IsLocalRing.ResidueField.map_residue, ← residue_coe]; rfl

lemma residueMap_residue (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) {x : F₁} (hx : ‖x‖ ≤ 1) :
    residueMap θ hθ (residue x) = residue (θ x) := by
  rw [residue_of_norm_le_one hx, residueMap_residue_valuationSubring]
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
  (U : FramedSeriesSetting k p η j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma boundedSeries_le_boundedSubalgebra : U.O ≤ G.O := fun f hf => (G.O_eq f).2 ((U.O_eq f).1 hf)

noncomputable def psiRestrict : U.O →+* G.E := G.ψ.comp (Subalgebra.inclusion (boundedSeries_le_boundedSubalgebra U G)).toRingHom

lemma norm_psiRestrict (f : U.O) : ‖psiRestrict U G f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.iso _

lemma norm_psiRestrict_le_one_of_hasIntegralCoeffs {f : U.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖psiRestrict U G f‖ ≤ 1 := by
  rw [norm_psiRestrict]; exact supNorm_le_one_of_hasIntegralCoeffs hf

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
