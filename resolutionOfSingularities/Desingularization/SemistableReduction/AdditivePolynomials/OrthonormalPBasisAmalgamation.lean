import Desingularization.OrthogonalPBasis.CompletionPBasis
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames
import Desingularization.CompleteValuedFields.AmalgamationDefs
open MvPowerSeries UniformSpace

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TaylorToBoundedSeries
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n p : ℕ} [hp : Fact p.Prime] {M Ω : Type u} [NormedField M] [IsUltrametricDist M]
  [CharP M p] [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def taylorToBounded {z : Fin n → M} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) :
    M →+* Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring n Ω :=
  ((MvPowerSeries.map ι).comp (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hz)).codRestrict (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring n Ω) fun x =>
    (⟨‖x‖, fun I => by
      show ‖coeff I (MvPowerSeries.map ι (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hz x))‖ ≤ ‖x‖
      rw [coeff_map, hι]; exact Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_coeff_taylorMap_le hz x I⟩ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs _)

lemma coe_taylorToBounded {z : Fin n → M} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (x : M) :
    (taylorToBounded hz ι hι x : MvPowerSeries (Fin n) Ω) = MvPowerSeries.map ι (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hz x) := rfl

lemma supNorm_taylorToBounded {z : Fin n → M} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (x : M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (taylorToBounded hz ι hι x : MvPowerSeries (Fin n) Ω) = ‖x‖ := by
  rw [coe_taylorToBounded]
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hι]; exact Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_coeff_taylorMap_le hz x I
  · have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (taylorToBounded hz ι hι x).2 0
    rwa [coe_taylorToBounded, coeff_zero_eq_constantCoeff_apply, constantCoeff_map, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.constantCoeff_taylorMap, hι] at this

lemma taylorToBounded_basis_eq_C_add_X {z : Fin n → M} (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (s : Fin n) :
    taylorToBounded hz ι hι (z s) = Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesC (ι (z s)) + Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesX s := by
  apply Subtype.ext
  rw [coe_taylorToBounded, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap_basis]
  simp [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesC, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesX]
  rfl

lemma norm_pthRoot_le_one [IsAlgClosed Ω] [CharP Ω p] {w : Ω} (hw : ‖w‖ ≤ 1) :
    ‖Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot (p := p) w‖ ≤ 1 := by
  have h : ‖Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot (p := p) w‖ ^ p ≤ 1 := by rw [← norm_pow, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot_pow]; exact hw
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp h

end

end Desingularization.SemistableReduction.AdditivePolynomials.TaylorToBoundedSeries

namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.SemistableReduction.AdditivePolynomials.TaylorToBoundedSeries Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

theorem amalgamationPreservesOrthoPBasis_of_amalgamationProperty {p : ℕ} [hp : Fact p.Prime] (hA : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.AmalgamationPreservesOrthoPBasis.{u} p := by
  intro K M N _ _ _ _ _ _ f g n z hfg hz hfz hgz
  haveI : CharP M p := charP_of_injective_ringHom f.injective p
  haveI : CharP N p := charP_of_injective_ringHom g.injective p
  obtain ⟨Ω, _, _, _, _, ι₁, ι₂, h₁, h₂, hιeq⟩ := hA K M N f g hfg
  haveI : CharP Ω p := charP_of_injective_ringHom (ι₁.comp f).injective p
  set φ₁ := taylorToBounded hfz ι₁ h₁ with hφ₁
  set φ₂ := taylorToBounded hgz ι₂ h₂ with hφ₂
  set f' : M →+* Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) := (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω)).comp ((Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω).comp φ₁) with hf'
  set g' : N →+* Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) := (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω)).comp ((Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω).comp φ₂) with hg'
  have hf'n : ∀ x, ‖f' x‖ = ‖x‖ := fun x => by
    simp only [hf', RingHom.comp_apply, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_toCompletion, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_boundedSeriesToNormedFractionField, hφ₁, supNorm_taylorToBounded]
  have hg'n : ∀ x, ‖g' x‖ = ‖x‖ := fun x => by
    simp only [hg', RingHom.comp_apply, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_toCompletion, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_boundedSeriesToNormedFractionField, hφ₂, supNorm_taylorToBounded]
  have hT : (MvPowerSeries.map ι₁).comp ((Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hfz).comp f) =
      (MvPowerSeries.map ι₂).comp ((Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hgz).comp g) := by
    refine Desingularization.PowerSeriesHomomorphisms.ringHom_mvPowerSeries_ext z hz.1 _ _ (fun x => ?_) (fun s => ?_)
    · simp only [RingHom.comp_apply, constantCoeff_map, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.constantCoeff_taylorMap]
      exact congrArg (fun h => h x) (congrArg DFunLike.coe hιeq)
    · simp only [RingHom.comp_apply, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap_basis, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [show ι₁ (f (z s)) = ι₂ (g (z s)) from congrArg (fun h => h (z s)) (congrArg DFunLike.coe hιeq)]
  have hφ : φ₁.comp f = φ₂.comp g := by
    ext x : 1
    apply Subtype.ext
    simp only [RingHom.comp_apply, hφ₁, hφ₂, coe_taylorToBounded]
    exact congrArg (fun h => h x) (congrArg DFunLike.coe hT)
  refine ⟨Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω), inferInstance, inferInstance, inferInstance, f', g', hf'n, hg'n,
    ?_, ?_⟩
  · rw [hf', hg', RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_assoc, hφ]
  · set e : Fin n → Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) := fun s => Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesX s)) with he
    have heo : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p e := Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.isOrthonormalPBasis_toCompletion Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.isOrthonormalPBasis_boundedSeriesX
    set y : Fin n → Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) := fun s =>
      Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesC (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot (p := p) (ι₁ (f (z s)))))) with hy
    have hyn : ∀ s, ‖y s‖ ≤ 1 := fun s => by
      simp only [hy, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_toCompletion, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_boundedSeriesToNormedFractionField]
      have e1 : ((Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesC (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot (p := p) (ι₁ (f (z s)))) : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) =
          C (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot (p := p) (ι₁ (f (z s)))) := rfl
      rw [e1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
      refine norm_pthRoot_le_one ?_
      rw [h₁]; exact Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_basis_le_one hfz s
    have := Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.isOrthonormalPBasis_add_pow e y heo hyn
    have hfun : (fun s => f' (f (z s))) = fun s => e s + y s ^ p := by
      funext s
      have h1 : f' (f (z s)) = Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω) (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω (φ₁ (f (z s)))) := rfl
      rw [h1, hφ₁, taylorToBounded_basis_eq_C_add_X, (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω).map_add, (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω)).map_add, he, hy]
      simp only
      rw [← (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField n Ω)).map_pow, ← (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField n Ω).map_pow, ← (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesC (n := n)).map_pow, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthRoot_pow,
        add_comm]
    rw [hfun]; exact this

end Desingularization.SemistableReduction.AdditivePolynomials
