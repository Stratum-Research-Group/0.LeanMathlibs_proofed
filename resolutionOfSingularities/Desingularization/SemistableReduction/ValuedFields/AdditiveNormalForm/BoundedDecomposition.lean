import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CompletionCharP
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open MvPowerSeries UniformSpace

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis IsBounded supNorm)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {n p : ℕ} [hp : Fact p.Prime] {M Ω : Type u} [NormedField M] [IsUltrametricDist M]
  [CharP M p] [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def comparisonMap {z : Fin n → M} (hz : IsOrthogonalBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) :
    M →+* boundedSubring n Ω :=
  ((MvPowerSeries.map ι).comp (taylor hz)).codRestrict (boundedSubring n Ω) fun x =>
    (⟨‖x‖, fun I => by
      show ‖coeff I (MvPowerSeries.map ι (taylor hz x))‖ ≤ ‖x‖
      rw [coeff_map, hι]; exact taylor_bound hz x I⟩ : IsBounded _)

lemma coe_phi {z : Fin n → M} (hz : IsOrthogonalBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (x : M) :
    (comparisonMap hz ι hι x : MvPowerSeries (Fin n) Ω) = MvPowerSeries.map ι (taylor hz x) := rfl

lemma iSup_norm_phi {z : Fin n → M} (hz : IsOrthogonalBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (x : M) :
    supNorm (comparisonMap hz ι hι x : MvPowerSeries (Fin n) Ω) = ‖x‖ := by
  rw [coe_phi]
  apply le_antisymm
  · exact supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hι]; exact taylor_bound hz x I
  · have := norm_coeff_le_supNorm (comparisonMap hz ι hι x).2 0
    rwa [coe_phi, coeff_zero_eq_constantCoeff_apply, constantCoeff_map, constantCoeff_taylor, hι] at this

lemma phi_generator {z : Fin n → M} (hz : IsOrthogonalBasis p z) (ι : M →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (s : Fin n) :
    comparisonMap hz ι hι (z s) = completedRing (ι (z s)) + ringGenerator s := by
  apply Subtype.ext
  rw [coe_phi, taylor_zero]
  simp [completedRing, ringGenerator]
  rfl

lemma norm_primitiveRoot_le_one [IsAlgClosed Ω] [CharP Ω p] {w : Ω} (hw : ‖w‖ ≤ 1) :
    ‖pthRoot (p := p) w‖ ≤ 1 := by
  have h : ‖pthRoot (p := p) w‖ ^ p ≤ 1 := by rw [← norm_pow, primitiveRoot_pow]; exact hw
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp h

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder

namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder

theorem exists_bounded_decomposition {p : ℕ} [hp : Fact p.Prime] (hA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.amalgamation.{u}) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.ExistsUpperTriangularFrame.{u} p := by
  intro K M N _ _ _ _ _ _ f g n z hfg hz hfz hgz
  haveI : CharP M p := charP_of_injective_ringHom f.injective p
  haveI : CharP N p := charP_of_injective_ringHom g.injective p
  obtain ⟨Ω, _, _, _, _, ι₁, ι₂, h₁, h₂, hιeq⟩ := hA K M N f g hfg
  haveI : CharP Ω p := charP_of_injective_ringHom (ι₁.comp f).injective p
  set φ₁ := comparisonMap hfz ι₁ h₁ with hφ₁
  set φ₂ := comparisonMap hgz ι₂ h₂ with hφ₂
  set f' : M →+* Completion (splittingField n Ω) := (completionMap (splittingField n Ω)).comp ((inverseMap n Ω).comp φ₁) with hf'
  set g' : N →+* Completion (splittingField n Ω) := (completionMap (splittingField n Ω)).comp ((inverseMap n Ω).comp φ₂) with hg'
  have hf'n : ∀ x, ‖f' x‖ = ‖x‖ := fun x => by
    simp only [hf', RingHom.comp_apply, norm_coeffMap, norm_inverseMap, hφ₁, iSup_norm_phi]
  have hg'n : ∀ x, ‖g' x‖ = ‖x‖ := fun x => by
    simp only [hg', RingHom.comp_apply, norm_coeffMap, norm_inverseMap, hφ₂, iSup_norm_phi]
  have hT : (MvPowerSeries.map ι₁).comp ((taylor hfz).comp f) =
      (MvPowerSeries.map ι₂).comp ((taylor hgz).comp g) := by
    refine taylor_unique z hz.1 _ _ (fun x => ?_) (fun s => ?_)
    · simp only [RingHom.comp_apply, constantCoeff_map, constantCoeff_taylor]
      exact congrArg (fun h => h x) (congrArg DFunLike.coe hιeq)
    · simp only [RingHom.comp_apply, taylor_zero, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [show ι₁ (f (z s)) = ι₂ (g (z s)) from congrArg (fun h => h (z s)) (congrArg DFunLike.coe hιeq)]
  have hφ : φ₁.comp f = φ₂.comp g := by
    ext x : 1
    apply Subtype.ext
    simp only [RingHom.comp_apply, hφ₁, hφ₂, coe_phi]
    exact congrArg (fun h => h x) (congrArg DFunLike.coe hT)
  refine ⟨Completion (splittingField n Ω), inferInstance, inferInstance, inferInstance, f', g', hf'n, hg'n,
    ?_, ?_⟩
  · rw [hf', hg', RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_assoc, hφ]
  · set e : Fin n → Completion (splittingField n Ω) := fun s => completionMap (splittingField n Ω) (inverseMap n Ω (ringGenerator s)) with he
    have heo : IsOrthogonalBasis p e := completion_spec order_seriesSum
    set y : Fin n → Completion (splittingField n Ω) := fun s =>
      completionMap (splittingField n Ω) (inverseMap n Ω (completedRing (pthRoot (p := p) (ι₁ (f (z s)))))) with hy
    have hyn : ∀ s, ‖y s‖ ≤ 1 := fun s => by
      simp only [hy, norm_coeffMap, norm_inverseMap]
      have e1 : ((completedRing (pthRoot (p := p) (ι₁ (f (z s)))) : boundedSubring n Ω) : MvPowerSeries (Fin n) Ω) =
          C (pthRoot (p := p) (ι₁ (f (z s)))) := rfl
      rw [e1, supNorm_C]
      refine norm_primitiveRoot_le_one ?_
      rw [h₁]; exact norm_le hfz s
    have := order_changeOfVariables e y heo hyn
    have hfun : (fun s => f' (f (z s))) = fun s => e s + y s ^ p := by
      funext s
      have h1 : f' (f (z s)) = completionMap (splittingField n Ω) (inverseMap n Ω (φ₁ (f (z s)))) := rfl
      rw [h1, hφ₁, phi_generator, (inverseMap n Ω).map_add, (completionMap (splittingField n Ω)).map_add, he, hy]
      simp only
      rw [← (completionMap (splittingField n Ω)).map_pow, ← (inverseMap n Ω).map_pow, ← (completedRing (n := n)).map_pow, primitiveRoot_pow,
        add_comm]
    rw [hfun]; exact this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
