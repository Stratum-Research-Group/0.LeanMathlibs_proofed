import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.GaussNormExtension
import Desingularization.SemistableReduction.SncBlowups.RegularDescent
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.SingularLocusIdeals

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization

universe u

theorem existsLiftToGaussExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hG : GaussExtensionProperties k) (hK : CoeffPreservationProperties k)
    (hGa : GaussNormProperties k) : ExistsLiftToGaussExtension k := by
  intro K K' _ _ _ _ σ _ s η η₁ R τ i v c η' η₁' hη hη₁ hRpt hcen hcen₁ hτ hk hga hV hc hGE hGE₁
  classical
  have hR' : η'.R = ⊤ := ((hG.top hV hGE fun a => (hc a).1).1).2 hη
  have hR₁' : η₁'.R = ⊤ := ((hG.top hV hGE₁ fun a => (hc a).1).1).2 hη₁
  have hc' : ∀ a, 0 < c a ∧ c a ≤ 1 := fun a => ⟨(hc a).1, (hc a).2.le⟩
  set B := Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v) with hBdef
  have hB1 := toFun_le_one_of_mem_adjoin hGE hc' hR' hcen
  have hB1₁ := toFun_le_one_of_mem_adjoin hGE₁ hc' hR₁' hcen₁
  have hcen' : η'.HasCenter (localizationNormOne η' hR' B) := hasCenter_localizationNormOne hB1
  have hcen₁'' : η₁'.HasCenter (localizationNormOne η₁' hR₁' B) := hasCenter_localizationNormOne hB1₁
  have heq : localizationNormOne η' hR' B = localizationNormOne η₁' hR₁' B := by
    ext x
    rw [mem_localizationNormOne, mem_localizationNormOne]
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, (ExistsLiftToGaussExtension.toFun_eq_one_iff_of_isGaussExtension hη hη₁ hR' hR₁' hc hcen hcen₁ hGE hGE₁ hh).1 h1, rfl⟩
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, (ExistsLiftToGaussExtension.toFun_eq_one_iff_of_isGaussExtension hη hη₁ hR' hR₁' hc hcen hcen₁ hGE hGE₁ hh).2 h1, rfl⟩
  have hcen₁' : η₁'.HasCenter (localizationNormOne η' hR' B) := by rw [heq]; exact hcen₁''
  have hloc' : IsLocalSubalgebra (localizationNormOne η' hR' B) := isLocalSubalgebra_of_hasCenter hcen' hR'
  have hlocOf : IsLocalizationOf B (localizationNormOne η' hR' B) := by
    refine ⟨le_localizationNormOne, fun x hx => ?_⟩
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
    refine ⟨g, hg, h, hh, ⟨le_localizationNormOne hh, ne_zero_of_toFun_eq_one h1, ?_⟩, rfl⟩
    exact ⟨1, B.one_mem, h, hh, h1, (one_div h).symm⟩
  have hspec : localizationNormOne η' hR' B ∈ Desingularization.LogRegularModels.spec B := hB.spec_iff.2 ⟨hloc', hlocOf⟩
  have hpt : IsPoint (localizationNormOne η' hR' B) := CubeGaussPoints.isPoint_of_isLocalizationOf_adjoin (i := i) (v := v) hB hV hRpt hloc' hlocOf
  obtain ⟨τ', hτ', hE⟩ := (hG.extM hV).1 τ hτ
  have hkB : PreservesCoeffs τ' (B : Set K') := by
    refine hK.kadjoin τ' (B := B) (S := i '' (R : Set K) ∪ Set.range v) (fun f hf => ?_)
    rcases hf with ⟨a, ha, rfl⟩ | ⟨b, rfl⟩
    · intro d; rw [hE.1]; exact Algebra.subset_adjoin (Or.inl ⟨_, hk a ha d, rfl⟩)
    · intro d; rw [hE.2, coeff_C]; split_ifs
      · exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
      · exact B.zero_mem
  have hkR' : PreservesCoeffs τ' (localizationNormOne η' hR' B : Set K') := hK.kloc τ' hτ' hkB hlocOf
  have hiR : i '' (R : Set K) ⊆ localizationNormOne η' hR' B := fun x hx => le_localizationNormOne (Algebra.subset_adjoin (Or.inl hx))
  have hdom : Desingularization.LogRegularModels.Dominates (localizationNormOne η' hR' B) (R.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR ⟨r, hr, rfl⟩
    · obtain ⟨hx1, hnu⟩ := hx
      obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR ⟨r, hr, rfl⟩, fun hU => ?_⟩
      have hrU : ¬ Desingularization.LogRegularModels.IsUnitIn R r := fun hu => hnu ⟨hx1, (map_ne_zero i).2 hu.2.1, by
        rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨r⁻¹, hu.2.2, rfl⟩⟩
      have hlt : η.v r < 1 := (hcen.2 r hr).2.2 hrU
      rw [hGE.1.2] at hlt
      exact (hcen'.2 (i r) (hiR ⟨r, hr, rfl⟩)).2.1 hlt hU
  refine ⟨localizationNormOne η' hR' B, τ', hpt, hcen', hcen₁', hspec, hdom, hτ', hE, hkR', ?_⟩
  have hnoeth : IsNoetherianRing (localizationNormOne η' hR' B) := (hB.pt hpt).2.2.2.1
  have hSN1 : IsNonarchimedeanMulSeminorm (localizationNormOne η' hR' B) η₁'.v := hGa.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hcen₁'
  have hSN' : IsNonarchimedeanMulSeminorm (localizationNormOne η' hR' B) η'.v := hGa.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hcen'
  have hSN2 := hGa.isSeminorm_gaussNorm_comp τ' hnoeth hSN' hkR'
  intro f hf
  exact hGa.loc_ext hspec hSN1 hSN2
    (fun g hg => ExistsLiftToGaussExtension.toFun_eq_gaussNorm_of_isGaussExtension hη hη₁ hR' hR₁' hc hcen hGE hGE₁ τ τ' hk hga hE hg) f hf

end Desingularization.SemistableReduction.SingularLocusIdeals
