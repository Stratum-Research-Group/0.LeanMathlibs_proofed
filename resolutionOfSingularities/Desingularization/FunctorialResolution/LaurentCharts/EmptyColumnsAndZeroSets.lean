import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapExistence
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.EmptyColumnsAndZeroSets
universe u

section

open AlgebraicGeometry CategoryTheory

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BoundaryPrimesContainColumn : Prop :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_ : IsAffine W.variety.X)
    [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 → (∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅) →
    ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 C → ∀ (Q : Ideal C) [Q.IsPrime],
      (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) C) ≤ Q →
      ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) C) ≤ Q → ∃ D : Fin r, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ Q

def _root_.Desingularization.FunctorialResolution.LaurentCharts.EmptyColumnIdealsAreTrivial : Prop :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (m : ℕ), (R.tower W).B j m = ∅ →
    ∀ (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (Q : Ideal C) [Q.IsPrime],
      ¬ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C m ≤ Q

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)

private theorem columnIdeal_not_le_of_empty_column (m : ℕ) (hm : (R.tower W).B j m = ∅)
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (Q : Ideal C) [hQ : Q.IsPrime] :
    ¬ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C m ≤ Q := by
  intro hle
  apply hQ.ne_top
  refine top_le_iff.1 (le_trans (le_of_eq ?_) hle)
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal
  split_ifs with h
  · rw [hm]; exact PrimeSpectrum.vanishingIdeal_empty.symm
  · rfl

private theorem exists_columnIdeal_le_of_boundary_prime (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ)
    (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞) (hemp : ∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅)
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 C) (Q : Ideal C) [hQ : Q.IsPrime]
    (hI : (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) C) ≤ Q)
    (hS : ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) C) ≤ Q) : ∃ D : Fin r, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ Q := by
  have hex := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_chartMap R W hX 𝔞 hN C hC
  let ψ := Classical.choose hex
  have hψ : ψ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) :=
    Classical.choose_spec hex
  let pt : Spec (CommRingCat.of C) := ⟨Q, hQ⟩
  let y := ψ pt
  have hx : W.variety.X.toSpecΓ ((R.tower W).p j y) = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) pt := by
    have h := congrArg (fun f : Spec (CommRingCat.of C) ⟶ Spec Γ(W.variety.X, ⊤) => f pt) hψ
    simpa only [Scheme.Hom.comp_apply] using h
  have hzl : ∀ S : Set Γ(W.variety.X, ⊤), (R.tower W).p j y ∈ W.variety.X.zeroLocus (U := ⊤) S ↔
      S ⊆ (Q.comap (algebraMap Γ(W.variety.X, ⊤) C) : Set Γ(W.variety.X, ⊤)) := fun S => by
    rw [← Scheme.toSpecΓ_preimage_zeroLocus]
    show (W.variety.X.toSpecΓ ((R.tower W).p j y) : PrimeSpectrum Γ(W.variety.X, ⊤)) ∈ PrimeSpectrum.zeroLocus S ↔ _
    rw [hx]
    exact PrimeSpectrum.mem_zeroLocus (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) pt :
      PrimeSpectrum Γ(W.variety.X, ⊤)) S
  have hgood : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower W).Y j) ((R.tower W).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j) y := by
    by_contra hb
    apply hS
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun f hf => ?_)
    have hsing : (R.tower W).p j y ∈ R.unresolvedLocus W := ⟨y, hb, rfl⟩
    have h1 := (hzl {f}).1 (hf hsing)
    exact h1 rfl
  have hWI : W.ideal = Scheme.IdealSheafData.ofIdealTop (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) :=
    ((Scheme.IdealSheafData.equivOfIsAffine (X := W.variety.X)).symm_apply_apply W.ideal).symm
  have hsupp : y ∈ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j).support := by
    refine _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.2 ?_
    rw [hWI, ← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, hzl]
    exact fun f hf => Ideal.map_le_iff_le_comap.1 hI hf
  obtain ⟨_, _, _, _, _, _, _, hlast⟩ := hgood
  obtain ⟨n, hn⟩ := hlast y (specializes_refl y) hsupp
  by_cases hn' : n ∈ Set.range cidx
  · obtain ⟨D, rfl⟩ := hn'
    refine ⟨D, ?_⟩
    have hB : IsClosed ((R.tower W).B j (cidx D)) := by
      obtain ⟨_G, _hG, _h0, hall⟩ := R.tower_admissible W
      exact (hall j).2.2.2.2.2.2.2.1 (cidx D)
    have hZ : IsClosed (⇑ψ ⁻¹' (R.tower W).B j (cidx D)) := hB.preimage ψ.continuous
    show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ (⟨Q, hQ⟩ : PrimeSpectrum C).asIdeal
    simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal, dif_pos hex]
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.vanishingIdeal_le_iff_mem hZ ⟨Q, hQ⟩).2 hn
  · rw [hemp n hn'] at hn
    exact absurd hn (Set.notMem_empty _)

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.exists_columnIdeal_le_of_boundary : _root_.Desingularization.FunctorialResolution.LaurentCharts.BoundaryPrimesContainColumn.{u} := fun _k _ _s _j R W hX _ 𝔞 _r cidx hN hemp C hC Q _ hI hS =>
  exists_columnIdeal_le_of_boundary_prime R W hX 𝔞 cidx hN hemp C hC Q hI hS

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.columnIdeal_not_le_of_empty : _root_.Desingularization.FunctorialResolution.LaurentCharts.EmptyColumnIdealsAreTrivial.{u} := fun _k _ _s _j R W m hm C Q _ => columnIdeal_not_le_of_empty_column R W m hm C Q

end

end Desingularization.FunctorialResolution.LaurentCharts.EmptyColumnsAndZeroSets
