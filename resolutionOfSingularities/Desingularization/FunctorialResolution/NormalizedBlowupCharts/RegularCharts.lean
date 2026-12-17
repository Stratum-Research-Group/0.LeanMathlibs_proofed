import Desingularization.FunctorialResolution.NormalizedBlowupCharts.AffineChartEquiv
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

variable {k : Type u} [Field k] {j : ℕ}

theorem isRegularLocalRing_of_ringEquiv {S S' : Type u} [CommRing S] [CommRing S'] (Φ : S ≃+* S') (P : Ideal S') [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.comap Φ))] : IsRegularLocalRing (Localization.AtPrime P) := by
  refine IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (M := (P.comap Φ).primeCompl) (T := P.primeCompl)
      (Localization.AtPrime (P.comap Φ)) (Localization.AtPrime P) Φ ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨Φ.symm x, by simpa [Ideal.primeCompl] using hx, by simp⟩

theorem isRegular_stalk_over_basicOpen [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (g : Γ(W.scheme, ⊤))
    (hg : g ∈ singularLocusIdeal R W) (y : (R.T W).stage j) (hy : (R.T W).toBase j y ∈ W.scheme.basicOpen g) :
    IsRegularLocalRing (((R.T W).stage j).presheaf.stalk y) := by
  by_contra h
  have hx : (R.T W).toBase j y ∈ R.singularImage W := ⟨y, h, rfl⟩
  have hz : (R.T W).toBase j y ∈ W.scheme.zeroLocus (U := ⊤) (singularLocusIdeal R W : Set Γ(W.scheme, ⊤)) := by
    rw [singularLocusIdeal, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    intro f hf
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp (hf hx) f (Set.mem_singleton f)
  exact (Scheme.mem_zeroLocus_iff _ _ _).mp hz g hg hy

theorem isRegular_chart_localization [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (𝔞 : Ideal Γ(W.scheme, ⊤))
    (hN : IsNormalizedTowerCenter R W 𝔞) (f : Γ(W.scheme, ⊤)) (hf : f ∈ 𝔞) (g : Γ(W.scheme, ⊤)) (hg : g ∈ singularLocusIdeal R W)
    (P : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f)) [P.IsPrime]
    (hgP : algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g ∉ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have := W.reduced
  have := W.locally_of_finite_type
  have : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  have := Desingularization.FunctorialResolution.NormalizedTower.stage_isReduced R W j
  have := Desingularization.FunctorialResolution.NormalizedTower.stage_isLocallyNoetherian R W j
  obtain ⟨N, ν, hfin, hnormN, hdense, hbl⟩ := hN
  obtain ⟨V', hV', Φ, hΦ⟩ := exists_affine_chart_ringEquiv (ν ≫ (R.T W).toBase j) 𝔞 hbl f hf
  let q : PrimeSpectrum Γ(N, V') := ⟨P.comap Φ, inferInstance⟩
  have hxV : hV'.fromSpec q ∈ V' := by
    rw [← SetLike.mem_coe, ← hV'.range_fromSpec]
    exact Set.mem_range_self q
  let x : V' := ⟨hV'.fromSpec q, hxV⟩
  have hq : hV'.primeIdealOf x = q :=
    hV'.fromSpec.isOpenEmbedding.injective (hV'.fromSpec_primeIdealOf x)
  have hxO : ν (x : N) ∈ (R.T W).toBase j ⁻¹ᵁ W.scheme.basicOpen g := by
    have hmem : (x : N) ∈ N.basicOpen ((ν ≫ (R.T W).toBase j).appLE ⊤ V' (by simp) g) := by
      show q ∈ hV'.fromSpec ⁻¹ᵁ N.basicOpen _
      rw [hV'.fromSpec_preimage_basicOpen]
      show Φ _ ∉ P
      rw [hΦ g]
      exact hgP
    have h2 := (Scheme.basicOpen_appLE (ν ≫ (R.T W).toBase j) V' ⊤ (by simp) g).le hmem
    exact h2.2
  have hiso : IsIso (ν ∣_ ((R.T W).toBase j ⁻¹ᵁ W.scheme.basicOpen g)) := by
    refine isIso_restrict_of_normal_stalks ν ⟨hfin, hnormN, hdense⟩ _ (fun y hy => ?_)
    have := isRegular_stalk_over_basicOpen R W g hg y hy
    exact ⟨inferInstance,
      Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩
  have : IsRegularLocalRing (N.presheaf.stalk (x : N)) :=
    Desingularization.FunctorialResolution.TowerAppend.isRegularLocalRing_of_isIso_restrict ν _ hiso _ hxO
      (isRegular_stalk_over_basicOpen R W g hg _ hxO)
  let : Algebra Γ(N, V') (N.presheaf.stalk (x : N)) := TopCat.Presheaf.algebra_section_stalk N.presheaf x
  have hloc := hV'.isLocalization_stalk x
  rw [hq] at hloc
  have : IsRegularLocalRing (Localization.AtPrime (P.comap Φ)) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv (P.comap Φ).primeCompl (N.presheaf.stalk (x : N))
        (Localization.AtPrime (P.comap Φ))).toRingEquiv
  exact isRegularLocalRing_of_ringEquiv Φ P

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
