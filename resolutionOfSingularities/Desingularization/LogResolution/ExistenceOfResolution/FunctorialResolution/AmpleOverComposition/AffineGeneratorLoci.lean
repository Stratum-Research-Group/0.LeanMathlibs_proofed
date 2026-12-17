import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLoci
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow {W : Scheme.{u}} {L : W.IdealSheafData} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L ^ n) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isEffectiveCartier_pow W L hL n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_affine_generator_locus_of_ample_comp (hMul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusMul.{u}) (hCo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusComap.{u}) (hExt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtensionFromGeneratorLocus.{u})
    {Y X S : Scheme.{u}} (f : Y ⟶ X) (g : X ⟶ S) [QuasiCompact (f ≫ g)] [QuasiSeparated (f ≫ g)]
    (L : Y.IdealSheafData) (M : X.IdealSheafData)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple f L) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple g M) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M.comap f)) (y : Y) :
    ∃ (U : S.affineOpens) (K n q₀ : ℕ) (A : Y.Opens), 1 ≤ K ∧ 1 ≤ n ∧ y ∈ A ∧ IsAffineOpen A ∧
      A ≤ (f ≫ g) ⁻¹ᵁ U.1 ∧ ∀ q : ℕ, q₀ ≤ q →
        ∃ σ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n * M.comap f ^ (K * q)) ((f ≫ g) ⁻¹ᵁ U.1),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n * M.comap f ^ (K * q)) ((f ≫ g) ⁻¹ᵁ U.1) σ = A := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g.base (f.base y))) isOpen_univ
  obtain ⟨K, hK, t, ht, hxt, -, hXt⟩ := hM.2.2 ⟨U, hU⟩ (g ⁻¹ᵁ U) (f.base y) hxU le_rfl
  set Xt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (M ^ K) (g ⁻¹ᵁ U) t with hXtdef
  obtain ⟨n, hn, s, hs, hys, hsle, hsaff⟩ : ∃ n : ℕ, 1 ≤ n ∧ ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) (f ⁻¹ᵁ Xt),
      y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ Xt) s ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ Xt) s ≤ f ⁻¹ᵁ Xt ∧
        IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ Xt) s) := hL.2.2 ⟨Xt, hXt⟩ (f ⁻¹ᵁ Xt) y hxt le_rfl
  set F := M.comap f with hFdef
  set V : Y.Opens := (f ≫ g) ⁻¹ᵁ U with hVdef
  have hVe : V ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U) := fun z hz => hz
  have hMK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M ^ K) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hM.1 K
  have hMKf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((M ^ K).comap f) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_pow]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hF K
  obtain ⟨hτ, hτnv⟩ := hCo X Y f (M ^ K) hMK hMKf (g ⁻¹ᵁ U) V hVe t ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_pow] at hτ hτnv
  set τ := f.appLE (g ⁻¹ᵁ U) V hVe t with hτdef
  have hDV : f ⁻¹ᵁ Xt ≤ V := fun z hz => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le (M ^ K) (g ⁻¹ᵁ U) t hz
  have hDe : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (F ^ K) V τ = f ⁻¹ᵁ Xt := by rw [hτnv]; exact inf_eq_right.mpr hDV
  have hVc : IsCompact (V : Set Y) := (f ≫ g).isCompact_preimage hU.isCompact
  have hVq : IsQuasiSeparated (V : Set Y) := (f ≫ g).isQuasiSeparated_preimage hU.isQuasiSeparated
  obtain ⟨q₀, hq₀⟩ := hExt Y V hVc hVq F (L ^ n) hF K τ hK hτ (f ⁻¹ᵁ Xt) hDV hDe s hs
  refine ⟨⟨U, hU⟩, K, n, q₀ + 2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ Xt) s, hK, hn, hys, hsaff,
    hsle.trans hDV, fun q hq => ?_⟩
  obtain ⟨T, hT, hTe⟩ := hq₀ (q - 1) (by omega)
  have e : F ^ K * (L ^ n * F ^ (K * (q - 1))) = L ^ n * F ^ (K * q) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L ^ n * F ^ (K * (q - 1))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hL.1 n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hF _)
  refine ⟨τ * T, e ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul hτ hT, ?_⟩
  rw [← e, hMul Y _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hF K) hJ V τ T hτ hT, hDe, inf_comm,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict Y _ V (f ⁻¹ᵁ Xt) hDV T, hTe,
    mul_comm (Y.presheaf.map (homOfLE hDV).op τ ^ (q - 1)) s]
  have hτD : Y.presheaf.map (homOfLE hDV).op τ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (F ^ K) (f ⁻¹ᵁ Xt) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections _ hDV hτ
  obtain ⟨hτq, hτqnv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq Y F hF (f ⁻¹ᵁ Xt) K (q - 1) _ hK (by omega) hτD
  rw [hMul Y (L ^ n) (F ^ (K * (q - 1))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hL.1 n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hF _) (f ⁻¹ᵁ Xt) s _ hs hτq,
    hτqnv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict Y _ V (f ⁻¹ᵁ Xt) hDV τ, hDe, inf_idem]
  exact inf_eq_left.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le _ _ _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLoci
