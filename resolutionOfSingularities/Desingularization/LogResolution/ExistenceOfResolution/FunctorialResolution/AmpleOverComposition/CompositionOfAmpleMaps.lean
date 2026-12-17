import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.CompositionOfAmpleMaps
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_uniform_multiple {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (A : Z → Set Z)
    (hA : ∀ y, IsOpen (A y)) (hyA : ∀ y, y ∈ A y) (K q₀ : Z → ℕ) (hK : ∀ y, 1 ≤ K y) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ z : Z, ∃ y, z ∈ A y ∧ ∃ c, q₀ y ≤ c ∧ m = K y * c := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover A hA
    (fun z _ => Set.mem_iUnion.mpr ⟨z, hyA z⟩)
  have hP : ∀ s : Finset Z, 1 ≤ ∏ y ∈ s, K y := fun s =>
    (Finset.prod_pos (fun i _ => (hK i : 0 < K i)) : 0 < ∏ y ∈ s, K y)
  refine ⟨(∏ y ∈ t, K y) * (1 + ∑ y ∈ t, q₀ y), ?_, fun z => ?_⟩
  · have := hP t
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · obtain ⟨y, hy, hz⟩ : ∃ y ∈ t, z ∈ A y := by simpa using ht (Set.mem_univ z)
    refine ⟨y, hz, (∏ y' ∈ t.erase y, K y') * (1 + ∑ y ∈ t, q₀ y), ?_, ?_⟩
    · have h1 : q₀ y ≤ ∑ y ∈ t, q₀ y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy
      have h2 := hP (t.erase y)
      exact (show q₀ y ≤ 1 + ∑ y ∈ t, q₀ y by omega).trans (Nat.le_mul_of_pos_left _ h2)
    · rw [← mul_assoc, Finset.mul_prod_erase t K hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one {W : Scheme.{u}} (V : W.Opens) (a : Γ(W, V)) :
    a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (1 : W.IdealSheafData) V := by
  intro O hO
  show _ ∈ (⊤ : W.IdealSheafData).ideal O
  rw [Scheme.IdealSheafData.ideal_top]
  exact Submodule.mem_top

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.ample_composition_of (hMul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusMul.{u}) (hCo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusComap.{u}) (hExt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtensionFromGeneratorLocus.{u}) (hCB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLociFormBasis.{u})
    (hQS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.QuasiSeparatedOfAmpleOver.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleComposes.{u} := by
  intro Y X S _ f g L M hL hM hF
  have : QuasiCompact f := hL.2.1
  have : QuasiCompact g := hM.2.1
  have : QuasiSeparated f := hQS _ _ f L hL
  have : QuasiSeparated g := hQS _ _ g M hM
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  choose U K n q₀ A hK hn hyA hAaff hAV hσ using fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_affine_generator_locus_of_ample_comp hMul hCo hExt f g L M hL hM hF y
  obtain ⟨m, hm, hmz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_uniform_multiple (fun y => (A y : Set Y)) (fun y => (A y).isOpen) hyA K q₀ hK
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L * M.comap f ^ m) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul hL.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hF m)
  refine ⟨m, hm, hG, inferInstance, ?_⟩
  intro U' O w hwO hO
  have hVc : IsCompact (((f ≫ g) ⁻¹ᵁ U'.1 : Y.Opens) : Set Y) :=
    (f ≫ g).isCompact_preimage U'.2.isCompact
  have hVq := (f ≫ g).isQuasiSeparated_preimage U'.2.isQuasiSeparated
  refine hCB Y _ hG _ hVc hVq ?_ O w hwO hO
  intro z hz
  obtain ⟨y, hzA, c, hc, hmK⟩ := hmz z
  obtain ⟨σ, hσs, hσnv⟩ := hσ y (n y * c) (le_trans hc (Nat.le_mul_of_pos_left c (hn y)))
  have eG : L ^ n y * M.comap f ^ (K y * (n y * c)) = (L * M.comap f ^ m) ^ n y := by
    rw [hmK]; ring
  rw [eG] at hσs hσnv
  have hzU : (f ≫ g).base z ∈ U'.1 := hz
  have hzUy : (f ≫ g).base z ∈ (U y).1 := hAV y hzA
  obtain ⟨h, h', hhe, hzh⟩ := exists_basicOpen_le_affine_inter U'.2 (U y).2 _ ⟨hzU, hzUy⟩
  set V' : Y.Opens := (f ≫ g) ⁻¹ᵁ U'.1 with hV'def
  set N := n y with hNdef
  set G := L * M.comap f ^ m with hGdef
  set hh := (f ≫ g).app U'.1 h with hhdef
  set hh' := (f ≫ g).app (U y).1 h' with hh'def
  have hD1 : (f ≫ g) ⁻¹ᵁ S.basicOpen h = Y.basicOpen hh := Scheme.preimage_basicOpen (f ≫ g) h
  have hD2 : (f ≫ g) ⁻¹ᵁ S.basicOpen h' = Y.basicOpen hh' := Scheme.preimage_basicOpen (f ≫ g) h'
  have hDD : Y.basicOpen hh = Y.basicOpen hh' := by rw [← hD1, ← hD2, hhe]
  have hDV' : Y.basicOpen hh ≤ V' := Y.basicOpen_le hh
  have hDVy : Y.basicOpen hh ≤ (f ≫ g) ⁻¹ᵁ (U y).1 := hDD ▸ Y.basicOpen_le hh'
  have hcσ : Y.presheaf.map (homOfLE hDVy).op σ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (G ^ N) (Y.basicOpen hh) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections _ hDVy hσs
  have hh1 : hh ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections ((1 : Y.IdealSheafData) ^ 1) V' := by
    rw [pow_one]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one _ _
  have hDe : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((1 : Y.IdealSheafData) ^ 1) V' hh = Y.basicOpen hh := by
    rw [pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_one]
  obtain ⟨q₁, hq₁⟩ := hExt Y V' hVc hVq 1 (G ^ N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_one Y) 1 hh le_rfl hh1 _ hDV' hDe _ hcσ
  obtain ⟨T, hT, hTe⟩ := hq₁ (q₁ + 1) (by omega)
  rw [one_pow, mul_one] at hT
  have hGN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (G ^ N) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hG N
  have hpow : Y.presheaf.map (homOfLE hDV').op hh ^ (q₁ + 1) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (1 : Y.IdealSheafData) (Y.basicOpen hh) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one _ _
  have hbo : Y.basicOpen (Y.presheaf.map (homOfLE hDV').op hh ^ (q₁ + 1)) = Y.basicOpen hh := by
    rw [Scheme.basicOpen_pow _ _ (by omega), Scheme.basicOpen_res, inf_idem]
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V' (hh * T) = A y ⊓ Y.basicOpen hh := by
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V' (hh * T) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (1 * G ^ N) V' (hh * T) := by rw [one_mul]
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus 1 V' hh ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V' T :=
          hMul Y 1 (G ^ N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_one Y) hGN V' hh T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one _ _) hT
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) (Y.basicOpen hh) (Y.presheaf.map (homOfLE hDV').op T) := by
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict, inf_comm]
      _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (1 * G ^ N) (Y.basicOpen hh)
            (Y.presheaf.map (homOfLE hDV').op hh ^ (q₁ + 1) *
              Y.presheaf.map (homOfLE hDVy).op σ) := by
          rw [hTe, one_mul]
      _ = A y ⊓ Y.basicOpen hh := by
          rw [hMul Y 1 (G ^ N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_one Y) hGN _ _ _ hpow hcσ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_one, hbo, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict, hσnv, inf_comm,
            inf_assoc, inf_idem]
  refine ⟨N, hn y, hh * T, one_mul (G ^ N) ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one V' hh) hT, ?_, ?_⟩
  · rw [key]
    refine ⟨hzA, ?_⟩
    rw [← hD1]
    exact hzh
  · rw [key, hDD, ← Scheme.basicOpen_res Y hh' (homOfLE (hAV y)).op]
    exact (hAaff y).basicOpen _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.CompositionOfAmpleMaps
