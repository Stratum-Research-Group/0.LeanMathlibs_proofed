import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.VanishingOnNonvanishingLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

variable {W : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_extension_of_nonvanishingLocus (L : W.IdealSheafData) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (n : ℕ) {s : Γ(W, ⊤)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) ⊤) (c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) ⊤ s)) (z : W) :
    ∃ (U : W.affineOpens) (h : Γ(W, U.1)) (k : ℕ), z ∈ U.1 ∧ (L ^ n).ideal U = Ideal.span {h} ∧
      W.presheaf.map (homOfLE le_top).op s ∈ Ideal.span {h} ∧
      ∀ K, k ≤ K → ∃ t : Γ(W, U.1), t ∈ Ideal.span {h ^ K} ∧
        ∀ y (hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) ⊤ s) (hyU : y ∈ U.1),
          W.presheaf.germ U.1 y hyU t = W.presheaf.germ ⊤ y trivial s ^ K * W.presheaf.germ _ y hyO c := by
  obtain ⟨U, hUV, h, u, hzU, hLn, -, hsu, hD, hD'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow L hL n hs z trivial
  have hDU : W.basicOpen u ≤ U.1 := W.basicOpen_le u
  have hloc := U.2.isLocalization_basicOpen u
  obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ :=
    IsLocalization.surj (Submonoid.powers u) (W.presheaf.map (homOfLE hD).op c)
  have hb' : W.presheaf.map (homOfLE hD).op c * W.presheaf.map (homOfLE hDU).op (u ^ k) =
      W.presheaf.map (homOfLE hDU).op b := hb
  refine ⟨U, h, k, hzU, hLn, ?_, fun K hK => ⟨h ^ K * u ^ (K - k) * b, ?_, ?_⟩⟩
  · exact Ideal.mem_span_singleton'.mpr ⟨u, hsu.symm⟩
  · exact Ideal.mem_span_singleton'.mpr ⟨u ^ (K - k) * b, by ring⟩
  · intro y hyO hyU
    have hyD : y ∈ W.basicOpen u := hD' ⟨hyO, hyU⟩
    have e1 : W.presheaf.germ U.1 y hyU b =
        W.presheaf.germ _ y hyO c * W.presheaf.germ U.1 y hyU u ^ k := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE hDU y hyD b, ← hb', map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_pow]
    have e2 : W.presheaf.germ ⊤ y trivial s =
        W.presheaf.germ U.1 y hyU u * W.presheaf.germ U.1 y hyU h := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE hUV y hyU s, hsu, map_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [map_mul, map_mul, map_pow, map_pow, e1, e2, Nat.add_sub_cancel_left]
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalExtension
