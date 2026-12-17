import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.QuasiSeparatedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.LocalSectionExtension
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_local_section_extension {W : Scheme.{u}} (H J : W.IdealSheafData) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor H) (k : ℕ) {V : W.Opens}
    {τ : Γ(W, V)} (hτ : τ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (H ^ k) V) {c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ)}
    (hc : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ)) (z : W) (hz : z ∈ V) :
    ∃ (U : W.affineOpens) (hUV : U.1 ≤ V) (h : Γ(W, U.1)) (k' : ℕ), z ∈ U.1 ∧ (H ^ k).ideal U = Ideal.span {h} ∧
      W.presheaf.map (homOfLE hUV).op τ ∈ Ideal.span {h} ∧
      ∀ K, k' ≤ K → ∃ t : Γ(W, U.1), t ∈ Ideal.span {h ^ K} * J.ideal U ∧
        ∀ y (hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ) (hyU : y ∈ U.1),
          W.presheaf.germ U.1 y hyU t = W.presheaf.germ V y (hUV hyU) τ ^ K * W.presheaf.germ _ y hyO c := by
  obtain ⟨U, hUV, h, u, hzU, hLn, -, hsu, hD, hD'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow H hH k hτ z hz
  have hDU : W.basicOpen u ≤ U.1 := W.basicOpen_le u
  have hloc := U.2.isLocalization_basicOpen u
  have hcD := hc (W.affineBasicOpen u) hD
  rw [← J.map_ideal_basicOpen U u] at hcD
  have hcD' : W.presheaf.map (homOfLE hD).op c ∈
      (J.ideal U).map (algebraMap Γ(W, U.1) Γ(W, W.basicOpen u)) := hcD
  obtain ⟨⟨⟨b, hbJ⟩, ⟨_, k', rfl⟩⟩, hb⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) _).mp hcD'
  have hb' : W.presheaf.map (homOfLE hD).op c * W.presheaf.map (homOfLE hDU).op (u ^ k') =
      W.presheaf.map (homOfLE hDU).op b := hb
  refine ⟨U, hUV, h, k', hzU, hLn, ?_, fun K hK => ⟨h ^ K * (u ^ (K - k') * b), ?_, ?_⟩⟩
  · exact Ideal.mem_span_singleton'.mpr ⟨u, hsu.symm⟩
  · exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_left _ _ hbJ)
  · intro y hyO hyU
    have hyD : y ∈ W.basicOpen u := hD' ⟨hyO, hyU⟩
    have e1 : W.presheaf.germ U.1 y hyU b =
        W.presheaf.germ _ y hyO c * W.presheaf.germ U.1 y hyU u ^ k' := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE hDU y hyD b, ← hb', map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_pow]
    have e2 : W.presheaf.germ V y (hUV hyU) τ =
        W.presheaf.germ U.1 y hyU u * W.presheaf.germ U.1 y hyU h := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE hUV y hyU τ, hsu, map_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [map_mul, map_mul, map_pow, map_pow, e1, e2, Nat.add_sub_cancel_left]
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.LocalSectionExtension
