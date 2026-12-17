import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.CompositionOfAmpleMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.LocalSectionExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.VanishingOnNonvanishingLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtension
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_section_extension_of_compact {W : Scheme.{u}} (H J : W.IdealSheafData) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor H) (k : ℕ) (hk : 1 ≤ k)
    {V : W.Opens} (hVc : IsCompact (V : Set W)) (hVq : IsQuasiSeparated (V : Set W))
    {τ : Γ(W, V)} (hτ : τ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (H ^ k) V) {c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ)}
    (hc : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ)) :
    ∃ q : ℕ, ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (J * H ^ (k * q)) V,
      W.presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le (H ^ k) V τ)).op t =
        W.presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le (H ^ k) V τ)).op τ ^ q * c := by
  classical
  have key := fun z : V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_local_section_extension H J hH k hτ hc z.1 z.2
  choose U hUV h k' hzU hLn hτh ht using key
  obtain ⟨F, hF⟩ := hVc.elim_finite_subcover (fun z : V => ((U z).1 : Set W))
    (fun z => (U z).1.2) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hzU ⟨y, hy⟩⟩)
  let ι := {z // z ∈ F}
  set K := F.sup k' with hK
  have hT : ∀ i : ι, ∃ t : Γ(W, (U i.1).1), t ∈ Ideal.span {h i.1 ^ K} * J.ideal (U i.1) ∧
      ∀ y (hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ) (hyU : y ∈ (U i.1).1),
        W.presheaf.germ (U i.1).1 y hyU t =
          W.presheaf.germ V y (hUV i.1 hyU) τ ^ K * W.presheaf.germ _ y hyO c :=
    fun i => ht i.1 K (Finset.le_sup i.2)
  choose T hTmem hTg using hT
  have hcomp : ∀ p : ι × ι, ∃ e : ℕ, ∀ y (hy1 : y ∈ (U p.1.1).1) (hy2 : y ∈ (U p.2.1).1),
      W.presheaf.germ V y (hUV p.1.1 hy1) τ ^ e *
        (W.presheaf.germ _ y hy1 (T p.1) - W.presheaf.germ _ y hy2 (T p.2)) = 0 := by
    rintro ⟨i, j⟩
    let V' : W.Opens := (U i.1).1 ⊓ (U j.1).1
    have hVc' : IsCompact (V' : Set W) := hVq _ _ (hUV i.1) (U i.1).1.2 (U i.1).2.isCompact (hUV j.1)
      (U j.1).1.2 (U j.1).2.isCompact
    have h1 : V' ≤ (U i.1).1 := inf_le_left
    have h2 : V' ≤ (U j.1).1 := inf_le_right
    have h3 : V' ≤ V := h1.trans (hUV i.1)
    let r : Γ(W, V') := W.presheaf.map (homOfLE h1).op (T i) - W.presheaf.map (homOfLE h2).op (T j)
    have hs' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections (H ^ k) h3 hτ
    have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le (H ^ k) V' (W.presheaf.map (homOfLE h3).op τ)
    have hr : W.presheaf.map (homOfLE hle).op r = 0 := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq _ _ fun y hy => ?_
      have hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.nonvanishingLocus_map_le (H ^ k) h3 τ hy
      rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, hTg i y hyO, hTg j y hyO, sub_self]
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mul_eq_zero_of_zero_on_nonvanishingLocus W H hH k V' hk hVc' _ r hs' hle hr
    refine ⟨e, fun y hy1 hy2 => ?_⟩
    have := congrArg (W.presheaf.germ V' y (show y ∈ V' from ⟨hy1, hy2⟩)) he
    rw [map_mul, map_pow, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE] at this
    exact this
  choose e he using hcomp
  set E := Finset.univ.sup e with hE
  let σ : ∀ i : ι, Γ(W, (U i.1).1) := fun i => W.presheaf.map (homOfLE (hUV i.1)).op τ ^ E * T i
  have hσg : ∀ (i : ι) y (hy : y ∈ (U i.1).1),
      W.presheaf.germ _ y hy (σ i) = W.presheaf.germ V y (hUV i.1 hy) τ ^ E * W.presheaf.germ _ y hy (T i) := by
    intro i y hy
    simp only [σ]
    rw [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE]
  have hcompat : TopCat.Presheaf.IsCompatible W.sheaf.1 (fun i : ι => (U i.1).1) σ := by
    intro i j
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq _ _ fun y hy => ?_
    have hy1 : y ∈ (U i.1).1 := hy.1
    have hy2 : y ∈ (U j.1).1 := hy.2
    show W.presheaf.germ _ y hy (W.presheaf.map _ (σ i)) = W.presheaf.germ _ y hy (W.presheaf.map _ (σ j))
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hσg i y hy1, hσg j y hy2]
    have hle : e (i, j) ≤ E := Finset.le_sup (Finset.mem_univ _)
    have h0 := he (i, j) y hy1 hy2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [hm, pow_add]
    linear_combination (W.presheaf.germ V y (hUV i.1 hy1) τ) ^ m * h0
  obtain ⟨t0, htσ0, -⟩ := TopCat.Sheaf.existsUnique_gluing' W.sheaf (fun i : ι => (U i.1).1) V
    (fun i => homOfLE (hUV i.1)) (fun y hy => by
      obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hF hy)
      exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hyz⟩) σ hcompat
  obtain ⟨t, htσ⟩ : ∃ t : Γ(W, V), ∀ i : ι,
      W.presheaf.map (homOfLE (hUV i.1)).op t = σ i := ⟨t0, htσ0⟩
  refine ⟨K + E, t, ?_, ?_⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_idealSections_of_local _ t fun z hz => ?_
    obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp (hF hz)
    refine ⟨U i, hzi, hUV i, ?_⟩
    have e1 : W.presheaf.map (homOfLE (hUV i)).op t = σ ⟨i, hiF⟩ := htσ ⟨i, hiF⟩
    rw [e1]
    have hpow : (H ^ (k * (K + E))).ideal (U i) = Ideal.span {h i ^ (E + K)} := by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_mul, ← Pi.pow_apply (f := H.ideal),
        ← Scheme.IdealSheafData.ideal_pow, hLn, Ideal.span_singleton_pow, add_comm]
    have hmem : σ ⟨i, hiF⟩ ∈ Ideal.span {h i ^ E} * (Ideal.span {h i ^ K} * J.ideal (U i)) :=
      Ideal.mul_mem_mul (by rw [← Ideal.span_singleton_pow]; exact Ideal.pow_mem_pow (hτh i) E)
        (hTmem ⟨i, hiF⟩)
    rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, ← pow_add,
      mul_comm (Ideal.span {h i ^ (E + K)}) (J.ideal (U i))] at hmem
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hpow]
    exact hmem
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq _ _ fun y hyO => ?_
    obtain ⟨i, hiF, hyi⟩ := Set.mem_iUnion₂.mp (hF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le _ _ _ hyO))
    have e1 : W.presheaf.map (homOfLE (hUV i)).op t = σ ⟨i, hiF⟩ := htσ ⟨i, hiF⟩
    have e2 : W.presheaf.germ V y (hUV i hyi) t = W.presheaf.germ _ y hyi (σ ⟨i, hiF⟩) := by
      rw [← e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, e2]
    erw [hσg ⟨i, hiF⟩ y hyi]
    rw [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE]
    erw [hTg ⟨i, hiF⟩ y hyO hyi]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.pow_mem_ideal_sections {W : Scheme.{u}} {I : W.IdealSheafData} {V : W.Opens} {a : Γ(W, V)} (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V) :
    ∀ n : ℕ, a ^ n ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I ^ n) V
  | 0 => by rw [pow_zero, pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one V 1
  | n + 1 => by rw [pow_succ, pow_succ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul (pow_mem_ideal_sections ha n) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.section_extension_from_generator_locus : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtensionFromGeneratorLocus.{u} := by
  intro W V hVc hVq H J hH k τ hk hτ D hD hDe c hc
  subst hDe
  obtain ⟨q₁, T, hT, hTe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.exists_section_extension_of_compact H J hH k hk hVc hVq hτ hc
  refine ⟨q₁, fun q hq => ⟨τ ^ (q - q₁) * T, ?_, ?_⟩⟩
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.pow_mem_ideal_sections hτ (q - q₁)
    rw [← pow_mul] at h1
    have e : H ^ (k * (q - q₁)) * (J * H ^ (k * q₁)) = J * H ^ (k * q) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [Nat.add_sub_cancel_left]; ring
    exact e ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.mul_mem_idealSections_mul h1 hT
  · rw [map_mul, map_pow, hTe, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hq]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtension
