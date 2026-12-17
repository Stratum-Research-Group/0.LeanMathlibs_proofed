import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.VanishingOnNonvanishingLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_global_extension_of_nonvanishingLocus : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionsOnNonvanishingLocusExtend.{u} := by
  intro W _ _ L hL n hn s hs c
  have key := fun z : W => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_extension_of_nonvanishingLocus L hL n hs c z
  choose U h k hzU hLn hsh ht using key
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z : W => ((U z).1 : Set W))
    (fun z => (U z).1.2) (fun y _ => Set.mem_iUnion.mpr ⟨y, hzU y⟩)
  let ι := {z // z ∈ F}
  set K := F.sup k with hK
  have hT : ∀ i : ι, ∃ t : Γ(W, (U i.1).1), t ∈ Ideal.span {h i.1 ^ K} ∧
      ∀ y (hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) ⊤ s) (hyU : y ∈ (U i.1).1),
        W.presheaf.germ (U i.1).1 y hyU t = W.presheaf.germ ⊤ y trivial s ^ K * W.presheaf.germ _ y hyO c :=
    fun i => ht i.1 K (Finset.le_sup i.2)
  choose T hTmem hTg using hT
  have hcomp : ∀ p : ι × ι, ∃ e : ℕ, ∀ y (hy1 : y ∈ (U p.1.1).1) (hy2 : y ∈ (U p.2.1).1),
      W.presheaf.germ ⊤ y trivial s ^ e *
        (W.presheaf.germ _ y hy1 (T p.1) - W.presheaf.germ _ y hy2 (T p.2)) = 0 := by
    rintro ⟨i, j⟩
    let V : W.Opens := (U i.1).1 ⊓ (U j.1).1
    have hVc : IsCompact (V : Set W) := QuasiSeparatedSpace.inter_isCompact _ _ (U i.1).1.2
      (U i.1).2.isCompact (U j.1).1.2 (U j.1).2.isCompact
    have h1 : V ≤ (U i.1).1 := inf_le_left
    have h2 : V ≤ (U j.1).1 := inf_le_right
    have h3 : V ≤ ⊤ := le_top
    let r : Γ(W, V) := W.presheaf.map (homOfLE h1).op (T i) - W.presheaf.map (homOfLE h2).op (T j)
    have hs' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections (L ^ n) h3 hs
    have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.nonvanishingLocus_le_open (L ^ n) V (W.presheaf.map (homOfLE h3).op s)
    have hr : W.presheaf.map (homOfLE hle).op r = 0 := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq _ _ fun y hy => ?_
      have hyV := hle hy
      have hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) ⊤ s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.nonvanishingLocus_map_le (L ^ n) h3 s hy
      rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, hTg i y hyO, hTg j y hyO, sub_self]
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mul_eq_zero_of_zero_on_nonvanishingLocus W L hL n V hn hVc _ r hs' hle hr
    refine ⟨e, fun y hy1 hy2 => ?_⟩
    have := congrArg (W.presheaf.germ V y (show y ∈ V from ⟨hy1, hy2⟩)) he
    rw [map_mul, map_pow, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE] at this
    exact this
  choose e he using hcomp
  set E := Finset.univ.sup e with hE
  let σ : ∀ i : ι, Γ(W, (U i.1).1) := fun i =>
    W.presheaf.map (homOfLE (le_top : (U i.1).1 ≤ ⊤)).op s ^ E * T i
  have hσg : ∀ (i : ι) y (hy : y ∈ (U i.1).1),
      W.presheaf.germ _ y hy (σ i) = W.presheaf.germ ⊤ y trivial s ^ E * W.presheaf.germ _ y hy (T i) := by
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
    linear_combination (W.presheaf.germ ⊤ y trivial s) ^ m * h0
  obtain ⟨t0, htσ0, -⟩ := TopCat.Sheaf.existsUnique_gluing' W.sheaf (fun i : ι => (U i.1).1) ⊤
    (fun i => homOfLE le_top) (fun y _ => by
      obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
      exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hyz⟩) σ hcompat
  obtain ⟨t, htσ⟩ : ∃ t : Γ(W, ⊤), ∀ i : ι,
      W.presheaf.map (homOfLE (le_top : (U i.1).1 ≤ ⊤)).op t = σ i := ⟨t0, htσ0⟩
  refine ⟨K + E, t, ?_, ?_⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_idealSections_of_local _ t fun z _ => ?_
    obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ z))
    refine ⟨U i, hzi, le_top, ?_⟩
    have e1 : W.presheaf.map (homOfLE (le_top : (U i).1 ≤ ⊤)).op t = σ ⟨i, hiF⟩ := htσ ⟨i, hiF⟩
    rw [e1]
    have hpow : (L ^ (n * (K + E))).ideal (U i) = Ideal.span {h i ^ (E + K)} := by
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_mul, ← Pi.pow_apply (f := L.ideal),
        ← Scheme.IdealSheafData.ideal_pow, hLn, Ideal.span_singleton_pow, add_comm]
    rw [hpow, pow_add, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hsh i) E)
      (hTmem ⟨i, hiF⟩)
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq _ _ fun y hyO => ?_
    obtain ⟨i, hiF, hyi⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
    have e1 : W.presheaf.map (homOfLE (le_top : (U i).1 ≤ ⊤)).op t = σ ⟨i, hiF⟩ := htσ ⟨i, hiF⟩
    have e2 : W.presheaf.germ ⊤ y trivial t = W.presheaf.germ _ y hyi (σ ⟨i, hiF⟩) := by
      rw [← e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, e2]
    erw [hσg ⟨i, hiF⟩ y hyi]
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, map_pow]
    erw [hTg ⟨i, hiF⟩ y hyO hyi]
    ring

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.sections_on_nonvanishingLocus_extend : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionsOnNonvanishingLocusExtend.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_global_extension_of_nonvanishingLocus

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GlobalExtension
