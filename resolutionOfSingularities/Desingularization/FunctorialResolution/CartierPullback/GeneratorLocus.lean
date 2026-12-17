import Desingularization.FunctorialResolution.CartierPullback.ComapIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

variable {W : Scheme.{u}} (L : W.IdealSheafData) (P : W.Opens) {R : Type u} [CommRing R] (ψ : R →+* Γ(W, P))

def generatorLocus (a : R) : W.Opens :=
  ⨆ V : {V : W.affineOpens // ∃ h : V.1 ≤ P, L.ideal V = Ideal.span {restrict h (ψ a)}}, V.1.1

theorem mem_generatorLocus {a : R} {w : W} : w ∈ generatorLocus L P ψ a ↔
    ∃ (V : W.affineOpens) (h : V.1 ≤ P), w ∈ V.1 ∧ L.ideal V = Ideal.span {restrict h (ψ a)} := by
  simp only [generatorLocus, Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, h, e⟩, hw⟩
    exact ⟨V, h, hw, e⟩
  · rintro ⟨V, h, hw, e⟩
    exact ⟨⟨V, h, e⟩, hw⟩

theorem generatorLocus_le (a : R) : generatorLocus L P ψ a ≤ P := by
  exact iSup_le fun ⟨_, h, _⟩ => h

variable {L}

theorem map_ideal_restrict {V V' : W.affineOpens} (h : V'.1 ≤ V.1) : (L.ideal V).map (restrict h) = L.ideal V' := by
  exact L.map_ideal (U := V') (V := V) h

theorem ideal_eq_span_restrict {V V' : W.affineOpens} (h : V'.1 ≤ V.1) {x : Γ(W, V.1)}
    (e : L.ideal V = Ideal.span {x}) : L.ideal V' = Ideal.span {restrict h x} := by
  rw [← map_ideal_restrict h, e, Ideal.map_span, Set.image_singleton]

theorem map_restrict_map_germ {V V' : W.Opens} (h : V' ≤ V) (w : W) (hw : w ∈ V') (K : Ideal Γ(W, V)) :
    (K.map (restrict h)).map (W.presheaf.germ V' w hw).hom = K.map (W.presheaf.germ V w (h hw)).hom := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun s => germ_restrict h w hw s

variable {P ψ}

theorem basicOpen_le_generatorLocus {V : W.affineOpens} (hVP : V.1 ≤ P) {y : Γ(W, V.1)}
    (hy : L.ideal V = Ideal.span {y}) {a : R} {g : Γ(W, V.1)} (hg : restrict hVP (ψ a) = g * y) :
    W.basicOpen g ≤ generatorLocus L P ψ a := by
  have hD : W.basicOpen g ≤ V.1 := W.basicOpen_le g
  let D : W.affineOpens := W.affineBasicOpen g
  have hDV : D.1 ≤ V.1 := hD
  have hDP : D.1 ≤ P := hDV.trans hVP
  have hu : IsUnit (restrict hDV g) := W.toRingedSpace.isUnit_res_basicOpen g
  have hDspan : L.ideal D = Ideal.span {restrict hDP (ψ a)} := by
    rw [ideal_eq_span_restrict hDV hy, ← restrict_restrict hVP hDV, hg, map_mul,
      Ideal.span_singleton_mul_left_unit hu]
  exact le_iSup (fun V : {V : W.affineOpens // ∃ h : V.1 ≤ P, L.ideal V = Ideal.span {restrict h (ψ a)}} => V.1.1)
    ⟨D, hDP, hDspan⟩

private theorem map_germ_ideal_eq {V V' : W.affineOpens} (w : W) (hw : w ∈ V.1) (hw' : w ∈ V'.1) :
    (L.ideal V).map (W.presheaf.germ V.1 w hw).hom = (L.ideal V').map (W.presheaf.germ V'.1 w hw').hom := by
  obtain ⟨f, g, hfg, hwf⟩ := exists_basicOpen_le_affine_inter V.2 V'.2 w ⟨hw, hw'⟩
  let D : W.affineOpens := W.affineBasicOpen f
  have hDV : D.1 ≤ V.1 := W.basicOpen_le f
  have hDV' : D.1 ≤ V'.1 := fun y hy => W.basicOpen_le g (hfg ▸ hy)
  rw [← map_restrict_map_germ hDV w hwf, map_ideal_restrict hDV,
    ← map_ideal_restrict hDV', map_restrict_map_germ hDV' w hwf]

theorem ideal_eq_span_of_le_generatorLocus {Q : W.affineOpens} {a : R} (hQ : Q.1 ≤ generatorLocus L P ψ a) :
    L.ideal Q = Ideal.span {restrict (hQ.trans (generatorLocus_le L P ψ a)) (ψ a)} := by
  rw [Q.2.ideal_ext_iff]
  intro w hwQ
  obtain ⟨V, hVP, hwV, hV⟩ := (mem_generatorLocus L P ψ).mp (hQ hwQ)
  rw [map_germ_ideal_eq w hwQ hwV, hV, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton]
  congr 2
  exact (germ_restrict hVP w hwV (ψ a)).trans
    (germ_restrict (hQ.trans (generatorLocus_le L P ψ a)) w hwQ (ψ a)).symm

theorem mem_nonZeroDivisors_of_span_singleton (hEC : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) {Q : W.affineOpens} {x : Γ(W, Q.1)}
    (e : L.ideal Q = Ideal.span {x}) : x ∈ nonZeroDivisors Γ(W, Q.1) := by
  have key : ∀ z : Γ(W, Q.1), z * x = 0 → z = 0 := by
    intro z hz
    refine ext_of_germ z 0 fun w hw => ?_
    obtain ⟨U, f, hwU, hf, hUf⟩ := hEC w
    have hspan := map_germ_ideal_eq (L := L) w hw hwU
    rw [e, hUf, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hspan
    have hmem : W.presheaf.germ U.1 w hwU f ∈ Ideal.span {W.presheaf.germ Q.1 w hw x} := by
      rw [hspan]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hmem
    have hfn := germ_mem_nonZeroDivisors U.2 hf w hwU
    have h0 : W.presheaf.germ Q.1 w hw z * W.presheaf.germ U.1 w hwU f = 0 := by
      rw [← hv, mul_left_comm, ← map_mul, hz, map_zero, mul_zero]
    rw [map_zero]
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hfn).mp h0
  exact mem_nonZeroDivisors_iff.mpr ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩

theorem exists_mul_of_span_singleton {V : W.affineOpens} (hVP : V.1 ≤ P) {IA : Ideal R}
    (hL : L.ideal V = Ideal.map ((restrict hVP).comp ψ) IA) {x : Γ(W, V.1)} (e : L.ideal V = Ideal.span {x})
    {c : R} (hc : c ∈ IA) : ∃ g, restrict hVP (ψ c) = g * x := by
  have hmem : restrict hVP (ψ c) ∈ Ideal.span {x} := by
    rw [← e, hL]
    exact Ideal.mem_map_of_mem ((restrict hVP).comp ψ) hc
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨g, hg.symm⟩

theorem exists_mem_generatorLocus (hEC : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) {IA : Ideal R}
    (hL : ∀ (V : W.affineOpens) (h : V.1 ≤ P), L.ideal V = Ideal.map ((restrict h).comp ψ) IA)
    {G : Finset R} (hG : Ideal.span (G : Set R) = IA) {w : W} (hw : w ∈ P) :
    ∃ a ∈ G, w ∈ generatorLocus L P ψ a := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  obtain ⟨U, f, hwU, -, hUf⟩ := hEC w
  obtain ⟨f', hf'le, hwf'⟩ := U.2.exists_basicOpen_le (V := P) ⟨w, hw⟩ hwU
  let V : W.affineOpens := W.affineBasicOpen f'
  have hVU : V.1 ≤ U.1 := W.basicOpen_le f'
  have hVP : V.1 ≤ P := hf'le
  have hwV : w ∈ V.1 := hwf'
  have hy : L.ideal V = Ideal.span {restrict hVU f} := ideal_eq_span_restrict hVU hUf
  have hnzd := mem_nonZeroDivisors_of_span_singleton hEC hy
  let 𝔭 : Ideal Γ(W, V.1) :=
    (IsLocalRing.maximalIdeal (W.presheaf.stalk w)).comap (W.presheaf.germ V.1 w hwV).hom
  have hle : L.ideal V ≤ 𝔭 * Ideal.span {restrict hVU f} := by
    rw [hL V hVP, ← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, hg⟩ := exists_mul_of_span_singleton hVP (hL V hVP) hy (c := a)
      (hG ▸ Ideal.subset_span ha)
    rw [RingHom.comp_apply, hg]
    refine Ideal.mul_mem_mul ?_ (Ideal.mem_span_singleton_self _)
    change W.presheaf.germ V.1 w hwV g ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon a (Finset.mem_coe.mp ha)
      (basicOpen_le_generatorLocus hVP hy hg ((W.mem_basicOpen g w hwV).mpr hu))
  obtain ⟨p, hp, hpy⟩ := Ideal.mem_mul_span_singleton.mp (hle (hy ▸ Ideal.mem_span_singleton_self _))
  have h0 : (p - 1) * restrict hVU f = 0 := by rw [sub_mul, hpy, one_mul, sub_self]
  have hp1 : p = 1 := sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hnzd).mp h0)
  rw [hp1] at hp
  change W.presheaf.germ V.1 w hwV 1 ∈ IsLocalRing.maximalIdeal _ at hp
  rw [map_one] at hp
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr hp)

theorem isPrincipalCover_generatorLocus (hEC : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) {IA : Ideal R}
    (hL : ∀ (V : W.affineOpens) (h : V.1 ≤ P), L.ideal V = Ideal.map ((restrict h).comp ψ) IA)
    {G : Finset R} (hG : Ideal.span (G : Set R) = IA) (haff : ∀ a ∈ G, IsAffineOpen (generatorLocus L P ψ a)) :
    IsPrincipalCover P ψ IA G (generatorLocus L P ψ) := by
  have hspan : ∀ a (ha : a ∈ G), L.ideal ⟨generatorLocus L P ψ a, haff a ha⟩ =
      Ideal.span {restrict (generatorLocus_le L P ψ a) (ψ a)} := fun a ha =>
    ideal_eq_span_of_le_generatorLocus (Q := ⟨generatorLocus L P ψ a, haff a ha⟩) le_rfl
  exact
    { mem_ideal := fun a ha => hG ▸ Ideal.subset_span (Finset.mem_coe.mpr ha)
      isAffineOpen := haff
      le := fun a _ => generatorLocus_le L P ψ a
      covers := fun w hw => exists_mem_generatorLocus hEC hL hG hw
      mem_nonZeroDivisors := fun a ha => mem_nonZeroDivisors_of_span_singleton hEC (hspan a ha)
      dvd := fun a ha c hc =>
        exists_mul_of_span_singleton (V := ⟨generatorLocus L P ψ a, haff a ha⟩)
          (generatorLocus_le L P ψ a) (hL _ _) (hspan a ha) hc
      basicOpen_le := fun a _ b hb g hg =>
        basicOpen_le_generatorLocus (V := ⟨generatorLocus L P ψ b, haff b hb⟩)
          (generatorLocus_le L P ψ b) (hspan b hb) hg }

end Desingularization.FunctorialResolution.CartierPullback
