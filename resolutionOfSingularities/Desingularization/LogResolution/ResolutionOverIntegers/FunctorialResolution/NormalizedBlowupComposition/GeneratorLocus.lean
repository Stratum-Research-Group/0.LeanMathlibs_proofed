import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

variable {W : Scheme.{u}} (L : W.IdealSheafData) (P : W.Opens) {R : Type u} [CommRing R] (ψ : R →+* Γ(W, P))

def generatorLocus (a : R) : W.Opens :=
  ⨆ V : {V : W.affineOpens // ∃ h : V.1 ≤ P, L.ideal V = Ideal.span {restrict h (ψ a)}}, V.1.1

theorem mem_generatorLocus_iff {a : R} {w : W} : w ∈ generatorLocus L P ψ a ↔
    ∃ (V : W.affineOpens) (h : V.1 ≤ P), w ∈ V.1 ∧ L.ideal V = Ideal.span {restrict h (ψ a)} := by
  unfold generatorLocus
  rw [TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, h, e⟩, hw⟩
    exact ⟨V, h, hw, e⟩
  · rintro ⟨V, h, hw, e⟩
    exact ⟨⟨V, h, e⟩, hw⟩

theorem generatorLocus_le (a : R) : generatorLocus L P ψ a ≤ P := by
  intro w hw
  obtain ⟨V, h, hw, -⟩ := (mem_generatorLocus_iff L P ψ).1 hw
  exact h hw

variable {L}

theorem map_restrict_ideal {V V' : W.affineOpens} (h : V'.1 ≤ V.1) : (L.ideal V).map (restrict h) = L.ideal V' :=
  L.map_ideal (U := V') (V := V) h

theorem ideal_eq_span_restrict {V V' : W.affineOpens} (h : V'.1 ≤ V.1) {x : Γ(W, V.1)}
    (e : L.ideal V = Ideal.span {x}) : L.ideal V' = Ideal.span {restrict h x} := by
  rw [← map_restrict_ideal h, e, Ideal.map_span, Set.image_singleton]

theorem map_germ_map_restrict {V V' : W.Opens} (h : V' ≤ V) (w : W) (hw : w ∈ V') (K : Ideal Γ(W, V)) :
    (K.map (restrict h)).map (W.presheaf.germ V' w hw).hom = K.map (W.presheaf.germ V w (h hw)).hom := by
  rw [Ideal.map_map]
  congr 1
  ext s
  exact germ_restrict h w hw s

variable {P ψ}

theorem basicOpen_le_generatorLocus {V : W.affineOpens} (hVP : V.1 ≤ P) {y : Γ(W, V.1)}
    (hy : L.ideal V = Ideal.span {y}) {a : R} {g : Γ(W, V.1)} (hg : restrict hVP (ψ a) = g * y) :
    W.basicOpen g ≤ generatorLocus L P ψ a := by
  intro w hw
  have hD : IsAffineOpen (W.basicOpen g) := V.2.basicOpen g
  have hDV : W.basicOpen g ≤ V.1 := W.basicOpen_le g
  refine (mem_generatorLocus_iff L P ψ).2 ⟨⟨_, hD⟩, hDV.trans hVP, hw, ?_⟩
  have := V.2.isLocalization_basicOpen g
  have hu : IsUnit (restrict hDV g) := IsLocalization.Away.algebraMap_isUnit g
  rw [ideal_eq_span_restrict (V := V) (V' := ⟨_, hD⟩) hDV hy, ← restrict_restrict hVP hDV, hg, map_mul,
    Ideal.span_singleton_mul_left_unit hu]

theorem ideal_eq_span_of_le_generatorLocus {Q : W.affineOpens} {a : R} (hQ : Q.1 ≤ generatorLocus L P ψ a) :
    L.ideal Q = Ideal.span {restrict (hQ.trans (generatorLocus_le L P ψ a)) (ψ a)} := by
  rw [Q.2.ideal_ext_iff]
  intro w hwQ
  obtain ⟨V, hVP, hwV, hV⟩ := (mem_generatorLocus_iff L P ψ).1 (hQ hwQ)
  obtain ⟨f, g, hfg, hwf⟩ := exists_basicOpen_le_affine_inter Q.2 V.2 w ⟨hwQ, hwV⟩
  have hBasicOpenLe : W.basicOpen f ≤ Q.1 := W.basicOpen_le f
  have hDV : W.basicOpen f ≤ V.1 := hfg ▸ W.basicOpen_le g
  let D : W.affineOpens := ⟨_, Q.2.basicOpen f⟩
  rw [← map_germ_map_restrict hBasicOpenLe w hwf, map_restrict_ideal (V := Q) (V' := D) hBasicOpenLe,
    ideal_eq_span_restrict (V := V) (V' := D) hDV hV, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, germ_restrict, germ_restrict, germ_restrict]

theorem mem_nonZeroDivisors_of_ideal_eq_span (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) {Q : W.affineOpens} {x : Γ(W, Q.1)}
    (e : L.ideal Q = Ideal.span {x}) : x ∈ nonZeroDivisors Γ(W, Q.1) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  apply ext_of_germ_eq
  intro w hw
  rw [map_zero]
  obtain ⟨V', e', hwV', he', hV'⟩ := hEC w
  obtain ⟨f, g, hfg, hwf⟩ := exists_basicOpen_le_affine_inter Q.2 V'.2 w ⟨hw, hwV'⟩
  have hBasicOpenLe : W.basicOpen g ≤ Q.1 := hfg ▸ W.basicOpen_le f
  have hDV : W.basicOpen g ≤ V'.1 := W.basicOpen_le g
  let D : W.affineOpens := ⟨_, V'.2.basicOpen g⟩
  have h1 := ideal_eq_span_restrict (V := V') (V' := D) hDV hV'
  have h2 := ideal_eq_span_restrict (V := Q) (V' := D) hBasicOpenLe e
  have hnz : restrict hDV e' ∈ nonZeroDivisors Γ(W, W.basicOpen g) := by
    have := V'.2.isLocalization_basicOpen g
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g) _ he'
  have hmem : restrict hDV e' ∈ Ideal.span {restrict hBasicOpenLe x} := by
    rw [← h2, h1]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hz : restrict hBasicOpenLe y * restrict hDV e' = 0 := by
    rw [← hc, mul_left_comm, ← map_mul, hy, map_zero, mul_zero]
  have h0 := mem_nonZeroDivisors_iff_right.1 hnz _ hz
  have hwg : w ∈ W.basicOpen g := hfg ▸ hwf
  rw [← germ_restrict hBasicOpenLe w hwg, h0, map_zero]

theorem exists_restrict_eq_mul_of_mem {V : W.affineOpens} (hVP : V.1 ≤ P) {IA : Ideal R}
    (hL : L.ideal V = Ideal.map ((restrict hVP).comp ψ) IA) {x : Γ(W, V.1)} (e : L.ideal V = Ideal.span {x})
    {c : R} (hc : c ∈ IA) : ∃ g, restrict hVP (ψ c) = g * x := by
  have h : restrict hVP (ψ c) ∈ L.ideal V := hL ▸ Ideal.mem_map_of_mem ((restrict hVP).comp ψ) hc
  rw [e] at h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨g, hg.symm⟩

theorem exists_mem_generatorLocus (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) {IA : Ideal R}
    (hL : ∀ (V : W.affineOpens) (h : V.1 ≤ P), L.ideal V = Ideal.map ((restrict h).comp ψ) IA)
    {G : Finset R} (hG : Ideal.span (G : Set R) = IA) {w : W} (hw : w ∈ P) :
    ∃ a ∈ G, w ∈ generatorLocus L P ψ a := by
  obtain ⟨V', e', hwV', he', hV'⟩ := hEC w
  obtain ⟨r, hrP, hwr⟩ := V'.2.exists_basicOpen_le (V := P) ⟨w, hw⟩ hwV'
  let D : W.affineOpens := ⟨_, V'.2.basicOpen r⟩
  have hDV : W.basicOpen r ≤ V'.1 := W.basicOpen_le r
  have hD := ideal_eq_span_restrict (V := V') (V' := D) hDV hV'
  have hnz : restrict hDV e' ∈ nonZeroDivisors Γ(W, W.basicOpen r) := by
    have := V'.2.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) _ he'
  have hy : ∀ c ∈ G, ∃ y, restrict hrP (ψ c) = y * restrict hDV e' := fun c hc =>
    exists_restrict_eq_mul_of_mem (V := D) hrP (hL D hrP) hD (hG ▸ Ideal.subset_span hc)
  by_contra hne
  push Not at hne
  choose y hy using hy
  have hnu : ∀ c (hc : c ∈ G),
      W.presheaf.germ _ w hwr (y c hc) ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
    intro c hc
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hwy : w ∈ W.basicOpen (y c hc) := (W.mem_basicOpen _ w hwr).2 hu
    exact hne c hc (basicOpen_le_generatorLocus (V := D) hrP hD (hy c hc) hwy)
  have he : restrict hDV e' ∈ Ideal.map ((restrict hrP).comp ψ) IA := by
    rw [← hL D hrP, hD]
    exact Ideal.mem_span_singleton_self _
  have hle : Ideal.map (W.presheaf.germ _ w hwr).hom (Ideal.map ((restrict hrP).comp ψ) IA) ≤
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) *
        Ideal.span {(W.presheaf.germ _ w hwr).hom (restrict hDV e')} := by
    rw [← hG, Ideal.map_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rw [RingHom.comp_apply, hy c hc, map_mul]
    exact Ideal.mul_mem_mul (hnu c hc) (Ideal.mem_span_singleton_self _)
  obtain ⟨μ, hμ, hμe⟩ := Ideal.mem_mul_span_singleton.1 (hle (Ideal.mem_map_of_mem _ he))
  have hγnz := germ_mem_nonZeroDivisors D.2 hnz w hwr
  have h0 : (1 - μ) * (W.presheaf.germ _ w hwr).hom (restrict hDV e') = 0 := by
    rw [sub_mul, one_mul, hμe, sub_self]
  have h1 := mem_nonZeroDivisors_iff_right.1 hγnz _ h0
  rw [sub_eq_zero] at h1
  rw [← h1, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hμ
  exact hμ isUnit_one

theorem isPrincipalChartCover_generatorLocus (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) {IA : Ideal R}
    (hL : ∀ (V : W.affineOpens) (h : V.1 ≤ P), L.ideal V = Ideal.map ((restrict h).comp ψ) IA)
    {G : Finset R} (hG : Ideal.span (G : Set R) = IA) (haff : ∀ a ∈ G, IsAffineOpen (generatorLocus L P ψ a)) :
    IsPrincipalChartCover P ψ IA G (generatorLocus L P ψ) where
  hG a ha := hG ▸ Ideal.subset_span ha
  hO := haff
  hle a _ := generatorLocus_le L P ψ a
  hcov w hw := exists_mem_generatorLocus hEC hL hG hw
  hnzd a ha := mem_nonZeroDivisors_of_ideal_eq_span hEC (ideal_eq_span_of_le_generatorLocus (Q := ⟨_, haff a ha⟩) le_rfl)
  hdiv a ha c hc := exists_restrict_eq_mul_of_mem (V := ⟨_, haff a ha⟩) (generatorLocus_le L P ψ a) (hL ⟨_, haff a ha⟩ _)
    (ideal_eq_span_of_le_generatorLocus (Q := ⟨_, haff a ha⟩) le_rfl) hc
  hbo a ha b hb g hg := basicOpen_le_generatorLocus (V := ⟨_, haff b hb⟩) (generatorLocus_le L P ψ b)
    (ideal_eq_span_of_le_generatorLocus (Q := ⟨_, haff b hb⟩) le_rfl) hg

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
