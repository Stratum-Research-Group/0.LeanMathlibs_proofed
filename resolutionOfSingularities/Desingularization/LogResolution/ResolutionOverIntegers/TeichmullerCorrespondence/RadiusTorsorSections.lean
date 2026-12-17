import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RadiusTorsorSpec
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem nonempty_quasiProjectiveSections_of_chart_cover {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {jj : ℕ} {F' : EquivariantBoundaryVariety k K' jj} {ι : Type u}
    (P : Finset ι) (hne : P.Nonempty) (s : ι → K')
    (hs0 : ∀ p ∈ P, s p ≠ 0) (hhom : ∀ p ∈ P, ∃ l, s p ∈ F'.G.pc l)
    (haff : ∀ p ∈ P, ∃ Ach, IsNormalAffineChart Ach ∧ F'.G.IsHomogeneous Ach ∧ spec Ach = {R | R ∈ F'.X ∧ ∀ q ∈ P, s q / s p ∈ R})
    (hcov : ∀ R ∈ F'.X, ∃ p ∈ P, ∀ q ∈ P, s q / s p ∈ R) : Nonempty (QuasiProjectiveSections F') := by
  classical
  let e : Fin P.card ≃ P := P.equivFin.symm
  have hc : P.card - 1 + 1 = P.card := Nat.sub_add_cancel hne.card_pos
  let f : Fin (P.card - 1 + 1) → ι := fun i => (e (Fin.cast hc i)).1
  have hf : ∀ i, f i ∈ P := fun i => (e (Fin.cast hc i)).2
  have hsurj : ∀ q ∈ P, ∃ i, f i = q := by
    intro q hq
    refine ⟨Fin.cast hc.symm (e.symm ⟨q, hq⟩), ?_⟩
    simp [f]
  have hall : ∀ (X : ι → Prop), (∀ l, X (f l)) ↔ ∀ q ∈ P, X q := by
    intro X
    constructor
    · intro h q hq
      obtain ⟨i, rfl⟩ := hsurj q hq
      exact h i
    · intro h l
      exact h _ (hf l)
  refine ⟨⟨P.card - 1, fun i => s (f i), fun i => hs0 _ (hf i), fun i => hhom _ (hf i),
    fun i => ?_, fun R hR => ?_⟩⟩
  · obtain ⟨A, h1, h2, h3⟩ := haff _ (hf i)
    refine ⟨A, h1, h2, ?_⟩
    rw [h3]
    ext R
    simp only [Set.mem_setOf_eq]
    rw [hall (fun q => s q / s (f i) ∈ R)]
  · obtain ⟨p, hp, h⟩ := hcov R hR
    obtain ⟨i, rfl⟩ := hsurj p hp
    exact ⟨i, (hall (fun q => s q / s (f i) ∈ R)).2 h⟩

section
variable {k : Type u} [CommRing k]

theorem nonempty_quasiProjectiveSections_radiusTorsorOfIdeals (hb : ChartAxioms k) (hg : GradingProperties k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k)
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (G : TorusGrading k K j) (V' : PointSpace k K)
    (N D : IdealSheaf k K) (r : ℕ) (hr : 0 < r) (hN : IsCoherentIdeal V' N) (hD : IsCoherentIdeal V' D)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (T : K')
    (hT : Transcendental K T) (hTK : IntermediateField.adjoin K {T} = ⊤) (F' : EquivariantBoundaryVariety k K' (j + 1))
    (hX : F'.X = radiusTorsorOfIdeals G V' N D r T) (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0))
    (hTd : T ∈ F'.G.pc (Fin.snoc 0 1))
    {M0 : ℕ} (t : Fin (M0 + 1) → K) (B : Fin (M0 + 1) → Subalgebra k K) (hne : ∀ a, t a ≠ 0)
    (hhom : ∀ a, IsHomogeneous G (t a)) (hch : ∀ a, IsNormalAffineChart (B a)) (hinv : ∀ a, G.IsHomogeneous (B a))
    (hsp : ∀ a, spec (B a) = {R | R ∈ V' ∧ ∀ l, t l / t a ∈ R}) (hcov : ∀ R ∈ V', ∃ a, ∀ l, t l / t a ∈ R) :
    Nonempty (QuasiProjectiveSections F') := by
  classical
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  let 𝒯 : Fin (M0 + 1) → Set K := fun a =>
    {g | g ∈ B a ∧ g ≠ 0 ∧ IsHomogeneous G g ∧ ∃ m₁ m₂, IsRadiusTorsorChartData G V' N D (away (B a) g) m₁ m₂}
  have hqc : ∀ a, ∃ T' ⊆ 𝒯 a, T'.Finite ∧ ∀ R ∈ spec (B a), (∃ f ∈ 𝒯 a, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
    fun a => hb.qc (hch a) (fun g hg => hg.1)
  choose T' hT'sub hT'fin hT'cov using hqc
  let P : Finset (Fin (M0 + 1) × K) :=
    Finset.univ.biUnion (fun a => (hT'fin a).toFinset.image (fun g => (a, g)))
  have hPmem : ∀ p, p ∈ P ↔ p.2 ∈ T' p.1 := by
    rintro ⟨a, g⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨b, g', hg', hbg⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbg
      exact hg'
    · intro h
      exact ⟨a, g, h, rfl⟩
  have h𝒯 : ∀ p ∈ P, p.2 ∈ 𝒯 p.1 := fun p hp => hT'sub p.1 ((hPmem p).1 hp)
  have hP : ∀ p ∈ P, p.2 ∈ B p.1 ∧ p.2 ≠ 0 := fun p hp => ⟨(h𝒯 p hp).1, (h𝒯 p hp).2.1⟩
  obtain ⟨n, hn⟩ := exists_pow_div_mul_mem_chart hb hne hch hsp P hP
  have covV : ∀ R ∈ V', ∀ baseChart n₁ n₂, IsRadiusTorsorChartData G V' N D baseChart n₁ n₂ → R ∈ spec baseChart →
      ∃ q ∈ P, R ∈ spec (away (B q.1) q.2) := by
    intro R hR baseChart n₁ n₂ hTD0 hRA0
    obtain ⟨b, hb'⟩ := hcov R hR
    have hRb : R ∈ spec (B b) := by rw [hsp b]; exact ⟨hR, hb'⟩
    obtain ⟨f, hfA, g, hgB, -, hgh, hUf, hUg, heq, hinvf⟩ :=
      hg.refine hTD0.1 (hch b) hTD0.2.1 (hinv b) hRA0 hRb
    obtain ⟨hc, hspec⟩ := hb.away_chart hTD0.1 hfA hUf.2.1
    have hTDf : IsRadiusTorsorChartData G V' N D (away baseChart f) n₁ n₂ :=
      ⟨hc, hinvf, fun R h => hTD0.2.2.1 (by rw [hspec] at h; exact h.1),
        RadiusTorsor.le_away _ _ hTD0.2.2.2.1, RadiusTorsor.le_away _ _ hTD0.2.2.2.2.1, hTD0.2.2.2.2.2.1,
        hTD0.2.2.2.2.2.2.1, fun R h => hTD0.2.2.2.2.2.2.2 R (by rw [hspec] at h; exact h.1)⟩
    have hg𝒯 : g ∈ 𝒯 b := ⟨hgB, hUg.2.1, hgh, n₁, n₂, heq ▸ hTDf⟩
    obtain ⟨g', hg'T, hUg'⟩ := hT'cov b R hRb ⟨g, hg𝒯, hUg⟩
    refine ⟨(b, g'), (hPmem _).2 hg'T, ?_⟩
    rw [(hb.away_chart (hch b) (hT'sub b hg'T).1 (hT'sub b hg'T).2.1).2]
    exact ⟨hRb, hUg'⟩
  let s : Fin (M0 + 1) × K → K' := fun p => algebraMap K K' (twistedSection t n p)
  have hs : ∀ p q, s q / s p = algebraMap K K' (twistedSection t n q / twistedSection t n p) := fun p q => (map_div₀ _ _ _).symm
  have hspec : ∀ p ∈ P, ∀ m₁ m₂, IsRadiusTorsorChartData G V' N D (away (B p.1) p.2) m₁ m₂ →
      spec (radiusTorsorChart (away (B p.1) p.2) m₁ m₂ r T) = {R' | R' ∈ F'.X ∧ ∀ q ∈ P, s q / s p ∈ R'} := by
    intro p hp m₁ m₂ hRadiusTorsorChartData
    ext R'
    constructor
    · intro hR'
      have hXR : R' ∈ F'.X := by rw [hX]; exact ⟨_, m₁, m₂, hRadiusTorsorChartData, hR'⟩
      have htr := comapBase_mem_spec_of_mem_spec_radiusTorsorChart hb hk hN hD hRadiusTorsorChartData hr hT hR'
      refine ⟨hXR, fun q hq => ?_⟩
      rw [hs]
      exact twistedSection_div_mem_of_mem_spec_away hb hne hsp hP hn hp hq htr
    · rintro ⟨hXR, hrat⟩
      have hXR' := hXR
      rw [hX] at hXR'
      obtain ⟨baseChart, n₁, n₂, hTD0, hR0⟩ := hXR'
      have htr0 := comapBase_mem_spec_of_mem_spec_radiusTorsorChart hb hk hN hD hTD0 hr hT hR0
      have hV : comapBase R' ∈ V' := hTD0.2.2.1 htr0
      obtain ⟨q, hq, hRq⟩ := covV _ hV _ _ _ hTD0 htr0
      have hRp : comapBase R' ∈ spec (away (B p.1) p.2) :=
        mem_spec_away_of_twistedSection_div_mem hb hne hch hsp hP hn hp hq hV hRq (by have := hrat q hq; rw [hs] at this; exact this)
      exact mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hv hk hN hD hr hT F'.var hX hXR hRadiusTorsorChartData hRp
  refine nonempty_quasiProjectiveSections_of_chart_cover P ?_ s ?_ ?_ ?_ ?_
  · obtain ⟨R', hR'⟩ : F'.X.Nonempty := ⟨⊤, hv.top F'.var⟩
    have hR'' := hR'
    rw [hX] at hR''
    obtain ⟨baseChart, n₁, n₂, hTD0, hR0⟩ := hR''
    have htr0 := comapBase_mem_spec_of_mem_spec_radiusTorsorChart hb hk hN hD hTD0 hr hT hR0
    obtain ⟨q, hq, -⟩ := covV _ (hTD0.2.2.1 htr0) _ _ _ hTD0 htr0
    exact ⟨q, hq⟩
  · intro p hp
    exact (_root_.map_ne_zero _).2 (twistedSection_ne_zero hne n (hP p hp).2)
  · intro p hp
    obtain ⟨l, hl⟩ := isHomogeneous_pow (isHomogeneous_algebraMap hup (hhom p.1)) (n + 1)
    obtain ⟨l', hl'⟩ := isHomogeneous_algebraMap hup (h𝒯 p hp).2.2.1
    refine ⟨l + l', ?_⟩
    have := F'.G.mul _ _ _ _ hl hl'
    simpa [s, twistedSection, map_mul, map_pow] using this
  · intro p hp
    obtain ⟨-, hp0, -, m₁, m₂, hRadiusTorsorChartData⟩ := h𝒯 p hp
    obtain ⟨h₁, h₂⟩ := ne_zero_of_isRadiusTorsorChartData hb hN hD hRadiusTorsorChartData
    refine ⟨radiusTorsorChart (away (B p.1) p.2) m₁ m₂ r T,
      isNormalAffineChart_radiusTorsorChart hnf hRadiusTorsorChartData.1 h₁ h₂ hr hRadiusTorsorChartData.2.2.2.1 hRadiusTorsorChartData.2.2.2.2.1 hTK,
      isHomogeneous_radiusTorsorChart hg hni hup hTd hRadiusTorsorChartData.1 hRadiusTorsorChartData.2.1 h₁ h₂ hRadiusTorsorChartData.2.2.2.2.2.1 hRadiusTorsorChartData.2.2.2.2.2.2.1 hr hRadiusTorsorChartData.2.2.2.1
        hRadiusTorsorChartData.2.2.2.2.1 hTK, hspec p hp m₁ m₂ hRadiusTorsorChartData⟩
  · intro R' hR'
    have hR'' := hR'
    rw [hX] at hR''
    obtain ⟨baseChart, n₁, n₂, hTD0, hR0⟩ := hR''
    have htr0 := comapBase_mem_spec_of_mem_spec_radiusTorsorChart hb hk hN hD hTD0 hr hT hR0
    obtain ⟨q, hq, hRq⟩ := covV _ (hTD0.2.2.1 htr0) _ _ _ hTD0 htr0
    obtain ⟨-, -, -, m₁, m₂, hRadiusTorsorChartData⟩ := h𝒯 q hq
    have hin := mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hv hk hN hD hr hT F'.var hX hR' hRadiusTorsorChartData hRq
    rw [hspec q hq m₁ m₂ hRadiusTorsorChartData] at hin
    exact ⟨q, hq, hin.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
