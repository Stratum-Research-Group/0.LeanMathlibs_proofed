import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ComapSpanRadical
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_finite_affineChart_cover_of_fg (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V' : BirationalSpace k K} (hV' : IsNormalSeparatedVariety V') {A : Subalgebra k K}
    (hA : A.FG) : ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, GlobalPresentations.IsAffineChart (g b) ∧ spec (g b) ⊆ V' ∧ A ≤ g b) ∧
      ∀ R ∈ V', A ≤ R → ∃ b, R ∈ spec (g b) := by
  set U : BirationalSpace k K := {R ∈ V' | A ≤ R} with hUdef
  have hU : IsOpenIn U V' := (hV.above hV' hA).1
  obtain ⟨s, hs, hcov⟩ := hV.subcover (W := V') (fun B : {B : Subalgebra k K // GlobalPresentations.IsAffineChart B ∧ spec B ⊆ U} => spec B.1)
    hV' (fun B => ⟨B.2.2.trans hU.1, fun R hR => ⟨B.1, B.2.1, hR, subset_rfl⟩⟩)
  obtain ⟨n, f, hf⟩ := hs.fin_embedding
  refine ⟨n, fun b => (f b).1, fun b => ⟨(f b).2.1, (f b).2.2.trans hU.1, ?_⟩, ?_⟩
  · intro x hx
    show x ∈ (f b).1
    rw [hB.mem_local]
    intro R hR
    exact ((f b).2.2 hR).2 hx
  · intro R hR hAR
    obtain ⟨B, hB1, hRB, hBU⟩ := hU.2 R ⟨hR, hAR⟩
    have h1 : R ∈ ⋃ i : {B : Subalgebra k K // GlobalPresentations.IsAffineChart B ∧ spec B ⊆ U}, spec i.1 :=
      Set.mem_iUnion.2 ⟨⟨B, hB1, hBU⟩, hRB⟩
    rw [hcov] at h1
    simp only [Set.mem_iUnion] at h1
    obtain ⟨i, his, hRi⟩ := h1
    rw [← hf] at his
    obtain ⟨b, rfl⟩ := his
    exact ⟨b, hRi⟩

lemma isAdaptedToChart_of_le (hAlg : CarrierBaseChange k) (hK : PreservationProperties k) {A A' : Subalgebra k K} (p : LocalPresentation k K) (hp : p.IsAdaptedToChart A)
    (hA : GlobalPresentations.IsAffineChart A) (hA' : GlobalPresentations.IsAffineChart A') (hAA : A ≤ A') (hkeep : Preserves p.τ A') : p.IsAdaptedToChart A' := by
  have hkA := (hK.kalg hp).1
  refine hAlg A A' A.val p p (Empty.elim : Empty → K) hp hA' (fun a => hAA a.2) ?_ (fun a => a.elim) ?_ hkeep
  · refine ⟨rfl, fun a => rfl, ⟨(hK.kalg hp).2, rfl⟩, fun f d => ⟨?_, ?_⟩⟩
    · simpa using hkA f.1 f.2 d
    · simp
  · rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hA.2.1 x
    have h1 : ∀ y ∈ A, y ∈ IntermediateField.adjoin k (Set.range A.val ∪ Set.range (Empty.elim : Empty → K)) :=
      fun y hy => IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨y, hy⟩, rfl⟩)
    exact div_mem (h1 a ha) (h1 b hb)

lemma exists_presentationFamily_lift (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hAlg : CarrierBaseChange k) (hK : PreservationProperties k)
    {V V' : BirationalSpace k K} (hVv : IsNormalSeparatedVariety V) (hV' : IsNormalSeparatedVariety V') (hover : LiesOver V' V) (m : PresentationFamily V)
    (hkeep : ∀ R ∈ V', ∀ i, m.A i ≤ R → Preserves (m.p i).τ R) :
    ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
  have hloc : ∀ R ∈ V', IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hc : ∀ i, ∃ (n : ℕ) (g : Fin n → Subalgebra k K), (∀ b, GlobalPresentations.IsAffineChart (g b) ∧ spec (g b) ⊆ V' ∧ m.A i ≤ g b) ∧
      ∀ R ∈ V', m.A i ≤ R → ∃ b, R ∈ spec (g b) := fun i => exists_finite_affineChart_cover_of_fg hB hV hV' (m.chart i).1.1
  choose n g hg hcov using hc
  have := m.fin
  have halg : ∀ (x : Σ i, Fin (n i)), (m.p x.1).IsAdaptedToChart (g x.1 x.2) := fun x => by
    refine isAdaptedToChart_of_le hAlg hK (m.p x.1) (m.chart x.1).2.2.1 (m.chart x.1).1 (hg x.1 x.2).1 (hg x.1 x.2).2.2 ?_
    intro f hf d
    refine hB.mem_local.2 fun R hR => ?_
    have hR' : R ∈ V' := (hg x.1 x.2).2.1 hR
    have hle : g x.1 x.2 ≤ R := le_of_mem_spec hB hR
    exact hkeep R hR' x.1 ((hg x.1 x.2).2.2.trans hle) f (hle hf) d
  refine ⟨{ ι := (Σ i, Fin (n i)), fin := inferInstance, A := fun x => g x.1 x.2, p := fun x => m.p x.1,
             chart := fun x => ⟨(hg x.1 x.2).1, (hg x.1 x.2).2.1, halg x, (m.chart x.1).2.2.2⟩,
             cover := ?_, compat := ?_ }, ?_, ?_⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    obtain ⟨i, hi⟩ := m.cover R₀ hR₀
    obtain ⟨b, hb⟩ := hcov i R hR ((le_of_mem_spec hB hi).trans hd.1)
    exact ⟨⟨i, b⟩, hb⟩
  · rintro ⟨i, b⟩ ⟨l, b'⟩ R ⟨h1, h2⟩
    have hR : R ∈ V' := (hg i b).2.1 h1
    obtain ⟨R1, ⟨hR1, hd1⟩, _⟩ := hB.centre (hloc R hR) ((hg i b).2.2.trans (le_of_mem_spec hB h1))
    obtain ⟨R2, ⟨hR2, hd2⟩, _⟩ := hB.centre (hloc R hR) ((hg l b').2.2.trans (le_of_mem_spec hB h2))
    have he : R1 = R2 := hV.dom_eq hVv ((m.chart i).2.1 hR1) ((m.chart l).2.1 hR2) (hloc R hR) hd1 hd2
    subst he
    obtain ⟨hT, c, hc, hf⟩ := m.compat i l R1 ⟨hR1, hR2⟩
    exact ⟨hT, c, isReparametrization_mono hd1.1 hc, hf⟩
  · intro R hR
    ext q
    simp only [PresentationFamily.presentationsAt, Set.mem_ofPred_eq, exists_dominates_mem_spec_iff_le hB (hloc R hR)]
    constructor
    · rintro ⟨⟨i, b⟩, rfl, h⟩
      exact ⟨i, rfl, (hg i b).2.2.trans h⟩
    · rintro ⟨i, rfl, h⟩
      obtain ⟨b, hb⟩ := hcov i R hR h
      exact ⟨⟨i, b⟩, rfl, le_of_mem_spec hB hb⟩
  · rintro ⟨i, b⟩
    exact ⟨i, rfl, fun R hR => ⟨(hg i b).2.1 hR, (hg i b).2.2.trans (le_of_mem_spec hB hR)⟩⟩

lemma exists_presentationFamily_lift_of_eq_empty {V V' : BirationalSpace k K} (hV' : V' = ∅) (m : PresentationFamily V) :
    ∃ m' : PresentationFamily V', (∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) ∧
      ∀ i, ∃ l, m'.p i = m.p l ∧ ∀ R ∈ spec (m'.A i), R ∈ V' ∧ m.A l ≤ R := by
  subst hV'
  exact ⟨{ ι := Empty, fin := inferInstance, A := fun x => x.elim, p := fun x => x.elim,
            chart := fun x => x.elim, cover := fun R hR => hR.elim, compat := fun x => x.elim },
    fun R hR => hR.elim, fun x => x.elim⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
