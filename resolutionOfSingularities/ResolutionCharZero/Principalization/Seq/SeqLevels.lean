import Mathlib
import ResolutionCharZero.Blowup.NoetherianBlowup
import ResolutionCharZero.Blowup.Sequence
import ResolutionCharZero.Charts.BlowupChartRules
import ResolutionCharZero.Charts.BlowupSmoothness
import ResolutionCharZero.Charts.SNCBlowup
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.CertIsoChart
import ResolutionCharZero.Principalization.Seq.ComponentsAlongSeq
import ResolutionCharZero.Principalization.Seq.IsoInvariant
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import ResolutionCharZero.Principalization.Seq.SeqBookkeeping
import ResolutionCharZero.Resolution.Extract
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isSNCPosition_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : IsSNCPosition q L) :
    IsSNCPosition (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [isSNCPosition_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact ChartTransport.isSmoothDivisor_comap_iso q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      EtaleChart.transport q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti htj
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti htj
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrictIdeal_comap, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrictIdeal_comap, hsome i hi' t ht, EtaleChart.transport_coordIdeal]

namespace MarkedBlowupSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem stageMap_zero (s : MarkedBlowupSeq p I m E) :
    s.stageMap 0 = s.toBlowupSeq.isoZero.hom ≫ p := by
  rw [MarkedBlowupSeq.stageMap_eq, MarkedBlowupSeq.structMap_zero]

theorem stageMap_succ (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    s.stageMap (i + 1) = s.toBlowupSeq.blowupMap i ≫ s.stageMap i := by
  have h : s.toBlowupSeq.blowupMap i ≫ s.toBlowupSeq.structMap i
      = s.toBlowupSeq.structMap (i + 1) := by
    rw [s.toBlowupSeq.blowupMap_eq_down i]
    exact s.toBlowupSeq.structMap_down (Nat.le_succ i)
  rw [MarkedBlowupSeq.stageMap_eq, MarkedBlowupSeq.stageMap_eq, ← h, Category.assoc]

theorem isNoetherian_obj (_hcart : EffectiveCartierNoComponent.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : T.Seq) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherian
      exact isNoetherian_of_iso s.toBlowupSeq.isoZero.symm
  | succ n ih =>
      have hn : n < s.toBlowupSeq.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj n) := ih (le_of_lt hn)
      exact isNoetherian_of_isBlowup (s.toBlowupSeq.isBlowup_blowupMap n hn)

end MarkedBlowupSeq

private theorem smooth_snc_stage (hcart : EffectiveCartierNoComponent.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : T.Seq) :
    ∀ i : ℕ, i ≤ s.toBlowupSeq.length →
      AlgebraicGeometry.Smooth (s.stageMap i) ∧ IsSNCPosition (s.stageMap i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.structMap := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [MarkedBlowupSeq.stageMap_zero]
        infer_instance
      · rw [MarkedBlowupSeq.stageMap_zero, s.boundary_zero]
        exact isSNCPosition_comap_iso T.structMap s.toBlowupSeq.isoZero T.boundary hT.snc
  | succ n ih =>
      intro hn
      have hn' : n < s.toBlowupSeq.length := hn
      obtain ⟨hsm, hsnc⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.stageMap n) := hsm
      have : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj (n + 1)) :=
        MarkedBlowupSeq.isNoetherian_obj hcart hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toBlowupSeq.obj (n + 1)) := inferInstance
      have hπ := s.toBlowupSeq.isBlowup_blowupMap n hn'
      have hZE : HasSNCWith (s.stageMap n) (s.toBlowupSeq.center n) (s.boundary n) := by
        rw [MarkedBlowupSeq.stageMap_eq]
        exact s.center_snc n hn'
      refine ⟨?_, ?_⟩
      · rw [MarkedBlowupSeq.stageMap_succ]
        exact smooth_comp_of_isBlowup hZE hπ
      · rw [MarkedBlowupSeq.stageMap_succ, s.boundary_succ n hn']
        exact isSNCPosition_strictTransform_boundary (s.stageMap n) (s.toBlowupSeq.blowupMap n)
          (s.toBlowupSeq.center n) (s.boundary n) hπ hsnc hZE

namespace MarkedBlowupSeq

theorem smooth_stageMap (hcart : EffectiveCartierNoComponent.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : T.Seq) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    AlgebraicGeometry.Smooth (s.stageMap i) :=
  (smooth_snc_stage hcart hT s i hi).1

theorem isSNCPosition_boundary (hcart : EffectiveCartierNoComponent.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : T.Seq) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    IsSNCPosition (s.stageMap i) (s.boundary i) :=
  (smooth_snc_stage hcart hT s i hi).2

theorem smooth_structMap_comp (hcart : EffectiveCartierNoComponent.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : T.Seq) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    AlgebraicGeometry.Smooth (s.toBlowupSeq.structMap i ≫ T.structMap) := by
  rw [← MarkedBlowupSeq.stageMap_eq]
  exact smooth_stageMap hcart hT s i hi

theorem isSNCPosition_boundary_comp (hcart : EffectiveCartierNoComponent.{u})
    {T : MarkedTriple.{u}} (hT : T.Valid) (s : T.Seq) (i : ℕ)
    (hi : i ≤ s.toBlowupSeq.length) :
    IsSNCPosition (s.toBlowupSeq.structMap i ≫ T.structMap) (s.boundary i) := by
  rw [← MarkedBlowupSeq.stageMap_eq]
  exact isSNCPosition_boundary hcart hT s i hi

end MarkedBlowupSeq

def SeqDimBound : Prop :=
  ∀ T : MarkedTriple.{u}, T.Valid → ∀ (s : T.Seq) (i : ℕ), i ≤ s.toBlowupSeq.length →
    schemeDim (s.toBlowupSeq.obj i) ≤ T.dim

namespace MarkedTriple

def level (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) : MarkedTriple.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toBlowupSeq.obj i
  structMap := s.stageMap i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem level_base (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).base = T.base := rfl

@[simp]
theorem level_scheme (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).scheme = s.toBlowupSeq.obj i := rfl

@[simp]
theorem level_structMap (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).structMap = s.stageMap i := rfl

@[simp]
theorem level_ideal (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).ideal = s.ideal i := rfl

@[simp]
theorem level_mult (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).mult = T.mult := rfl

@[simp]
theorem level_boundary (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).boundary = s.boundary i := rfl

@[simp]
theorem level_dim (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    (T.level s i).dim = schemeDim (s.toBlowupSeq.obj i) := rfl

theorem Valid.level (hcart : EffectiveCartierNoComponent.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : T.Seq) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    (T.level s i).Valid := by
  obtain ⟨hsm, hsnc⟩ := smooth_snc_stage hcart hT s i hi
  have : AlgebraicGeometry.Smooth (s.stageMap i) := hsm
  have : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj i) :=
    MarkedBlowupSeq.isNoetherian_obj hcart hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toBlowupSeq.obj i) := inferInstance
  refine
    { charZero := hT.charZero
      locallyOfFiniteType := ?_
      nonzeroOnComponents := MarkedBlowupSeq.nonzeroOnComponents_ideal hcart hT s i hi
      one_le_mult := hT.one_le_mult
      quasiCompact := ?_
      smooth := hsm
      snc := hsnc }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.stageMap i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.stageMap i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem level_dim_le (hdim : SeqDimBound.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (s : T.Seq) (i : ℕ) (hi : i ≤ s.toBlowupSeq.length) :
    (T.level s i).dim ≤ T.dim :=
  hdim T hT s i hi

end MarkedTriple

end Hironaka

end
