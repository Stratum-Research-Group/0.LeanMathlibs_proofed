import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def unitsAtSubmonoid (hB : ChartAxioms k) (C R' : Subalgebra k K) : Submonoid K where
  carrier := {e | e ∈ C ∧ IsUnitIn R' e}
  one_mem' := ⟨C.one_mem, R'.one_mem, one_ne_zero, by simp [R'.one_mem]⟩
  mul_mem' := fun ha hb => ⟨C.mul_mem ha.1 hb.1, isUnitIn_mul_of_chartAxioms hB ha.2 hb.2⟩

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem exists_isUnitIn_mul_mem_normalization (hB : ChartAxioms k) {C A' R' : Subalgebra k K}
    (hA' : ∀ c ∈ A', ∃ e ∈ unitsAtSubmonoid hB C R', e * c ∈ C) {y : K} (hy : y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A') :
    ∃ e, e ∈ C ∧ IsUnitIn R' e ∧ e * y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C := by
  obtain ⟨e, he, hi⟩ := exists_mul_isIntegral (A := C) (A' := A') (unitsAtSubmonoid hB C R') (fun e he => he.1) hA'
    (NormalizationFinite.mem_normalization_iff.1 hy)
  exact ⟨e, he.1, he.2, NormalizationFinite.mem_normalization_iff.2 hi⟩

theorem isLocalizationOf_normalization (hB : ChartAxioms k) {C B R' : Subalgebra k K} (hCR : C ≤ R') (hR'n : IsNormal R')
    (hloc : IsLocalizationOf B R') (hB' : ∀ y ∈ B, ∃ e, e ∈ C ∧ IsUnitIn R' e ∧ e * y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C) :
    IsLocalizationOf (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C) R' := by
  refine ⟨NormalizedBlowupProperties.normalization_le hB hCR hR'n, fun x hx => ?_⟩
  obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hloc.2 x hx
  obtain ⟨ep, hepC, hepU, hepN⟩ := hB' p hp
  obtain ⟨eq, heqC, heqU, heqN⟩ := hB' q hq
  have hn := NormalizedBlowupProperties.le_normalization C
  refine ⟨eq * (ep * p), Subalgebra.mul_mem _ (hn heqC) hepN, ep * (eq * q),
    Subalgebra.mul_mem _ (hn hepC) heqN, isUnitIn_mul_of_chartAxioms hB hepU (isUnitIn_mul_of_chartAxioms hB heqU hqU), ?_⟩
  have h1 := hepU.2.1
  have h2 := heqU.2.1
  field_simp

theorem exists_mem_spec_normalization_projectiveChart (hB : ChartAxioms k) (hN : NormalizedBlowupProperties k) {X : PointSpace k K} {J : IdealSheaf k K} (hXv : IsNormalVariety X) (hJ : IsCoherentIdeal X J)
    {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) {d : ℕ}
    {G : Set K} (hG0 : ∀ g ∈ G, g ≠ 0)
    (hgen : ∀ R ∈ X, ∀ b, projectiveChart (k := k) s b ≤ R → J R = spanIn R ((fun g => g / s b ^ d) '' G))
    {P : ℕ} (t : Fin (P + 1) → K) (ht : Set.range t = ⋃ i, (fun g => s i * g) '' G) :
    ∀ R' ∈ normalizedBlowup X J, ∃ c, R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (projectiveChart (k := k) t c)) := by
  intro R' hR'
  obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := id hR'
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hXo.1 hRX)
  have hCa : projectiveChart (k := k) s a ≤ R := NormalizedBlowupProperties.le_of_mem_spec ha
  have hJR := hgen R hRX a hCa
  obtain ⟨σ, hσS, hσ0, hspec⟩ := (hN.at_pt hXv hJ hRX hJR).1 ⟨hR', hdom.1⟩
  obtain ⟨gl, hgl, rfl⟩ := hσS
  have hgl0 := hG0 gl hgl
  have hsd : s a ^ d ≠ 0 := pow_ne_zero _ (hs a)
  obtain ⟨c, hc⟩ : ∃ c, t c = s a * gl := by
    rw [← Set.mem_range, ht]; exact Set.mem_iUnion.2 ⟨a, gl, hgl, rfl⟩
  have hloc := (hB.spec_iff).1 hspec
  have hR'n : IsNormal R' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hB _) hspec
  have hAle := (NormalizedBlowupProperties.le_normalization _).trans hloc.2.1
  have hC'eq : projectiveChart (k := k) t c = Algebra.adjoin k ((fun x => x / (s a * gl)) '' ⋃ i, (fun g => s i * g) '' G) := by
    rw [projectiveChart_eq_adjoin, ht, hc]
  have hratio : ∀ g' ∈ G, (g' / s a ^ d) / (gl / s a ^ d) = s a * g' / (s a * gl) := fun g' _ => by
    field_simp [hs a]
  have hmemC' : ∀ i, ∀ g' ∈ G, s i * g' / (s a * gl) ∈ projectiveChart (k := k) t c := fun i g' hg' => by
    rw [hC'eq]; exact Algebra.subset_adjoin ⟨_, Set.mem_iUnion.2 ⟨i, g', hg', rfl⟩, rfl⟩
  have hC'R' : projectiveChart (k := k) t c ≤ R' := by
    rw [hC'eq]
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, g', hg', rfl⟩ := Set.mem_iUnion.1 hx
    have : s i * g' / (s a * gl) = (s i / s a) * ((g' / s a ^ d) / (gl / s a ^ d)) := by
      field_simp [hs a]
    simp only; rw [this]
    exact R'.mul_mem (hdom.1 (hCa (div_mem_projectiveChart s a i)))
      (hAle (Algebra.subset_adjoin (Or.inr ⟨g' / s a ^ d, ⟨g', hg', rfl⟩, rfl⟩)))
  have hCaC' : projectiveChart (k := k) s a ≤ projectiveChart (k := k) t c := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have : s i / s a = s i * gl / (s a * gl) := by field_simp [hs a]
    simp only; rw [this]; exact hmemC' i gl hgl
  have hA' : ∀ x ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / (gl / s a ^ d)) '' ((fun g => g / s a ^ d) '' G)),
      ∃ e ∈ unitsAtSubmonoid hB (projectiveChart (k := k) t c) R', e * x ∈ projectiveChart (k := k) t c := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hxR | ⟨_, ⟨g', hg', rfl⟩, rfl⟩
      · obtain ⟨p, hp, q, hq, hqU, rfl⟩ := ((hB.spec_iff).1 ha).2.2 x hxR
        refine ⟨q, ⟨hCaC' hq, isUnitIn_mono hdom.1 hqU⟩, ?_⟩
        have : q * (p / q) = p := by field_simp [hqU.2.1]
        rw [this]; exact hCaC' hp
      · refine ⟨1, Submonoid.one_mem _, ?_⟩
        show 1 * (g' / s a ^ d / (gl / s a ^ d)) ∈ _
        rw [one_mul, hratio g' hg']; exact hmemC' a g' hg'
    | algebraMap r => exact ⟨1, Submonoid.one_mem _, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨e1, he1, h1⟩ := hx
      obtain ⟨e2, he2, h2⟩ := hy
      refine ⟨e1 * e2, Submonoid.mul_mem _ he1 he2, ?_⟩
      have : e1 * e2 * (x + y) = e2 * (e1 * x) + e1 * (e2 * y) := by ring
      rw [this]; exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ he2.1 h1) (Subalgebra.mul_mem _ he1.1 h2)
    | mul x y _ _ hx hy =>
      obtain ⟨e1, he1, h1⟩ := hx
      obtain ⟨e2, he2, h2⟩ := hy
      refine ⟨e1 * e2, Submonoid.mul_mem _ he1 he2, ?_⟩
      have : e1 * e2 * (x * y) = (e1 * x) * (e2 * y) := by ring
      rw [this]; exact Subalgebra.mul_mem _ h1 h2
  have hL := isLocalizationOf_normalization hB hC'R' hR'n hloc.2 (fun y hy => exists_isUnitIn_mul_mem_normalization hB hA' hy)
  exact ⟨c, (hB.spec_iff).2 ⟨hloc.1, hL⟩⟩

theorem normalizedBlowupPreservesQuasiProjective_of_chartAxioms (hB : ChartAxioms k) (hNF : NormalizationFinite k) (hN : NormalizedBlowupProperties k) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BlowupFrames.NormalizedBlowupPreservesQuasiProjective k := by
  intro K _ _ _ X J hXv hJ hQP
  obtain ⟨N, s, hs, hXo⟩ := hQP
  obtain ⟨d, G, hGfin, ⟨g0, hg0⟩, hG0, hgen⟩ := exists_homogeneous_generators_of_isCoherentIdeal hB hXv hJ hs hXo
  have hUfin : (⋃ i, (fun g => s i * g) '' G).Finite := Set.finite_iUnion fun i => hGfin.image _
  obtain ⟨P, t, ht⟩ := exists_fin_range_eq hUfin ⟨s 0 * g0, Set.mem_iUnion.2 ⟨0, g0, hg0, rfl⟩⟩
  have htU : ∀ c, ∃ a, ∃ g ∈ G, t c = s a * g := fun c => by
    have : t c ∈ ⋃ i, (fun g => s i * g) '' G := ht ▸ ⟨c, rfl⟩
    obtain ⟨a, g, hg, he⟩ := Set.mem_iUnion.1 this
    exact ⟨a, g, hg, he.symm⟩
  have ht0 : ∀ c, t c ≠ 0 := fun c => by
    obtain ⟨a, g, hg, he⟩ := htU c; rw [he]; exact mul_ne_zero (hs a) (hG0 g hg)
  obtain ⟨⟨cs, -, ⟨A, hA⟩, hch, hXeq⟩, -⟩ := id hXv
  have htop : (⊤ : Subalgebra k K) ∈ X := by rw [hXeq]; exact Set.mem_biUnion hA (hB.top (hch A hA).2.1)
  obtain ⟨a0, ha0⟩ := Set.mem_iUnion.1 (hXo.1 htop)
  have hfr0 : IsFractionField (projectiveChart (k := k) s a0) := fun x => by
    obtain ⟨p, hp, q, hq, hqU, rfl⟩ := ((hB.spec_iff).1 ha0).2.2 x trivial
    exact ⟨p, hp, q, hq, hqU.2.1, rfl⟩
  have hfr : ∀ c, IsFractionField (projectiveChart (k := k) t c) := fun c x => by
    obtain ⟨a, g, hg, he⟩ := htU c
    have hle : projectiveChart (k := k) s a ≤ projectiveChart (k := k) t c := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      have hmem : s i * g ∈ Set.range t := by rw [ht]; exact Set.mem_iUnion.2 ⟨i, g, hg, rfl⟩
      obtain ⟨c', hc'⟩ := hmem
      have : s i / s a = t c' / t c := by rw [hc', he]; field_simp [hs a, hG0 g hg]
      simp only; rw [this]; exact div_mem_projectiveChart t c c'
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := isFractionField_projectiveChart_of_isFractionField hs hfr0 a x
    exact ⟨p, hle hp, q, hle hq, hq0, rfl⟩
  obtain ⟨M, u, hu0, hsub⟩ := spec_normalization_projectiveChart_subset hB hNF t ht0 hfr
  refine ⟨M, u, hu0, fun R' hR' => ?_, fun R' hR' => ?_⟩
  · obtain ⟨c, hc⟩ := exists_mem_spec_normalization_projectiveChart hB hN hXv hJ hs hXo hG0 hgen t ht R' hR'
    exact hsub c hc
  · obtain ⟨⟨cs', -, -, hch', heq'⟩, -⟩ := (hN.var hXv hJ).1
    have hR'' := hR'
    rw [heq'] at hR''
    obtain ⟨A', hA', hR'A'⟩ : ∃ A' ∈ cs', R' ∈ spec A' := by simpa using hR''
    refine ⟨A', hch' A' hA', hR'A', ?_⟩
    rw [heq']; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA'

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
