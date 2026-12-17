import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
import Desingularization.FunctorialResolution.SmoothPairIndependence.SmoothMapPair.SmoothMapPair
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.LaurentEmbedding
import Desingularization.FunctorialResolution.ChainConstruction.ReesChartData.ReesChartGenerators
import Desingularization.FunctorialResolution.SmoothPairIndependence.ResidueRanks
import Desingularization.FunctorialResolution.SmoothPairIndependence.ChartTransitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.ChartBaseChange
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution
open scoped Pointwise

noncomputable section

section

variable {A : Type*} [CommRing A]

theorem mem_nonZeroDivisors_of_forall_notMem [IsReduced A] (y : A) (hy : ∀ p ∈ minimalPrimes A, y ∉ p) :
    y ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  have hmem : z ∈ sInf (minimalPrimes A) := by
    rw [Ideal.mem_sInf]
    intro p hp
    exact ((hp.1.1).mem_or_mem (hz ▸ p.zero_mem)).resolve_right (hy p hp)
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
  obtain ⟨n, hn⟩ := hmem
  exact IsReduced.eq_zero z ⟨n, by simpa using hn⟩

theorem exists_add_mul_mem_nonZeroDivisors [IsReduced A] (hfin : (minimalPrimes A).Finite) (x : A) {g : A}
    (hg : g ∈ nonZeroDivisors A) : ∃ r : A, x + r * g ∈ nonZeroDivisors A := by
  classical
  have hgp : ∀ p ∈ minimalPrimes A, g ∉ p := fun p hp hgp =>
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hgp hp hg
  obtain ⟨r, hrU, hrT⟩ : ∃ r : A, (∀ p ∈ minimalPrimes A, x ∉ p → r ∈ p) ∧
      (∀ p ∈ minimalPrimes A, x ∈ p → r ∉ p) := by
    let F := hfin.toFinset
    let U := F.filter (fun p => x ∉ p)
    let T := F.filter (fun p => x ∈ p)
    let J : Ideal A := U.inf id
    have hJ : ¬ ((J : Set A) ⊆ ⋃ p ∈ (↑T : Set (Ideal A)), ((id p : Ideal A) : Set A)) := by
      intro hsub
      obtain ⟨q, hqT, hJq⟩ := (Ideal.subset_union_prime (s := T) (f := id) ⊥ ⊥
        (fun p hp _ _ => (hfin.mem_toFinset.1 (Finset.mem_filter.1 hp).1).1.1)).1 hsub
      obtain ⟨hqF, hxq⟩ := Finset.mem_filter.1 hqT
      have hqm := hfin.mem_toFinset.1 hqF
      obtain ⟨p, hpU, hpq⟩ := (Ideal.IsPrime.inf_le' hqm.1.1).1 hJq
      obtain ⟨hpF, hxp⟩ := Finset.mem_filter.1 hpU
      have hpm := hfin.mem_toFinset.1 hpF
      exact hxp (hqm.2 hpm.1 hpq hxq)
    rw [Set.not_subset] at hJ
    obtain ⟨r, hrJ, hrT⟩ := hJ
    refine ⟨r, fun p hp hxp => ?_, fun p hp hxp hrp => hrT ?_⟩
    · exact (Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hp, hxp⟩) : J ≤ id p) hrJ
    · exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hp, hxp⟩)) hrp
  refine ⟨r, mem_nonZeroDivisors_of_forall_notMem _ fun p hp hmem => ?_⟩
  by_cases hxp : x ∈ p
  · have hrg : r * g ∈ p := by
      have := p.sub_mem hmem hxp
      simpa using this
    exact (hp.1.1.mem_or_mem hrg).elim (hrT p hp hxp) (hgp p hp)
  · have hrg : r * g ∈ p := p.mul_mem_right g (hrU p hp hxp)
    exact hxp (by have := p.sub_mem hmem hrg; simpa using this)

theorem span_nonZeroDivisors_inter_eq [IsReduced A] (hfin : (minimalPrimes A).Finite) (I : Ideal A) {g : A} (hgI : g ∈ I)
    (hg : g ∈ nonZeroDivisors A) : Ideal.span {x | x ∈ I ∧ x ∈ nonZeroDivisors A} = I := by
  apply le_antisymm
  · rw [Ideal.span_le]; exact fun x hx => hx.1
  · intro x hx
    obtain ⟨r, hr⟩ := exists_add_mul_mem_nonZeroDivisors hfin x hg
    have h1 : x + r * g ∈ Ideal.span {x | x ∈ I ∧ x ∈ nonZeroDivisors A} :=
      Ideal.subset_span ⟨I.add_mem hx (I.mul_mem_left r hgI), hr⟩
    have h2 : r * g ∈ Ideal.span {x | x ∈ I ∧ x ∈ nonZeroDivisors A} :=
      Ideal.mul_mem_left _ r (Ideal.subset_span ⟨hgI, hg⟩)
    have := Ideal.sub_mem _ h1 h2
    simpa using this

end

section

variable {B L : Type u} [CommRing B] [CommRing L] [Algebra B L] (R : Subalgebra B L) (𝔔 : Ideal R) [h𝔔 : 𝔔.IsPrime]

theorem one_notMem_prime : (1 : R) ∉ 𝔔 := (Ideal.ne_top_iff_one 𝔔).1 h𝔔.ne_top

theorem mul_notMem_prime {s t : R} (hs : s ∉ 𝔔) (ht : t ∉ 𝔔) : s * t ∉ 𝔔 :=
  fun h => (h𝔔.mem_or_mem h).elim hs ht

def primeLocalization : Subalgebra B L where
  carrier := {z | ∃ s : R, s ∉ 𝔔 ∧ (s : L) * z ∈ R}
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, mul_notMem_prime R 𝔔 hs ht, ?_⟩
    have : ((s * t : R) : L) * (a * b) = ((s : L) * a) * ((t : L) * b) := by push_cast; ring
    rw [this]; exact R.mul_mem ha hb
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, mul_notMem_prime R 𝔔 hs ht, ?_⟩
    have : ((s * t : R) : L) * (a + b) = (t : L) * ((s : L) * a) + (s : L) * ((t : L) * b) := by
      push_cast; ring
    rw [this]; exact R.add_mem (R.mul_mem t.2 ha) (R.mul_mem s.2 hb)
  algebraMap_mem' := fun b => ⟨1, one_notMem_prime R 𝔔, by simpa using R.algebraMap_mem b⟩

theorem mem_primeLocalization_of_mem {z : L} (hz : z ∈ R) : z ∈ primeLocalization R 𝔔 := ⟨1, one_notMem_prime R 𝔔, by simpa using hz⟩

def LocallySpannedBy (S T : Set L) : Prop := ∀ a ∈ S, ∃ s : R, s ∉ 𝔔 ∧ (s : L) * a ∈ Submodule.span R T

variable {R 𝔔}

theorem exists_notMem_mul_add_mem_span {T : Set L} {x y : L} (hx : ∃ s : R, s ∉ 𝔔 ∧ (s : L) * x ∈ Submodule.span R T)
    (hy : ∃ s : R, s ∉ 𝔔 ∧ (s : L) * y ∈ Submodule.span R T) :
    ∃ s : R, s ∉ 𝔔 ∧ (s : L) * (x + y) ∈ Submodule.span R T := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, hty⟩ := hy
  refine ⟨s * t, mul_notMem_prime R 𝔔 hs ht, ?_⟩
  have e : ((s * t : R) : L) * (x + y) = t • ((s : L) * x) + s • ((t : L) * y) := by
    simp only [Subalgebra.smul_def]; push_cast; ring
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ t hsx) (Submodule.smul_mem _ s hty)

theorem exists_notMem_mul_zero_mem_span {T : Set L} : ∃ s : R, s ∉ 𝔔 ∧ (s : L) * 0 ∈ Submodule.span R T :=
  ⟨1, one_notMem_prime R 𝔔, by simp⟩

theorem exists_notMem_mul_mul_mem_span {T : Set L} {d z : L} (hd : d ∈ primeLocalization R 𝔔) (hz : ∃ s : R, s ∉ 𝔔 ∧ (s : L) * z ∈ Submodule.span R T) :
    ∃ s : R, s ∉ 𝔔 ∧ (s : L) * (d * z) ∈ Submodule.span R T := by
  obtain ⟨s', hs', hd'⟩ := hd
  obtain ⟨s, hs, hsz⟩ := hz
  refine ⟨s' * s, mul_notMem_prime R 𝔔 hs' hs, ?_⟩
  have e : ((s' * s : R) : L) * (d * z) = (⟨(s' : L) * d, hd'⟩ : R) • ((s : L) * z) := by
    rw [Subalgebra.smul_def]; push_cast; ring
  rw [e]
  exact Submodule.smul_mem _ _ hsz

theorem locallySpannedBy_of_span {R' K' : Type*} [CommRing R'] [CommRing K'] [Algebra R' K'] (φ : K' →+* L)
    (Rs : Subalgebra R' K') (hRs : ∀ r ∈ Rs, φ r ∈ primeLocalization R 𝔔) {S T : Set K'}
    (h : ∀ a ∈ S, a ∈ Submodule.span Rs T) : LocallySpannedBy R 𝔔 (φ '' S) (φ '' T) := by
  rintro _ ⟨a, ha, rfl⟩
  have hm := h a ha
  clear ha
  induction hm using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_notMem_prime R 𝔔, by simpa using Submodule.subset_span (Set.mem_image_of_mem φ hx)⟩
  | zero => rw [map_zero]; exact exists_notMem_mul_zero_mem_span
  | add x y _ _ hx hy => rw [map_add]; exact exists_notMem_mul_add_mem_span hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; exact exists_notMem_mul_mul_mem_span (hRs r r.2) hx

theorem locallySpannedBy_of_subset_span (Rs : Subalgebra B L) (hRs : Rs ≤ primeLocalization R 𝔔) {S T : Set L}
    (h : ∀ a ∈ S, a ∈ Submodule.span Rs T) : LocallySpannedBy R 𝔔 S T := by
  have := locallySpannedBy_of_span (R := R) (𝔔 := 𝔔) (RingHom.id L) Rs (fun r hr => hRs hr) h
  simpa using this

theorem locallySpannedBy_of_span_eq (Rs : Subalgebra B L) (hRs : Rs ≤ primeLocalization R 𝔔) {S T : Set L}
    (h : Submodule.span Rs S = Submodule.span Rs T) : LocallySpannedBy R 𝔔 S T ∧ LocallySpannedBy R 𝔔 T S :=
  ⟨locallySpannedBy_of_subset_span Rs hRs fun a ha => h ▸ Submodule.subset_span ha,
    locallySpannedBy_of_subset_span Rs hRs fun a ha => h.symm ▸ Submodule.subset_span ha⟩

theorem locallySpannedBy_trans {S T U : Set L} (h₁ : LocallySpannedBy R 𝔔 S T) (h₂ : LocallySpannedBy R 𝔔 T U) : LocallySpannedBy R 𝔔 S U := by
  intro a ha
  obtain ⟨s, hs, hsa⟩ := h₁ a ha
  have key : ∀ z ∈ Submodule.span R T, ∃ t : R, t ∉ 𝔔 ∧ (t : L) * z ∈ Submodule.span R U := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact h₂ x hx
    | zero => exact exists_notMem_mul_zero_mem_span
    | add x y _ _ hx hy => exact exists_notMem_mul_add_mem_span hx hy
    | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact exists_notMem_mul_mul_mem_span (mem_primeLocalization_of_mem R 𝔔 r.2) hx
  obtain ⟨t, ht, htz⟩ := key _ hsa
  refine ⟨t * s, mul_notMem_prime R 𝔔 ht hs, ?_⟩
  have e : ((t * s : R) : L) * a = (t : L) * ((s : L) * a) := by push_cast; ring
  rw [e]; exact htz

theorem mem_of_mem_span {S : Set L} (hS : S ⊆ R) {z : L} (hz : z ∈ Submodule.span R S) : z ∈ R := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem mem_ideal_span_of_mem_span {S : Set L} (hS : S ⊆ R) {z : L} (hz : z ∈ Submodule.span R S) (h : z ∈ R) :
    (⟨z, h⟩ : R) ∈ Ideal.span {x : R | (x : L) ∈ S} := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact Ideal.subset_span hx
  | zero =>
    have : (⟨0, h⟩ : R) = 0 := rfl
    rw [this]; exact Ideal.zero_mem _
  | add x y hx' hy' hx hy =>
    have e : (⟨x + y, h⟩ : R) = ⟨x, mem_of_mem_span hS hx'⟩ + ⟨y, mem_of_mem_span hS hy'⟩ := rfl
    rw [e]; exact Ideal.add_mem _ (hx _) (hy _)
  | smul r x hx' hx =>
    have e : (⟨r • x, h⟩ : R) = r * ⟨x, mem_of_mem_span hS hx'⟩ := by
      apply Subtype.ext; simp [Subalgebra.smul_def]
    rw [e]; exact Ideal.mul_mem_left _ _ (hx _)

theorem map_le_of_locallySpannedBy {S₁ S₂ : Set L} (hS₁ : S₁ ⊆ R) (hS₂ : S₂ ⊆ R) (h : LocallySpannedBy R 𝔔 S₁ S₂) :
    Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₁}) ≤
      Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₂}) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro x hx
  obtain ⟨s, hs, hsx⟩ := h x hx
  have hm : (s * x : R) ∈ Ideal.span {x : R | (x : L) ∈ S₂} := by
    have := mem_ideal_span_of_mem_span hS₂ hsx (R.mul_mem s.2 x.2)
    exact this
  have hu := IsLocalization.map_units (M := 𝔔.primeCompl) (Localization.AtPrime 𝔔) ⟨s, hs⟩
  have hmap := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime 𝔔)) hm
  rw [map_mul] at hmap
  have := (Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₂})).mul_mem_left
    (hu.unit⁻¹ : (Localization.AtPrime 𝔔)ˣ) hmap
  rw [← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
  exact this

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  [CommRing B] [CommRing KB] [Algebra B KB]

theorem isUnit_algebraMap_of_mem_nonZeroDivisors {b : A} (hb : b ∈ nonZeroDivisors A) : IsUnit (algebraMap A K b) :=
  IsLocalization.map_units K (⟨b, hb⟩ : nonZeroDivisors A)

theorem ratio_mem_chain (C : ChartChain A K) {𝔟 : Ideal A} (hspan : Ideal.span (Set.range C.firstGenerator) = 𝔟) (i : Fin C.numFirstCharts)
    {d : A} (hd : d ∈ 𝔟) : algebraMap A K d * Ring.inverse (algebraMap A K (C.firstGenerator i)) ∈ C.firstChart i := by
  rw [← hspan] at hd
  exact NormalizedChartCompatibility.mem_blowupChartAlgebra_of_mem_adjoin C.firstGenerator (C.firstGenerator i) (NormalizedChartCompatibility.mul_inverse_mem_adjoin_of_mem_span C.firstGenerator (C.firstGenerator i) hd)

theorem exists_chart_notMem_prime [IsReduced A] (hfin : (minimalPrimes A).Finite) (C : ChartChain A K) {𝔠 IS : Ideal A}
    (hspan : Ideal.span (Set.range C.firstGenerator) = 𝔠 * (𝔠 * IS)) (i : Fin C.numFirstCharts) (hnz : C.firstGenerator i ∈ nonZeroDivisors A)
    (a : A →+* B) (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp a)
    (R : Subalgebra B KB) (hXR : ∀ x ∈ C.firstChart i, φ x ∈ R) (𝔔 : Ideal R) [h𝔔 : 𝔔.IsPrime] :
    ∃ c c' : A, c ∈ 𝔠 ∧ c' ∈ 𝔠 * IS ∧ c ∈ nonZeroDivisors A ∧ c' ∈ nonZeroDivisors A ∧
      ∃ h : φ (algebraMap A K (c * c') * Ring.inverse (algebraMap A K (C.firstGenerator i))) ∈ R, (⟨_, h⟩ : R) ∉ 𝔔 := by
  have hg𝔟 : C.firstGenerator i ∈ 𝔠 * (𝔠 * IS) := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hg𝔠 : C.firstGenerator i ∈ 𝔠 := (Ideal.mul_le_left : 𝔠 * (𝔠 * IS) ≤ 𝔠) hg𝔟
  have hg𝔠' : C.firstGenerator i ∈ 𝔠 * IS := (Ideal.mul_le_right : 𝔠 * (𝔠 * IS) ≤ 𝔠 * IS) hg𝔟
  have hmem : ∀ d ∈ 𝔠 * (𝔠 * IS), φ (algebraMap A K d * Ring.inverse (algebraMap A K (C.firstGenerator i))) ∈ R :=
    fun d hd => hXR _ (ratio_mem_chain C hspan i hd)
  have hSS : Ideal.span ({x | x ∈ 𝔠 ∧ x ∈ nonZeroDivisors A} * {x | x ∈ 𝔠 * IS ∧ x ∈ nonZeroDivisors A}) =
      𝔠 * (𝔠 * IS) := by
    rw [← Ideal.span_mul_span', span_nonZeroDivisors_inter_eq hfin 𝔠 hg𝔠 hnz, span_nonZeroDivisors_inter_eq hfin (𝔠 * IS) hg𝔠' hnz]
  by_contra hcon
  push Not at hcon
  have key : ∀ y ∈ Ideal.span ({x | x ∈ 𝔠 ∧ x ∈ nonZeroDivisors A} * {x | x ∈ 𝔠 * IS ∧ x ∈ nonZeroDivisors A}),
      ∀ h : φ (algebraMap A K y * Ring.inverse (algebraMap A K (C.firstGenerator i))) ∈ R, (⟨_, h⟩ : R) ∈ 𝔔 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, c', hc', rfl⟩ := Set.mem_mul.1 hx
      exact fun h => hcon c c' hc.1 hc'.1 hc.2 hc'.2 h
    | zero =>
      intro h
      have e : (⟨_, h⟩ : R) = 0 := Subtype.ext (by simp)
      rw [e]; exact 𝔔.zero_mem
    | add x y hx' hy' hx hy =>
      intro h
      have e : (⟨_, h⟩ : R) = ⟨_, hmem x (by rw [← hSS]; exact hx')⟩ + ⟨_, hmem y (by rw [← hSS]; exact hy')⟩ :=
        Subtype.ext (by simp [add_mul])
      rw [e]; exact 𝔔.add_mem (hx _) (hy _)
    | smul r x hx' hx =>
      intro h
      have hr : φ (algebraMap A K r) = algebraMap B KB (a r) := by
        have := RingHom.congr_fun hφ r
        simpa using this
      have e : (⟨_, h⟩ : R) = algebraMap B R (a r) * ⟨_, hmem x (by rw [← hSS]; exact hx')⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, smul_eq_mul, map_mul, hr]
        ring
      rw [e]; exact 𝔔.mul_mem_left _ (hx _)
  have hu := isUnit_algebraMap_of_mem_nonZeroDivisors (K := K) hnz
  have h1 : φ (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (C.firstGenerator i))) ∈ R := by
    rw [Ring.mul_inverse_cancel _ hu, map_one]; exact R.one_mem
  have := key (C.firstGenerator i) (by rw [hSS]; exact hg𝔟) h1
  have e : (⟨_, h1⟩ : R) = 1 := Subtype.ext (by simp [Ring.mul_inverse_cancel _ hu])
  rw [e] at this
  exact one_notMem_prime R 𝔔 this

theorem chartSet_mem_primeLocalization {𝔠 IS : Ideal A} {Q : BigradedData A K} (hQ : IsReesData Q 𝔠 IS) (C : ChartChain A K)
    (hspan : Ideal.span (Set.range C.firstGenerator) = 𝔠 * (𝔠 * IS)) (i : Fin C.numFirstCharts) (hnz : C.firstGenerator i ∈ nonZeroDivisors A)
    (φ : K →+* KB) (R : Subalgebra B KB) (hXR : ∀ x ∈ C.firstChart i, φ x ∈ R) (𝔔 : Ideal R) [𝔔.IsPrime]
    {c c' : A} (hcc : c * c' ∈ nonZeroDivisors A)
    (h : φ (algebraMap A K (c * c') * Ring.inverse (algebraMap A K (C.firstGenerator i))) ∈ R) (hq : (⟨_, h⟩ : R) ∉ 𝔔) :
    ∀ z ∈ diagonalFractionSet Q c c', φ z ∈ primeLocalization R 𝔔 := by
  rintro _ ⟨j, x, hx, rfl⟩
  have hg𝔟 : C.firstGenerator i ∈ 𝔠 * (𝔠 * IS) := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hGu := isUnit_algebraMap_of_mem_nonZeroDivisors (K := K) hnz
  have hEu := isUnit_algebraMap_of_mem_nonZeroDivisors (K := K) hcc
  have h1 : x * Ring.inverse (algebraMap A K (C.firstGenerator i)) ^ j ∈ C.firstChart i :=
    NormalizedChartCompatibility.mul_inverse_pow_mem_blowupChartAlgebra Q 𝔠 IS hQ C.firstGenerator hspan (C.firstGenerator i) hnz hg𝔟 j hx
  have hv : φ (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (c * c'))) ∈ primeLocalization R 𝔔 := by
    refine ⟨⟨_, h⟩, hq, ?_⟩
    have e : φ (algebraMap A K (c * c') * Ring.inverse (algebraMap A K (C.firstGenerator i))) *
        φ (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (c * c'))) = 1 := by
      rw [← map_mul, show algebraMap A K (c * c') * Ring.inverse (algebraMap A K (C.firstGenerator i)) *
          (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (c * c'))) =
          (algebraMap A K (c * c') * Ring.inverse (algebraMap A K (c * c'))) *
            (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (C.firstGenerator i))) by ring,
        Ring.mul_inverse_cancel _ hGu, Ring.mul_inverse_cancel _ hEu, mul_one, map_one]
    convert R.one_mem using 1
  have e : x * Ring.inverse (algebraMap A K (c * c')) ^ j = (x * Ring.inverse (algebraMap A K (C.firstGenerator i)) ^ j) *
      (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (c * c'))) ^ j := by
    calc x * Ring.inverse (algebraMap A K (c * c')) ^ j =
        x * Ring.inverse (algebraMap A K (c * c')) ^ j *
          (algebraMap A K (C.firstGenerator i) * Ring.inverse (algebraMap A K (C.firstGenerator i))) ^ j := by
          rw [Ring.mul_inverse_cancel _ hGu, one_pow, mul_one]
      _ = _ := by ring
  rw [e, map_mul, map_pow]
  exact (primeLocalization R 𝔔).mul_mem (mem_primeLocalization_of_mem R 𝔔 (hXR _ h1)) ((primeLocalization R 𝔔).pow_mem hv j)

def SingleMapChartHypothesis (k : Type u) [Field k] [Algebra k A] (𝔠 : Ideal A) (Q : BigradedData A K) (a : A →+* B) (φ : K →+* KB)
    (YX NS : B → B → Set KB) : Prop :=
  ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)),
    c ∈ 𝔠 → c' ∈ 𝔠 * Q.baseIdeal → c * c' ∈ nonZeroDivisors A →
    Algebra.adjoin B (YX (a c) (a c')) = Algebra.adjoin B (φ '' diagonalFractionSet Q c c') ∧
    Submodule.span (Algebra.adjoin B (YX (a c) (a c'))) (φ '' normalizedChartSet k Q c c' hc hc') =
      Submodule.span (Algebra.adjoin B (YX (a c) (a c'))) (NS (a c) (a c'))

def PairChartHypothesis (𝔠 : Ideal A) (Q : BigradedData A K) (a₁ a₂ : A →+* B) (YX NS : B → B → Set KB) : Prop :=
  ∀ c₁ c₁' c₂ c₂' : A, c₁ ∈ 𝔠 → c₁' ∈ 𝔠 * Q.baseIdeal → c₁ * c₁' ∈ nonZeroDivisors A →
    c₂ ∈ 𝔠 → c₂' ∈ 𝔠 * Q.baseIdeal → c₂ * c₂' ∈ nonZeroDivisors A →
    Submodule.span (Algebra.adjoin B (YX (a₁ c₁) (a₁ c₁') ∪ YX (a₂ c₂) (a₂ c₂'))) (NS (a₁ c₁) (a₁ c₁')) =
      Submodule.span (Algebra.adjoin B (YX (a₁ c₁) (a₁ c₁') ∪ YX (a₂ c₂) (a₂ c₂'))) (NS (a₂ c₂) (a₂ c₂'))

theorem exists_chart_locally_spanned (k : Type u) [Field k] [Algebra k A] [IsReduced A] (hfin : (minimalPrimes A).Finite)
    {𝔞 𝔠 : Ideal A} {Q : BigradedData A K} (hQ : IsReesData Q 𝔠 Q.baseIdeal) {C : ChartChain A K}
    (hC : IsRegularChartChain 𝔞 𝔠 Q.baseIdeal C) (hN : GeneratorSpansMatchChartSets k 𝔠 Q C.firstChart (fun i => Set.range (C.secondGenerator i)))
    (a : A →+* B) (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp a)
    (YX NS : B → B → Set KB) (h2 : SingleMapChartHypothesis k 𝔠 Q a φ YX NS) (i : Fin C.numFirstCharts)
    (R : Subalgebra B KB) (hXR : ∀ x ∈ C.firstChart i, φ x ∈ R) (𝔔 : Ideal R) [𝔔.IsPrime] :
    ∃ c c' : A, c ∈ 𝔠 ∧ c' ∈ 𝔠 * Q.baseIdeal ∧ c * c' ∈ nonZeroDivisors A ∧
      Algebra.adjoin B (YX (a c) (a c')) ≤ primeLocalization R 𝔔 ∧
      LocallySpannedBy R 𝔔 (φ '' Set.range (C.secondGenerator i)) (NS (a c) (a c')) ∧
      LocallySpannedBy R 𝔔 (NS (a c) (a c')) (φ '' Set.range (C.secondGenerator i)) := by
  obtain ⟨hspan, hccnz, -⟩ := hC
  obtain ⟨c, c', hc, hc', hcn, hcn', h, hq⟩ := exists_chart_notMem_prime hfin C hspan i (hccnz i) a φ hφ R hXR 𝔔
  have hcc : c * c' ∈ nonZeroDivisors A := Submonoid.mul_mem _ hcn hcn'
  have hM : algebraMap A K c ∈ Q.piece (0 + 1, 0) := ChainConstruction.algebraMap_mem_degree_one_zero hQ hc
  have hM' : algebraMap A K c' ∈ Q.piece (0, 0 + 1) := ChainConstruction.algebraMap_mem_degree_zero_one hQ hc'
  have hXX := chartSet_mem_primeLocalization hQ C hspan i (hccnz i) φ R hXR 𝔔 hcc h hq
  obtain ⟨hadj, hsp⟩ := h2 c c' hM hM' hc hc' hcc
  have hYD : Algebra.adjoin B (YX (a c) (a c')) ≤ primeLocalization R 𝔔 := by
    rw [hadj, Algebra.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact hXX z hz
  have hR1 : ∀ r ∈ Algebra.adjoin A ((C.firstChart i : Set K) ∪ diagonalFractionSet Q c c'), φ r ∈ primeLocalization R 𝔔 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact mem_primeLocalization_of_mem R 𝔔 (hXR x hx)
      · exact hXX x hx
    | algebraMap r =>
      have := RingHom.congr_fun hφ r
      simp only [RingHom.comp_apply] at this
      rw [this]; exact (primeLocalization R 𝔔).algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact (primeLocalization R 𝔔).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (primeLocalization R 𝔔).mul_mem hx hy
  have hNn : Submodule.span (Algebra.adjoin A ((C.firstChart i : Set K) ∪ diagonalFractionSet Q c c')) (Set.range (C.secondGenerator i)) =
      Submodule.span (Algebra.adjoin A ((C.firstChart i : Set K) ∪ diagonalFractionSet Q c c')) (normalizedChartSet k Q c c' hM hM') :=
    hN i c c' hM hM' hc hc' hcc
  have g1 := locallySpannedBy_of_span (R := R) (𝔔 := 𝔔) φ _ hR1 (fun x hx => hNn ▸ Submodule.subset_span hx)
  have g2 := locallySpannedBy_of_span (R := R) (𝔔 := 𝔔) φ _ hR1 (fun x hx => hNn.symm ▸ Submodule.subset_span hx)
  obtain ⟨g3, g4⟩ := locallySpannedBy_of_span_eq _ hYD hsp
  exact ⟨c, c', hc, hc', hcc, hYD, locallySpannedBy_trans g1 g3, locallySpannedBy_trans g4 g2⟩

theorem blowupCenterClause_of_hypotheses (k : Type u) [Field k] [Algebra k A] [IsReduced A] (hfin : (minimalPrimes A).Finite)
    {𝔞 𝔠 IS : Ideal A} {Q : BigradedData A K} (hQ : IsReesData Q 𝔠 IS) {C : ChartChain A K}
    (hC : IsRegularChartChain 𝔞 𝔠 IS C) (hN : GeneratorSpansMatchChartSets k 𝔠 Q C.firstChart (fun i => Set.range (C.secondGenerator i)))
    (a₁ a₂ : A →+* B) (φ₁ φ₂ : K →+* KB) (hφ₁ : φ₁.comp (algebraMap A K) = (algebraMap B KB).comp a₁)
    (hφ₂ : φ₂.comp (algebraMap A K) = (algebraMap B KB).comp a₂) (YX NS : B → B → Set KB)
    (h2₁ : SingleMapChartHypothesis k 𝔠 Q a₁ φ₁ YX NS) (h2₂ : SingleMapChartHypothesis k 𝔠 Q a₂ φ₂ YX NS) (h1 : PairChartHypothesis 𝔠 Q a₁ a₂ YX NS)
    (y : Ideal B) [y.IsPrime] : GeneratorSpansAgreeNear C y φ₁ φ₂ := by
  have hIS : Q.baseIdeal = IS := hQ.1
  subst hIS
  intro i i'
  have hX₁ : ∀ x ∈ C.firstChart i, φ₁ x ∈ Algebra.adjoin B ((φ₁ '' (C.firstChart i : Set K)) ∪ φ₂ '' (C.firstChart i' : Set K)) :=
    fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hX₂ : ∀ x ∈ C.firstChart i', φ₂ x ∈ Algebra.adjoin B ((φ₁ '' (C.firstChart i : Set K)) ∪ φ₂ '' (C.firstChart i' : Set K)) :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hS₁ : φ₁ '' Set.range (C.secondGenerator i) ⊆ Algebra.adjoin B ((φ₁ '' (C.firstChart i : Set K)) ∪ φ₂ '' (C.firstChart i' : Set K)) := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩; exact hX₁ _ (hC.2.2.1 i l).1
  have hS₂ : φ₂ '' Set.range (C.secondGenerator i') ⊆ Algebra.adjoin B ((φ₁ '' (C.firstChart i : Set K)) ∪ φ₂ '' (C.firstChart i' : Set K)) := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩; exact hX₂ _ (hC.2.2.1 i' l).1
  apply agreeNear_of_primes ((Set.finite_range _).image _) ((Set.finite_range _).image _) hS₁ hS₂
  intro 𝔔 _ _
  obtain ⟨c₁, c₁', hc₁, hc₁', hcc₁, hY₁, g₁, g₁'⟩ := exists_chart_locally_spanned k hfin hQ hC hN a₁ φ₁ hφ₁ YX NS h2₁ i _ hX₁ 𝔔
  obtain ⟨c₂, c₂', hc₂, hc₂', hcc₂, hY₂, g₂, g₂'⟩ := exists_chart_locally_spanned k hfin hQ hC hN a₂ φ₂ hφ₂ YX NS h2₂ i' _ hX₂ 𝔔
  have hRY : Algebra.adjoin B (YX (a₁ c₁) (a₁ c₁') ∪ YX (a₂ c₂) (a₂ c₂')) ≤ primeLocalization _ 𝔔 := by
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact hY₁ (Algebra.subset_adjoin hz)
    · exact hY₂ (Algebra.subset_adjoin hz)
  obtain ⟨g₃, g₃'⟩ := locallySpannedBy_of_span_eq _ hRY (h1 c₁ c₁' c₂ c₂' hc₁ hc₁' hcc₁ hc₂ hc₂' hcc₂)
  exact le_antisymm (map_le_of_locallySpannedBy hS₁ hS₂ (locallySpannedBy_trans g₁ (locallySpannedBy_trans g₃ g₂')))
    (map_le_of_locallySpannedBy hS₂ hS₁ (locallySpannedBy_trans g₂ (locallySpannedBy_trans g₃' g₁')))

end

section

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes

attribute [local instance] globalSectionsAlgebra

theorem mem_nonZeroDivisors_of_isUnit_fractionRing {B : Type u} [CommRing B] {b : B} (h : IsUnit (algebraMap B (FractionRing B) b)) :
    b ∈ nonZeroDivisors B := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply IsFractionRing.injective B (FractionRing B)
  have := congrArg (algebraMap B (FractionRing B)) hz
  rw [map_mul, map_zero] at this
  rw [map_zero]
  exact h.mul_left_eq_zero.1 this

theorem blowupCenter_clause_of_smooth_pair : GeneratorSpansAgreeForSmoothPairs.{u} := by
  intro k _ _ _ p _ _ j R W w G C hC hN B _ _ _ _ P y _
  haveI : IsAffine W.scheme := G.isAffine
  haveI : Algebra.FiniteType k Γ(W.scheme, ⊤) := finiteType_base W
  haveI : IsReduced Γ(W.scheme, ⊤) := isReduced_base W
  haveI : IsNoetherianRing Γ(W.scheme, ⊤) := isNoetherianRing_base W
  classical
  have hQ := G.isRees
  have hIS : G.reesData.baseIdeal = singularLocusIdeal R W := hQ.1
  obtain ⟨QB, hQB⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalBirees_exists B (FractionRing B)
    ((G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B)) ((singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B))
  have e𝔠 : (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₂ : Γ(W.scheme, ⊤) →+* B) =
      (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) := by
    have h𝔞' : G.towerIdeal.map (P.a₁ : Γ(W.scheme, ⊤) →+* B) = G.towerIdeal.map (P.a₂ : Γ(W.scheme, ⊤) →+* B) := P.map_first_ideal_eq
    have hIS' : (singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) = (singularLocusIdeal R W).map (P.a₂ : Γ(W.scheme, ⊤) →+* B) := P.map_second_ideal_eq
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow, h𝔞', hIS']
  have hFG : QB.bigradedAlgebra.FG := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalBirees_fg k B (FractionRing B) _ _ QB hQB
  let YX : B → B → Set (FractionRing B) := fun b b' => diagonalFractionSet QB b b'
  let NS : B → B → Set (FractionRing B) := fun b b' =>
    if h : algebraMap B (FractionRing B) b ∈ QB.piece (0 + 1, 0) ∧ algebraMap B (FractionRing B) b' ∈ QB.piece (0, 0 + 1)
    then blowupCenterSetShift k QB P.relativeDimension b b' h.1 h.2 else ∅
  have hmem : ∀ (a : Γ(W.scheme, ⊤) →ₐ[k] B),
      (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (a : Γ(W.scheme, ⊤) →+* B) =
        (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) →
      (singularLocusIdeal R W).map (a : Γ(W.scheme, ⊤) →+* B) = (singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) →
      ∀ c c', c ∈ G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent → c' ∈ (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) * singularLocusIdeal R W →
        algebraMap B (FractionRing B) (a c) ∈ QB.piece (0 + 1, 0) ∧
        algebraMap B (FractionRing B) (a c') ∈ QB.piece (0, 0 + 1) ∧
        a c ∈ (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) ∧
        a c' ∈ (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) *
          (singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) := by
    intro a h𝔠a hISa c c' hc hc'
    have m : a c ∈ (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) := by
      rw [← h𝔠a]; exact Ideal.mem_map_of_mem (a : Γ(W.scheme, ⊤) →+* B) hc
    have m' : a c' ∈ (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) *
        (singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) := by
      rw [← h𝔠a, ← hISa, ← Ideal.map_mul]; exact Ideal.mem_map_of_mem (a : Γ(W.scheme, ⊤) →+* B) hc'
    exact ⟨ChainConstruction.algebraMap_mem_degree_one_zero hQB m, ChainConstruction.algebraMap_mem_degree_zero_one hQB m', m, m'⟩
  have hnzd : ∀ (a : Γ(W.scheme, ⊤) →ₐ[k] B) (φ : FractionRing Γ(W.scheme, ⊤) →+* FractionRing B),
      φ.comp (algebraMap _ _) = (algebraMap B (FractionRing B)).comp (a : Γ(W.scheme, ⊤) →+* B) →
      ∀ c c' : Γ(W.scheme, ⊤), c * c' ∈ nonZeroDivisors Γ(W.scheme, ⊤) → a c * a c' ∈ nonZeroDivisors B := by
    intro a φ hφ c c' hn
    rw [← map_mul]
    apply mem_nonZeroDivisors_of_isUnit_fractionRing
    have := (isUnit_algebraMap_of_mem_nonZeroDivisors (K := FractionRing Γ(W.scheme, ⊤)) hn).map φ
    rw [← RingHom.comp_apply, hφ, RingHom.comp_apply] at this
    exact this
  have h2 : ∀ (a : Γ(W.scheme, ⊤) →ₐ[k] B) (φ : FractionRing Γ(W.scheme, ⊤) →+* FractionRing B),
      (a : Γ(W.scheme, ⊤) →+* B).Smooth →
      (letI := (a : Γ(W.scheme, ⊤) →+* B).toAlgebra; Module.Free B (KaehlerDifferential Γ(W.scheme, ⊤) B) ∧
        Module.finrank B (KaehlerDifferential Γ(W.scheme, ⊤) B) = P.relativeDimension) →
      φ.comp (algebraMap _ _) = (algebraMap B (FractionRing B)).comp (a : Γ(W.scheme, ⊤) →+* B) →
      (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (a : Γ(W.scheme, ⊤) →+* B) =
        (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) →
      (singularLocusIdeal R W).map (a : Γ(W.scheme, ⊤) →+* B) = (singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) →
      SingleMapChartHypothesis k (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData (a : Γ(W.scheme, ⊤) →+* B) φ YX NS := by
    intro a φ hsm hfr hφ h𝔠a hISa c c' hc hc' hc𝔠 hc'𝔠 hnz
    rw [hIS] at hc'𝔠
    obtain ⟨hcB, hc'B, -, -⟩ := hmem a h𝔠a hISa c c' hc𝔠 hc'𝔠
    letI : Algebra Γ(W.scheme, ⊤) B := (a : Γ(W.scheme, ⊤) →+* B).toAlgebra
    haveI : IsScalarTower k Γ(W.scheme, ⊤) B := IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    haveI : Algebra.Smooth Γ(W.scheme, ⊤) B := hsm
    have hQB' : IsReesData QB ((G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (algebraMap Γ(W.scheme, ⊤) B))
        ((singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B)) := by
      have e1 : (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (algebraMap Γ(W.scheme, ⊤) B) =
          (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) := h𝔠a
      have e2 : (singularLocusIdeal R W).map (algebraMap Γ(W.scheme, ⊤) B) = (singularLocusIdeal R W).map (P.a₁ : Γ(W.scheme, ⊤) →+* B) := hISa
      rw [e1, e2]; exact hQB
    refine ⟨adjoin_chartSet_baseChange k _ _ B _ φ hφ _ _ G.reesData QB hQ hQB' c c' hnz, ?_⟩
    have hNS : NS ((a : Γ(W.scheme, ⊤) →+* B) c) ((a : Γ(W.scheme, ⊤) →+* B) c') =
        blowupCenterSetShift k QB P.relativeDimension (a c) (a c') hcB hc'B := dif_pos ⟨hcB, hc'B⟩
    have := span_map_blowupCenterSet k _ _ B _ P.relativeDimension hfr.1 hfr.2 φ hφ G.towerIdeal (singularLocusIdeal R W) G.idealExponent G.singularExponent G.one_le_idealExponent G.one_le_singularExponent _ rfl G.reesData QB hQ hQB'
      c c' hc hc' hcB hc'B hnz
    rw [hNS]
    exact this
  have h1 : PairChartHypothesis (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData (P.a₁ : Γ(W.scheme, ⊤) →+* B) (P.a₂ : Γ(W.scheme, ⊤) →+* B) YX NS := by
    intro c₁ c₁' c₂ c₂' hc₁ hc₁' hn₁ hc₂ hc₂' hn₂
    rw [hIS] at hc₁' hc₂'
    obtain ⟨hb₁, hb₁', m₁, m₁'⟩ := hmem P.a₁ rfl rfl c₁ c₁' hc₁ hc₁'
    obtain ⟨hb₂, hb₂', m₂, m₂'⟩ := hmem P.a₂ e𝔠 P.map_second_ideal_eq.symm c₂ c₂' hc₂ hc₂'
    have e1 : NS ((P.a₁ : Γ(W.scheme, ⊤) →+* B) c₁) ((P.a₁ : Γ(W.scheme, ⊤) →+* B) c₁') =
        blowupCenterSetShift k QB P.relativeDimension (P.a₁ c₁) (P.a₁ c₁') hb₁ hb₁' := dif_pos ⟨hb₁, hb₁'⟩
    have e2 : NS ((P.a₂ : Γ(W.scheme, ⊤) →+* B) c₂) ((P.a₂ : Γ(W.scheme, ⊤) →+* B) c₂') =
        blowupCenterSetShift k QB P.relativeDimension (P.a₂ c₂) (P.a₂ c₂') hb₂ hb₂' := dif_pos ⟨hb₂, hb₂'⟩
    have := span_blowupCenterSetShift_eq_overlap k _ _ QB hQB hFG P.relativeDimension hb₁ hb₁' hb₂ hb₂' m₁ m₁' m₂ m₂'
      (hnzd P.a₁ P.φ₁ P.comp_algebraMap₁ c₁ c₁' hn₁) (hnzd P.a₂ P.φ₂ P.comp_algebraMap₂ c₂ c₂' hn₂)
    rw [e1, e2]
    exact this
  exact blowupCenterClause_of_hypotheses k (minimalPrimes.finite_of_isNoetherianRing _) hQ hC hN (P.a₁ : Γ(W.scheme, ⊤) →+* B)
    (P.a₂ : Γ(W.scheme, ⊤) →+* B) P.φ₁ P.φ₂ P.comp_algebraMap₁ P.comp_algebraMap₂ YX NS
    (h2 P.a₁ P.φ₁ P.smooth₁ P.free₁ P.comp_algebraMap₁ rfl rfl) (h2 P.a₂ P.φ₂ P.smooth₂ P.free₂ P.comp_algebraMap₂ e𝔠 P.map_second_ideal_eq.symm) h1 y

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
