import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MonomialGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt
open scoped BigOperators
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ}

theorem exists_homogeneous_decomposition (G : TorusGrading k K n) {B : Subalgebra k K} (hB : G.IsHomogeneous B) (x : B) :
    ∃ c : (Fin n → ℤ) →₀ K, (∀ l, c l ∈ G.pc l ∧ c l ∈ B) ∧ (x : K) = c.sum (fun _ y => y) := by
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (hB (show (x : K) ∈ Subalgebra.toSubmodule B from x.2))
  exact ⟨c, fun l => ⟨(Submodule.mem_inf.1 (hc l)).1, (Submodule.mem_inf.1 (hc l)).2⟩, hsum.symm⟩

theorem sum_apply_sub_eq_sum (c : (Fin n → ℤ) →₀ K) (δ : Fin n → ℤ) (s : Finset (Fin n → ℤ))
    (hs : c.support.image (· + δ) ⊆ s) : ∑ u ∈ s, c (u - δ) = c.sum (fun _ y => y) := by
  classical
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    simp [Finsupp.sum]
  · intro u _ hu
    by_contra hne
    exact hu (Finset.mem_image.2 ⟨u - δ, Finsupp.mem_support_iff.2 hne, by simp⟩)

theorem exists_common_denominator_not_mem {B : Subalgebra k K} {q0 : Ideal B} (hq0 : q0.IsPrime) {N : ℕ} (r : Fin N → K)
    (hr : ∀ i, r i ∈ localizationAt B q0) : ∃ b : B, b ∉ q0 ∧ ∀ i, r i * b ∈ B := by
  classical
  choose a d hd hrd using fun i => (mem_localizationAt_iff hq0).1 (hr i)
  refine ⟨∏ i, d i, ?_, fun i => ?_⟩
  · intro hmem
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hq0)).1 hmem
    exact hd i hi
  · rw [hrd i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h0 : ((d i : B) : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.coe_ne_zero_of_not_mem (hd i)
    have : (a i : K) / (d i : K) * ((d i : B) * ∏ j ∈ Finset.univ.erase i, d j : B) =
        ((a i * ∏ j ∈ Finset.univ.erase i, d j : B) : K) := by
      push_cast
      field_simp
    rw [this]
    exact SetLike.coe_mem _

theorem mem_spanIn_localizationAt_of_mem_piece (G : TorusGrading k K n) {B : Subalgebra k K} (hB : G.IsHomogeneous B) {q q0 : Ideal B} (hq0 : q0.IsPrime)
    (hhom : ∀ x : B, IsHomogeneous G (x : K) → x ∈ q → x ∈ q0) {N : ℕ} (w : Fin N → K) (δ : Fin N → (Fin n → ℤ))
    (hw : ∀ i, w i ∈ G.pc (δ i)) {f : K} {l : Fin n → ℤ} (hf : f ∈ G.pc l)
    (hfs : f ∈ spanIn (localizationAt B q0) (Set.range w)) : f ∈ spanIn (localizationAt B q) (Set.range w) := by
  classical
  have hfs' : f ∈ Submodule.span (localizationAt B q0) (Set.range w) := hfs
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfs'
  obtain ⟨b, hbq0, hrb⟩ := exists_common_denominator_not_mem hq0 (fun i => (r i : K)) (fun i => (r i).2)
  have hfb : f * b = ∑ i, ((r i : K) * b) * w i := by
    rw [← hr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.smul_def]
    ring
  obtain ⟨d, hd, hbd⟩ := exists_homogeneous_decomposition G hB b
  choose c hc hac using fun i => exists_homogeneous_decomposition G hB ⟨(r i : K) * b, hrb i⟩
  let s : Finset (Fin n → ℤ) :=
    d.support.image (· + l) ∪ Finset.univ.biUnion (fun i => (c i).support.image (· + δ i))
  let V : (Fin n → ℤ) → K := fun u => f * d (u - l)
  let W : (Fin n → ℤ) → K := fun u => ∑ i, c i (u - δ i) * w i
  have hV : ∀ u, V u ∈ G.pc u := fun u => by
    have := G.mul _ _ _ _ hf (hd (u - l)).1
    simpa [V] using this
  have hW : ∀ u, W u ∈ G.pc u := fun u => by
    refine Submodule.sum_mem _ fun i _ => ?_
    have := G.mul _ _ _ _ (hc i (u - δ i)).1 (hw i)
    simpa using this
  have hsumV : ∑ u ∈ s, V u = f * b := by
    simp only [V]
    rw [← Finset.mul_sum, sum_apply_sub_eq_sum d l s Finset.subset_union_left, ← hbd]
  have hsumW : ∑ u ∈ s, W u = ∑ i, ((r i : K) * b) * w i := by
    simp only [W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_apply_sub_eq_sum (c i) (δ i) s ?_, ← hac i]
    exact (Finset.subset_biUnion_of_mem (fun i => (c i).support.image (· + δ i)) (Finset.mem_univ i)).trans
      Finset.subset_union_right
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq G.pc).1 G.indep s V W (fun u _ => ⟨hV u, hW u⟩)
    (by rw [hsumV, hsumW, hfb])
  obtain ⟨m, hm, hmq⟩ : ∃ m ∈ d.support, (⟨d m, (hd m).2⟩ : B) ∉ q0 := by
    by_contra hcon
    push Not at hcon
    apply hbq0
    have e : b = ∑ m ∈ d.support, (⟨d m, (hd m).2⟩ : B) := Subtype.ext (by rw [hbd]; simp [Finsupp.sum])
    rw [e]
    exact Ideal.sum_mem _ hcon
  have hmq' : (⟨d m, (hd m).2⟩ : B) ∉ q := fun h => hmq (hhom _ ⟨m, (hd m).1⟩ h)
  have hVW := heq (m + l) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
  simp only [V, W, add_sub_cancel_right] at hVW
  have hd0 : d m ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.coe_ne_zero_of_not_mem hmq'
  have hfe : f = ∑ i, (c i (m + l - δ i) * (d m)⁻¹) * w i := by
    calc f = f * d m * (d m)⁻¹ := by field_simp
      _ = ∑ i, (c i (m + l - δ i) * (d m)⁻¹) * w i := by
        rw [hVW, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  show f ∈ Submodule.span (localizationAt B q) (Set.range w)
  rw [hfe]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hco : c i (m + l - δ i) * (d m)⁻¹ ∈ localizationAt B q :=
    mul_mem (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt B q (hc i _).2) (inv_mem_localizationAt (b := ⟨d m, (hd m).2⟩) hmq')
  have : c i (m + l - δ i) * (d m)⁻¹ * w i = (⟨_, hco⟩ : localizationAt B q) • w i := by
    simp [Subalgebra.smul_def]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
