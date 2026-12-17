import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NormalizationIntegrality
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]
variable {ι : Type*} (t : ι → L) (B : ι → Subalgebra k L)

theorem exists_pow_ratio_mul_mem_normalization (hBt : ∀ i l, t l / t i ∈ B i)
    (hBx : ∀ a b, ∀ y ∈ B a, ∃ n : ℕ, (t a / t b) ^ n * y ∈ B b) (a b : ι) :
    ∀ y ∈ normalization (B a), ∃ n : ℕ, (t a / t b) ^ n * y ∈ normalization (B b) := by
  intro y hy
  set g := t a / t b with hg
  have hgB : g ∈ B b := hBt b a
  let E := Algebra.adjoin k ((B a : Set L) ∪ (B b : Set L))
  have hBbE : B b ≤ E := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hBaE : B a ≤ E := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hE : ∀ y ∈ E, ∃ d, (∃ n : ℕ, d = g ^ n) ∧ d * y ∈ B b := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · obtain ⟨n, hn⟩ := hBx a b x hx
        exact ⟨_, ⟨n, rfl⟩, hn⟩
      · exact ⟨1, ⟨0, by simp⟩, by rw [one_mul]; exact hx⟩
    | algebraMap r =>
      exact ⟨1, ⟨0, by simp⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨d₁, ⟨n₁, rfl⟩, hx⟩ := hx
      obtain ⟨d₂, ⟨n₂, rfl⟩, hy⟩ := hy
      refine ⟨g ^ (n₁ + n₂), ⟨_, rfl⟩, ?_⟩
      have : g ^ (n₁ + n₂) * (x + y) = g ^ n₂ * (g ^ n₁ * x) + g ^ n₁ * (g ^ n₂ * y) := by ring
      rw [this]
      exact (B b).add_mem ((B b).mul_mem ((B b).pow_mem hgB _) hx)
        ((B b).mul_mem ((B b).pow_mem hgB _) hy)
    | mul x y _ _ hx hy =>
      obtain ⟨d₁, ⟨n₁, rfl⟩, hx⟩ := hx
      obtain ⟨d₂, ⟨n₂, rfl⟩, hy⟩ := hy
      refine ⟨g ^ (n₁ + n₂), ⟨_, rfl⟩, ?_⟩
      have : g ^ (n₁ + n₂) * (x * y) = (g ^ n₁ * x) * (g ^ n₂ * y) := by ring
      rw [this]
      exact (B b).mul_mem hx hy
  obtain ⟨d, ⟨n, rfl⟩, hd⟩ := exists_mul_mem_normalization_of_le hBbE (fun d => ∃ n : ℕ, d = g ^ n) ⟨0, by simp⟩
    (fun _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ => ⟨n₁ + n₂, by rw [h₁, h₂, pow_add]⟩)
    (fun _ ⟨n, h⟩ => h ▸ (B b).pow_mem hgB n) hE y (normalization_mono hBaE hy)
  exact ⟨n, hd⟩

theorem spec_normalization_eq_setOf_ratio_mem (hB : ChartAxioms k) (ht0 : ∀ i, t i ≠ 0) (hBt : ∀ i l, t l / t i ∈ B i)
    (hBx : ∀ a b, ∀ y ∈ B a, ∃ n : ℕ, (t a / t b) ^ n * y ∈ B b) (b : ι) :
    spec (normalization (B b)) = {R | R ∈ (⋃ i, spec (normalization (B i))) ∧ ∀ l, t l / t b ∈ R} := by
  ext R
  constructor
  · intro hR
    have hle : normalization (B b) ≤ R := ((hB.spec_iff).1 hR).2.1
    exact ⟨Set.mem_iUnion.2 ⟨b, hR⟩, fun l => hle (le_normalization _ (hBt b l))⟩
  · rintro ⟨hRW, hl⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hRW
    obtain ⟨hloc, hCa, hfr⟩ := (hB.spec_iff).1 ha
    set g := t a / t b with hg
    have hg0 : g ≠ 0 := div_ne_zero (ht0 a) (ht0 b)
    have hginv : g⁻¹ = t b / t a := inv_div _ _
    have hgR : IsUnitIn R g := ⟨hl a, hg0, hginv ▸ hCa (le_normalization _ (hBt a b))⟩
    have hgCb : g ∈ normalization (B b) := le_normalization _ (hBt b a)
    have hCb : normalization (B b) ≤ R := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_pow_ratio_mul_mem_normalization t B hBt hBx b a y hy
      have : y = g ^ n * ((t b / t a) ^ n * y) := by
        rw [← mul_assoc, ← mul_pow, ← hginv, mul_inv_cancel₀ hg0, one_pow, one_mul]
      rw [this]
      exact R.mul_mem (R.pow_mem hgR.1 n) (hCa hn)
    refine (hB.spec_iff).2 ⟨hloc, hCb, fun x hx => ?_⟩
    obtain ⟨c, hc, d, hd, hdU, rfl⟩ := hfr x hx
    obtain ⟨n, hn⟩ := exists_pow_ratio_mul_mem_normalization t B hBt hBx a b c hc
    obtain ⟨m, hm⟩ := exists_pow_ratio_mul_mem_normalization t B hBt hBx a b d hd
    refine ⟨g ^ m * (g ^ n * c), (normalization (B b)).mul_mem ((normalization (B b)).pow_mem hgCb m) hn,
      g ^ n * (g ^ m * d), (normalization (B b)).mul_mem ((normalization (B b)).pow_mem hgCb n) hm,
      isUnitIn_mul (isUnitIn_pow hgR n) (isUnitIn_mul (isUnitIn_pow hgR m) hdU), ?_⟩
    have hgmn : g ^ m * g ^ n ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hg0)
    rw [show g ^ n * (g ^ m * d) = (g ^ m * g ^ n) * d by ring,
      show g ^ m * (g ^ n * c) = (g ^ m * g ^ n) * c by ring, mul_div_mul_left _ _ hgmn]

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]
variable {ι : Type*} (t : ι → L) (B : ι → Subalgebra k L)

theorem isNormalVariety_iUnion_spec_normalization (hB : ChartAxioms k) (hV : VarietyProperties k) (hNF : NormalizationFinite k) [Finite ι] [Nonempty ι]
    (ht0 : ∀ i, t i ≠ 0) (hBfg : ∀ i, (B i).FG) (hBfr : ∀ i, IsFractionField (B i)) (hBt : ∀ i l, t l / t i ∈ B i)
    (hBx : ∀ a b, ∀ y ∈ B a, ∃ n : ℕ, (t a / t b) ^ n * y ∈ B b) :
    IsNormalVariety (⋃ i, spec (normalization (B i))) := by
  have hch : ∀ i, IsNormalAffineChart (normalization (B i)) := fun i => (hNF (hBfg i) (hBfr i)).1
  refine ⟨⟨Set.range (fun i => normalization (B i)), Set.finite_range _, Set.range_nonempty _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hch i
  · rw [Set.biUnion_range]
  · intro R hR R' hR' O hO hOR hOR'
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hR
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hR'
    have hCa := ((hB.spec_iff).1 ha).2.1
    have hCb := ((hB.spec_iff).1 hb).2.1
    have hu0 : t b / t a ≠ 0 := div_ne_zero (ht0 b) (ht0 a)
    have huR : t b / t a ∈ R := hCa (le_normalization _ (hBt a b))
    have huinv : (t b / t a)⁻¹ ∈ R' := by
      rw [inv_div]
      exact hCb (le_normalization _ (hBt b a))
    have hUR : IsUnitIn R (t b / t a) := by
      by_contra hn
      have : t b / t a ∈ nonUnitsIn O := hOR.2 ⟨huR, hn⟩
      exact this.2 ⟨hOR.1 huR, hu0, hOR'.1 huinv⟩
    have hRb : R ∈ spec (normalization (B b)) := by
      rw [spec_normalization_eq_setOf_ratio_mem t B hB ht0 hBt hBx b]
      refine ⟨hR, fun l => ?_⟩
      have : t l / t b = (t l / t a) * (t b / t a)⁻¹ := by
        rw [inv_div, div_mul_div_comm, mul_comm (t a) (t b), mul_div_mul_right _ _ (ht0 a)]
      rw [this]
      exact R.mul_mem (hCa (le_normalization _ (hBt a l))) hUR.2.2
    have hloc : IsLocalSubalgebra O := (hB.val hO).1
    exact hV.dom_eq (hV.spec_var (hch b)) hRb hb hloc hOR hOR'

theorem isCoveredByHomogeneousCharts_iUnion_spec_normalization (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) {j : ℕ} (G : TorusGrading k L j)
    (hBfg : ∀ i, (B i).FG) (hBfr : ∀ i, IsFractionField (B i)) (hBinv : ∀ i, G.IsHomogeneous (B i)) :
    G.IsCoveredByHomogeneousCharts (⋃ i, spec (normalization (B i))) := by
  intro R hR
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
  exact ⟨_, (hNF (hBfg i) (hBfr i)).1, hNI (hBinv i) (hBfg i) (hBfr i), hi,
    Set.subset_iUnion (fun i => spec (normalization (B i))) i⟩

theorem isQuasiProjectiveOn_iUnion_spec_normalization (hB : ChartAxioms k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) {j : ℕ} (G : TorusGrading k L j) [Finite ι]
    (ht0 : ∀ i, t i ≠ 0) (htH : ∀ i, IsHomogeneous G (t i)) (hBfg : ∀ i, (B i).FG) (hBfr : ∀ i, IsFractionField (B i))
    (hBinv : ∀ i, G.IsHomogeneous (B i)) (hBt : ∀ i l, t l / t i ∈ B i)
    (hBx : ∀ a b, ∀ y ∈ B a, ∃ n : ℕ, (t a / t b) ^ n * y ∈ B b) :
    IsQuasiProjectiveOn G (⋃ i, spec (normalization (B i))) := by
  refine ⟨Set.range t, Set.finite_range t, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨ht0 b, htH b, normalization (B b), (hNF (hBfg b) (hBfr b)).1,
      hNI (hBinv b) (hBfg b) (hBfr b), ?_⟩
    rw [spec_normalization_eq_setOf_ratio_mem t B hB ht0 hBt hBx b]
    ext R
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range]
  · intro R hR
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hR
    refine ⟨t a, ⟨a, rfl⟩, ?_⟩
    rintro _ ⟨l, rfl⟩
    rw [spec_normalization_eq_setOf_ratio_mem t B hB ht0 hBt hBx a] at ha
    exact ha.2 l

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
