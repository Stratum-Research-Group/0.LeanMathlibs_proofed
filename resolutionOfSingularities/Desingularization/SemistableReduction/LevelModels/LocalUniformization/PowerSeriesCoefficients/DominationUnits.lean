import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RenameNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K)

theorem isUnitIn_of_residue_ne_zero [IsLocalRing z] (y : z) (h : IsLocalRing.residue z y ≠ 0) : IsUnitIn z (y : K) := by
  rw [isUnitIn_iff_isUnit]
  by_contra hy
  exact h ((IsLocalRing.residue_eq_zero_iff y).mpr ((IsLocalRing.mem_maximalIdeal y).mpr hy))

theorem mem_nonunitsIn_of_residue_eq_zero [IsLocalRing z] (y : z) (h : IsLocalRing.residue z y = 0) : (y : K) ∈ nonunitsIn z := by
  refine ⟨y.2, fun hu => ?_⟩
  rw [isUnitIn_iff_isUnit] at hu
  exact (IsLocalRing.mem_maximalIdeal y).mp ((IsLocalRing.residue_eq_zero_iff y).mp h) hu

theorem span_residue_eq_top [IsLocalRing z] {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → K)
    (hv : ∀ d i, v d i ∈ z)
    (hP : ∀ g : ι → K, (∀ i, g i ∈ z) → (∃ i, IsUnitIn z (g i)) → ∃ d, IsUnitIn z (∑ i, g i * v d i)) :
    Submodule.span (IsLocalRing.ResidueField z)
      (Set.range (fun d i => IsLocalRing.residue z ⟨v d i, hv d i⟩)) = ⊤ := by
  set vb : Δ → ι → IsLocalRing.ResidueField z := fun d i => IsLocalRing.residue z ⟨v d i, hv d i⟩ with hvb
  by_contra hW
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hW)
  set c : ι → IsLocalRing.ResidueField z := fun i => f (fun j => if i = j then 1 else 0) with hc
  have hfx : ∀ x : ι → IsLocalRing.ResidueField z, f x = ∑ i, x i * c i := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [map_sum, map_smul, smul_eq_mul, hc]
  have hex : ∃ i, c i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hf0
    apply LinearMap.ext; intro x
    rw [hfx x]
    simp [hne]
  have hs : ∀ i, ∃ y : z, IsLocalRing.residue z y = c i := fun i => IsLocalRing.residue_surjective (c i)
  choose y hy using hs
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨d, hd⟩ := hP (fun i => (y i : K)) (fun i => (y i).2) ⟨i₀, isUnitIn_of_residue_ne_zero z (y i₀) (by rw [hy]; exact hi₀)⟩
  set s : z := ∑ i, y i * ⟨v d i, hv d i⟩ with hs
  have hsK : (s : K) = ∑ i, (y i : K) * v d i := by
    rw [hs]; push_cast; rfl
  have hres : IsLocalRing.residue z s = 0 := by
    have hmem : vb d ∈ LinearMap.ker f := hWf (Submodule.subset_span ⟨d, rfl⟩)
    rw [LinearMap.mem_ker, hfx] at hmem
    rw [hs, RingHom.map_finsetSum]
    simp only [map_mul, hy]
    rw [← hmem]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  have := mem_nonunitsIn_of_residue_eq_zero z s hres
  rw [hsK] at this
  exact this.2 hd

end
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (φ : K →ₐ[k] K') (z : Subalgebra vk.integer K) (z' : Subalgebra vk.integer K')

theorem map_mem_map_iff {x : K} : φ x ∈ z.map (φ.restrictScalars vk.integer) ↔ x ∈ z := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← (RingHom.injective φ.toRingHom) hxy]
  · intro hx; exact ⟨x, hx, rfl⟩

theorem map_mem_of_dominates (hD : Dominates z' (z.map (φ.restrictScalars vk.integer))) {x : K} (hx : x ∈ z) : φ x ∈ z' :=
  hD.1 ((map_mem_map_iff φ z).mpr hx)

theorem isUnitIn_map_of_dominates (hD : Dominates z' (z.map (φ.restrictScalars vk.integer))) {x : K} (hx : IsUnitIn z x) : IsUnitIn z' (φ x) := by
  refine ⟨map_mem_of_dominates φ z z' hD hx.1, ?_, ?_⟩
  · intro h; exact hx.2.1 ((map_eq_zero_iff φ (RingHom.injective φ.toRingHom)).mp h)
  · rw [← map_inv₀]; exact map_mem_of_dominates φ z z' hD hx.2.2

theorem map_mem_nonunitsIn_of_dominates (hD : Dominates z' (z.map (φ.restrictScalars vk.integer))) {x : K} (hx : x ∈ nonunitsIn z) : φ x ∈ nonunitsIn z' := by
  apply hD.2
  refine ⟨(map_mem_map_iff φ z).mpr hx.1, fun h => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl; exact h.2.1 (map_zero φ)
  · have := h.2.2; rw [← map_inv₀] at this; exact (map_mem_map_iff φ z).mp this

theorem isLocalRing_of_dominates (hD : Dominates z' (z.map (φ.restrictScalars vk.integer))) (hz' : IsLocalSubalgebra z') : IsLocalRing z := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff] at ha hb ⊢
  intro hab
  have ha' : (a : K) ∈ nonunitsIn z := ⟨a.2, fun h => ha ((isUnitIn_iff_isUnit z a).mp h)⟩
  have hb' : (b : K) ∈ nonunitsIn z := ⟨b.2, fun h => hb ((isUnitIn_iff_isUnit z b).mp h)⟩
  have h1 := add_mem_nonunitsIn z' hz' (map_mem_nonunitsIn_of_dominates φ z z' hD ha') (map_mem_nonunitsIn_of_dominates φ z z' hD hb')
  rw [← map_add] at h1
  have h2 : IsUnitIn z ((a + b : z) : K) := (isUnitIn_iff_isUnit z _).mpr hab
  push_cast at h2
  exact h1.2 (isUnitIn_map_of_dominates φ z z' hD h2)

theorem exists_isUnitIn_sum_map_of_dominates (hD : Dominates z' (z.map (φ.restrictScalars vk.integer))) (hz' : IsLocalSubalgebra z') {ι Δ : Type} [Fintype ι] [DecidableEq ι]
    (v : Δ → ι → K) (hv : ∀ d i, v d i ∈ z)
    (hP : ∀ g : ι → K, (∀ i, g i ∈ z) → (∃ i, IsUnitIn z (g i)) → ∃ d, IsUnitIn z (∑ i, g i * v d i))
    (g' : ι → K') (hg' : ∀ i, g' i ∈ z') (hu : ∃ i, IsUnitIn z' (g' i)) :
    ∃ d, IsUnitIn z' (∑ i, g' i * φ (v d i)) := by
  have := isLocalRing_of_dominates φ z z' hD hz'
  obtain ⟨i₀, hi₀⟩ := hu
  by_contra hno
  simp only [not_exists] at hno
  have hsp := span_residue_eq_top z v hv hP
  have hmem : (fun j => if i₀ = j then (1 : IsLocalRing.ResidueField z) else 0) ∈
      Submodule.span (IsLocalRing.ResidueField z)
        (Set.range (fun d i => IsLocalRing.residue z ⟨v d i, hv d i⟩)) := by
    rw [hsp]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hs : ∀ d, ∃ y : z, IsLocalRing.residue z y = c d := fun d => IsLocalRing.residue_surjective (c d)
  choose y hy using hs
  set S := c.support with hS
  set δ : ι → K := fun i => if i₀ = i then 1 else 0 with hδ
  have hr : ∀ i, (δ i - ∑ d ∈ S, (y d : K) * v d i) ∈ nonunitsIn z := by
    intro i
    have hci : ∑ d ∈ S, c d * IsLocalRing.residue z ⟨v d i, hv d i⟩ = if i₀ = i then 1 else 0 := by
      have := congrFun hc i
      simpa [Finsupp.sum, Finset.sum_apply] using this
    by_cases h : i₀ = i
    · have := mem_nonunitsIn_of_residue_eq_zero z (1 - ∑ d ∈ S, y d * ⟨v d i, hv d i⟩) (by
        rw [RingHom.map_sub, map_one, RingHom.map_finsetSum]; simp only [map_mul, hy]; rw [hci, if_pos h, sub_self])
      simpa [hδ, h] using this
    · have := mem_nonunitsIn_of_residue_eq_zero z (0 - ∑ d ∈ S, y d * ⟨v d i, hv d i⟩) (by
        rw [RingHom.map_sub, map_zero, RingHom.map_finsetSum]; simp only [map_mul, hy]; rw [hci, if_neg h, sub_self])
      simpa [hδ, h] using this
  have h1 : g' i₀ = ∑ i, g' i * φ (δ i) := by
    rw [Finset.sum_eq_single i₀]
    · simp [hδ]
    · intro b _ hb; simp [hδ, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have h2 : g' i₀ = (∑ i, g' i * φ (δ i - ∑ d ∈ S, (y d : K) * v d i)) +
      ∑ d ∈ S, φ (y d) * ∑ i, g' i * φ (v d i) := by
    rw [h1]
    simp only [map_sub, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := S)]
    have : ∀ i, ∀ d ∈ S, g' i * (φ (y d) * φ (v d i)) = φ (y d) * (g' i * φ (v d i)) := fun _ _ _ => by ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (this i)]
    ring
  have hA : (∑ i, g' i * φ (δ i - ∑ d ∈ S, (y d : K) * v d i)) ∈ nonunitsIn z' :=
    sum_mem_nonunitsIn z' hz' _ _ fun i _ => mul_mem_nonunitsIn z' (hg' i) (map_mem_nonunitsIn_of_dominates φ z z' hD (hr i))
  have hB : (∑ d ∈ S, φ (y d) * ∑ i, g' i * φ (v d i)) ∈ nonunitsIn z' := by
    refine sum_mem_nonunitsIn z' hz' _ _ fun d _ => mul_mem_nonunitsIn z' (map_mem_of_dominates φ z z' hD (y d).2) ⟨?_, hno d⟩
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hg' i) (map_mem_of_dominates φ z z' hD (hv d i))
  have := add_mem_nonunitsIn z' hz' hA hB
  rw [← h2] at this
  exact this.2 hi₀

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PairMonomials
