import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Compat.Charts.PerronAlgorithm

namespace Foliation.Curves.Local.Derivations

open Finset

private noncomputable def intLinearCombination {r : ℕ} (g : Fin r → ℝ) : (Fin r → ℤ) →+ ℝ where
  toFun c := ∑ i, (c i : ℝ) * g i
  map_zero' := by simp
  map_add' c d := by simp [add_mul, Finset.sum_add_distrib]

private lemma intLinearCombination_apply {r : ℕ} (g : Fin r → ℝ) (c : Fin r → ℤ) : intLinearCombination g c = ∑ i, (c i : ℝ) * g i := rfl

private lemma intLinearCombination_zsmul {r : ℕ} (g : Fin r → ℝ) (n : ℤ) (c : Fin r → ℤ) :
    intLinearCombination g (n • c) = (n : ℝ) * intLinearCombination g c := by
  rw [map_zsmul, zsmul_eq_mul]

private lemma mem_closure_iff_intLinearCombination {r : ℕ} (g : Fin r → ℝ) (p : ℝ) :
    p ∈ AddSubgroup.closure (Set.range g) ↔ ∃ c : Fin r → ℤ, intLinearCombination g c = p := by
  constructor
  · intro hp
    induction hp using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Pi.single i 1, ?_⟩
      rw [intLinearCombination_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    | zero => exact ⟨0, _root_.map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx; obtain ⟨d, rfl⟩ := hy; exact ⟨c + d, map_add _ _ _⟩
    | neg x _ hx => obtain ⟨c, rfl⟩ := hx; exact ⟨-c, map_neg _ _⟩
  · rintro ⟨c, rfl⟩
    rw [intLinearCombination_apply]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← zsmul_eq_mul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

private lemma intLinearCombination_injective {r : ℕ} {g : Fin r → ℝ} (hg : LinearIndependent ℤ g) :
    Function.Injective (intLinearCombination g) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h1 : ∑ k, c k • g k = 0 := by simpa [intLinearCombination_apply, zsmul_eq_mul] using hc
  funext k; exact Fintype.linearIndependent_iff.1 hg c h1 k

theorem perronPositiveBasisExists : PerronPositiveBasisExists := by
  intro r g hg P hP
  choose! a ha using fun p (hp : p ∈ P) => (mem_closure_iff_intLinearCombination g p).1 (hP p hp).1
  obtain ⟨B, hBpos, hBS⟩ := Desingularization.SemistableReduction.Charts.perronPositiveBasis r g hg (P.image a) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    have := (hP p hp).2
    rw [← ha p hp, intLinearCombination_apply] at this
    exact this)
  set b : Fin r → ℝ := fun j => intLinearCombination g (B j) with hb

  have hexp : ∀ c : Fin r → ℤ, intLinearCombination g c = ∑ j, (B.repr c j : ℝ) * b j := by
    intro c
    conv_lhs => rw [← B.sum_repr c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intLinearCombination_zsmul]
  refine ⟨b, ?_, ?_, fun j => ?_, fun p hp => ?_⟩
  ·
    rw [Fintype.linearIndependent_iff]
    intro n hn
    have hn' : ∑ j, (n j : ℝ) * b j = 0 := by simpa [zsmul_eq_mul] using hn
    have h1 : intLinearCombination g (∑ j, n j • B j) = 0 := by
      rw [map_sum]; simp only [intLinearCombination_zsmul]; exact hn'
    have h2 : ∑ j, n j • B j = 0 := intLinearCombination_injective hg (by rw [h1, _root_.map_zero])
    have h3 := B.linearIndependent
    exact Fintype.linearIndependent_iff.1 h3 n h2
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact (mem_closure_iff_intLinearCombination g _).2 ⟨B j, rfl⟩
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      have : g i = intLinearCombination g (Pi.single i 1) := by
        rw [intLinearCombination_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [this, hexp]
      refine AddSubgroup.sum_mem _ fun j _ => ?_
      rw [← zsmul_eq_mul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) _
  · exact hBpos j
  · have hpos := hBS (a p) (Finset.mem_image_of_mem a hp)
    refine ⟨fun j => (B.repr (a p) j).toNat, ?_⟩
    have hp' := ha p hp
    rw [hexp] at hp'
    refine hp'.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    have := (hpos j).le
    exact_mod_cast (Int.toNat_of_nonneg this).symm

end Foliation.Curves.Local.Derivations
