import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace JouanolouTrick
section
variable {K K₁ : Type u} [Field K] [Field K₁] [Algebra K K₁] {M : ℕ}

theorem sum_unitCombination_mul_eq_one (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : s 0 ≠ 0) :
    ∑ b, unitCombination s z b * algebraMap K K₁ (s b) = 1 := by
  have h0 : algebraMap K K₁ (s 0) ≠ 0 := (map_ne_zero _).2 hs
  rw [Fin.sum_univ_succ]
  simp only [unitCombination, Fin.cases_zero, Fin.cases_succ, map_div₀]
  rw [div_mul_cancel₀ _ h0]
  have hc : ∑ x, z x / algebraMap K K₁ (s 0) * algebraMap K K₁ (s x.succ) =
      ∑ x, z x * (algebraMap K K₁ (s x.succ) / algebraMap K K₁ (s 0)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hc]; ring

theorem affineTorsorCoord_mem_adjoin_affineTorsorFiberCoords (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0) (a b : Fin (M + 1)) :
    affineTorsorCoord s z b a ∈ Algebra.adjoin K (Set.range (affineTorsorFiberCoords s z a)) := by
  have hne : ∀ b, b ≠ a → affineTorsorCoord s z b a ∈ Algebra.adjoin K (Set.range (affineTorsorFiberCoords s z a)) := by
    intro b hb
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hb
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  by_cases hb : b = a
  · subst hb
    have hsum := sum_unitCombination_mul_eq_one s z (hs 0)
    rw [Fin.sum_univ_succAbove _ b] at hsum
    have hsa : algebraMap K K₁ (s b) ≠ 0 := (map_ne_zero _).2 (hs b)
    have hkey : affineTorsorCoord s z b b = 1 - ∑ i, affineTorsorCoord s z (b.succAbove i) b * algebraMap K K₁ (s (b.succAbove i) / s b) := by
      simp only [affineTorsorCoord, map_div₀]
      rw [← hsum]
      have : ∀ i, unitCombination s z (b.succAbove i) * algebraMap K K₁ (s b) *
          (algebraMap K K₁ (s (b.succAbove i)) / algebraMap K K₁ (s b)) =
          unitCombination s z (b.succAbove i) * algebraMap K K₁ (s (b.succAbove i)) := fun i => by
        field_simp
      simp only [this]; ring
    rw [hkey]
    refine Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.sum_mem _ fun i _ => ?_)
    exact Subalgebra.mul_mem _ (hne _ (Fin.succAbove_ne b i)) (Subalgebra.algebraMap_mem _ _)
  · exact hne b hb

theorem coord_mem_adjoin_affineTorsorFiberCoords (s : Fin (M + 1) → K) (z : Fin M → K₁) (hs : ∀ i, s i ≠ 0) (a : Fin (M + 1)) (j : Fin M) :
    z j ∈ Algebra.adjoin K (Set.range (affineTorsorFiberCoords s z a)) := by
  have h := Subalgebra.mul_mem _ (affineTorsorCoord_mem_adjoin_affineTorsorFiberCoords s z hs a j.succ)
    (Subalgebra.algebraMap_mem (Algebra.adjoin K (Set.range (affineTorsorFiberCoords s z a))) (s 0 / s a))
  have h0 : algebraMap K K₁ (s 0) ≠ 0 := (map_ne_zero _).2 (hs 0)
  have ha : algebraMap K K₁ (s a) ≠ 0 := (map_ne_zero _).2 (hs a)
  convert h using 1
  simp only [affineTorsorCoord, unitCombination, Fin.cases_succ, map_div₀]
  field_simp

theorem affineTorsorFiberCoords_mem_adjoin (s : Fin (M + 1) → K) (z : Fin M → K₁) (a : Fin (M + 1)) (i : Fin M) :
    affineTorsorFiberCoords s z a i ∈ Algebra.adjoin K (Set.range z) := by
  have hz : ∀ j, z j ∈ Algebra.adjoin K (Set.range z) := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hphi : ∀ b, unitCombination s z b ∈ Algebra.adjoin K (Set.range z) := by
    intro b
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [unitCombination, Fin.cases_zero]
      rw [div_eq_mul_inv, ← map_inv₀]
      refine Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hz i) (Subalgebra.algebraMap_mem _ _)))
        (Subalgebra.algebraMap_mem _ _)
    · simp only [unitCombination, Fin.cases_succ]
      rw [div_eq_mul_inv, ← map_inv₀]
      exact Subalgebra.mul_mem _ (hz j) (Subalgebra.algebraMap_mem _ _)
  exact Subalgebra.mul_mem _ (hphi _) (Subalgebra.algebraMap_mem _ _)
end
end JouanolouTrick

theorem affineTorsorCoordsAlgebraicIndependent (Λ : Type u) [CommRing Λ] : AffineTorsorCoordsAlgebraicIndependent Λ := by
  intro K _ _ K₁ _ _ _ _ M s z hs hz a
  classical
  let T := Algebra.adjoin K (Set.range z)
  let z' : Fin M → T := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin M → T := fun i => ⟨affineTorsorFiberCoords s z a i, JouanolouTrick.affineTorsorFiberCoords_mem_adjoin s z a i⟩
  have : FaithfulSMul K T := (faithfulSMul_iff_algebraMap_injective K T).2 (algebraMap K T).injective
  have hz' : AlgebraicIndependent K z' := AlgebraicIndependent.of_comp T.val hz
  have halg : ∀ S : Subalgebra K T, S = ⊤ → Algebra.IsAlgebraic S T := fun S hS => ⟨fun t => by
    have ht : t ∈ S := hS ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (R := S) (A := T) ⟨t, ht⟩⟩
  have hzadj : Algebra.adjoin K (Set.range z') = ⊤ := by
    have h := Algebra.adjoin_adjoin_coe_preimage (R := K) (s := Set.range z)
    rw [← h]
    congr 1
    ext t; constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, hj⟩; exact ⟨j, Subtype.ext hj⟩
  have hwadj : Algebra.adjoin K (Set.range w') = ⊤ := by
    rw [eq_top_iff, ← hzadj, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have h := JouanolouTrick.coord_mem_adjoin_affineTorsorFiberCoords s z hs a j
    have hmap : Subalgebra.map T.val (Algebra.adjoin K (Set.range w')) =
        Algebra.adjoin K (Set.range (affineTorsorFiberCoords s z a)) := by
      rw [AlgHom.map_adjoin]; congr 1; ext x; simp [w']
    rw [← hmap] at h
    obtain ⟨t, ht, hteq⟩ := h
    have htz : t = z' j := Subtype.ext hteq
    exact htz ▸ ht
  have htb : IsTranscendenceBasis K z' := by
    have := halg _ hzadj
    exact hz'.isTranscendenceBasis_iff_isAlgebraic.2 this
  have hcard := htb.lift_cardinalMk_eq_trdeg
  have := halg _ hwadj
  have htb' : IsTranscendenceBasis K w' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K w' hcard.le
  exact htb'.1.map' (f := T.val) Subtype.val_injective
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
