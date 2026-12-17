import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.SimplexIndex
namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

open Classical in
noncomputable def simplices {n : ℕ} {r : Fin n → ℕ} (s : WeightedPointConfig n r) (i : Fin n) : Finset (Finset (RatVec (r i))) :=
  (s.A i).powerset.filter (fun S => IsTight (s.A i) (s.w i) S)

theorem mem_simplices {n : ℕ} {r : Fin n → ℕ} (s : WeightedPointConfig n r) (i : Fin n) (S : Finset (RatVec (r i))) :
    S ∈ simplices s i ↔ IsTight (s.A i) (s.w i) S := by
  simp only [simplices, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem isTight_mono {r : ℕ} {B S T : Finset (RatVec r)} {g : RatVec r → ℚ} (hS : IsTight B g S) (hT : T ⊆ S) :
    IsTight B g T := by
  obtain ⟨hSB, m, hm, hmS⟩ := hS
  exact ⟨hT.trans hSB, m, hm, fun a ha => hmS a (hT ha)⟩

theorem isTight_of_isContactSet {r : ℕ} {B C : Finset (RatVec r)} {g : RatVec r → ℚ} {m : LinearForm r}
    (h : IsContactSet B g m C) : IsTight B g C :=
  ⟨fun a ha => ((h.2 a).1 ha).1, m, h.1, fun a ha => ((h.2 a).1 ha).2⟩

theorem exists_int_mul_of_den_dvd (q : ℚ) (d : ℕ) (h : q.den ∣ d) : ∃ k : ℤ, (d : ℚ) * q = k := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

def basisVec (r : ℕ) (k : Fin r) : RatVec r := fun j => if k = j then 1 else 0

theorem exists_int_natCast_smul_apply_of_isIntegral {r : ℕ} (m : LinearForm r) (d : ℕ) (hd : ∀ k : Fin r, ∃ z : ℤ, (d : ℚ) * m (basisVec r k) = z) :
    ∀ p, IsIntegral p → ∃ z : ℤ, ((d : ℚ) • m) p = z := by
  intro p hp
  choose z hz using hd
  choose y hy using hp
  refine ⟨∑ k, y k * z k, ?_⟩
  rw [LinearMap.smul_apply, LinearMap.pi_apply_eq_sum_univ m p, Finset.smul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hz k
  unfold basisVec at this
  rw [← this, hy k, smul_eq_mul, smul_eq_mul]
  ring

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem hasTriangulationOfIndexOne (h22 : ExistsFullContactSetMemCone) (h25 : ConeInterEqConeInterOfTight) (hExistsStrictMajorantOfTight : ExistsStrictMajorantOfTight) (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) : HasTriangulationOfIndexOne := by
  intro n r X s hX hs hsimp hidx
  have hm : ∀ i (S : Finset (RatVec (r i))), ∃ m : LinearForm (r i), IsTight (s.A i) (s.w i) S →
      (∀ a ∈ S, m a = s.w i a) ∧ ∀ a ∈ s.A i, a ∉ S → s.w i a < m a := by
    intro i S
    by_cases h : IsTight (s.A i) (s.w i) S
    · obtain ⟨m, hm1, hm2⟩ := hExistsStrictMajorantOfTight _ _ _ _ (hsimp i) h
      exact ⟨m, fun _ => ⟨hm1, hm2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mm hmm using hm
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℕ, ∀ i, F i = (∏ a ∈ s.A i, (s.w i a).den) *
      ∏ S ∈ ConeRefinement.simplices s i, ∏ k, (mm i S (ConeRefinement.basisVec (r i) k)).den := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∏ i, F i := ⟨_, rfl⟩
  have hFd : ∀ i, F i ∣ d := fun i => hd ▸ Finset.dvd_prod_of_mem F (Finset.mem_univ i)
  have hdpos : 0 < d := by
    rw [hd]
    refine Finset.prod_pos fun i _ => ?_
    rw [hF i]
    exact Nat.mul_pos (Finset.prod_pos fun a _ => (s.w i a).pos)
      (Finset.prod_pos fun S _ => Finset.prod_pos fun k _ => (mm i S _).pos)
  have hdw : ∀ i, ∀ a ∈ s.A i, (s.w i a).den ∣ d := by
    intro i a ha
    have h0 := hFd i
    rw [hF i] at h0
    exact (Finset.dvd_prod_of_mem (fun a => (s.w i a).den) ha).trans ((dvd_mul_right _ _).trans h0)
  have hdm : ∀ i, ∀ S ∈ ConeRefinement.simplices s i, ∀ k, (mm i S (ConeRefinement.basisVec (r i) k)).den ∣ d := by
    intro i S hS k
    have h0 := hFd i
    rw [hF i] at h0
    exact (Finset.dvd_prod_of_mem (fun k => (mm i S (ConeRefinement.basisVec (r i) k)).den) (Finset.mem_univ k)).trans
      ((Finset.dvd_prod_of_mem (fun S => ∏ k, (mm i S (ConeRefinement.basisVec (r i) k)).den) hS).trans
      ((dvd_mul_left _ _).trans h0))
  have hwint : ∀ i, ∀ a ∈ s.A i, ((⌊(d : ℚ) * s.w i a⌋ : ℤ) : ℚ) = d * s.w i a := by
    intro i a ha
    obtain ⟨k, hk⟩ := ConeRefinement.exists_int_mul_of_den_dvd _ _ (hdw i a ha)
    rw [hk, Int.floor_intCast]
  refine ⟨s.c, ConeRefinement.simplices s, fun i p => ⌊(d : ℚ) * s.w i p⌋, hs.cpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i S hS t ht
    rw [ConeRefinement.mem_simplices] at hS ⊢
    exact ConeRefinement.isTight_mono hS ht
  · intro i S hS v hv
    rw [ConeRefinement.mem_simplices] at hS
    exact hs.mem i v (hS.1 hv)
  · intro i S hS
    rw [ConeRefinement.mem_simplices] at hS
    refine ⟨hsimp i S hS, fun p hp hps => ?_⟩
    have h1 := hidx i S hS
    unfold RationalConeComplex.index at h1
    exact AddSubgroup.relIndex_eq_one.1 h1 ((ConeRefinement.mem_spanLattice X i s.c S p).2 ⟨hp, hps⟩)
  · intro i p hp
    have hp' : p ∈ finiteCone (s.A i) := by rw [hs.gen i]; exact hp
    have hpt : IsPointed (s.A i) := ⟨X.l i, fun a ha => by
      rw [(hs.mem i a ha).2.2]
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs.cpos)⟩
    obtain ⟨C, ⟨⟨m, hmc⟩, -⟩, hpC⟩ := h22 _ _ _ _ hpt hp'
    exact ⟨C, (ConeRefinement.mem_simplices s i C).2 (ConeRefinement.isTight_of_isContactSet hmc), hpC⟩
  · intro i S hS t ht
    rw [ConeRefinement.mem_simplices] at hS ht
    exact h25 _ _ _ _ _ (hsimp i) hS ht
  · intro j i hji S hS
    rw [ConeRefinement.mem_simplices] at hS ⊢
    exact (hSimplicesCompatibleWithFaces n r X s hX hs j i hji).1 S hS
  · intro j i hji t ht hsub
    rw [ConeRefinement.mem_simplices] at ht
    obtain ⟨S, hS, hSt⟩ := (hSimplicesCompatibleWithFaces n r X s hX hs j i hji).2 t ht hsub
    exact ⟨S, (ConeRefinement.mem_simplices s j S).2 hS, hSt⟩
  · intro j i hji S hS v hv
    rw [ConeRefinement.mem_simplices] at hS
    show ⌊(d : ℚ) * s.w i (X.g j i v)⌋ = ⌊(d : ℚ) * s.w j v⌋
    rw [hs.compw j i hji v (hS.1 hv)]
  · intro i S hS
    have hT := (ConeRefinement.mem_simplices s i S).1 hS
    obtain ⟨h1, h2⟩ := hmm i S hT
    refine ⟨(d : ℚ) • mm i S, ConeRefinement.exists_int_natCast_smul_apply_of_isIntegral _ _ fun k => ConeRefinement.exists_int_mul_of_den_dvd _ _ (hdm i S hS k), ?_, ?_⟩
    · intro v hv
      show ((d : ℚ) • mm i S) v = ((⌊(d : ℚ) * s.w i v⌋ : ℤ) : ℚ)
      rw [LinearMap.smul_apply, h1 v hv, hwint i v (hT.1 hv), smul_eq_mul]
    · intro t ht v hv hvS
      have hvA := ((ConeRefinement.mem_simplices s i t).1 ht).1 hv
      show ((⌊(d : ℚ) * s.w i v⌋ : ℤ) : ℚ) < ((d : ℚ) • mm i S) v
      rw [hwint i v hvA, LinearMap.smul_apply, smul_eq_mul]
      exact mul_lt_mul_of_pos_left (h2 v hvA hvS) (by exact_mod_cast hdpos)

end Desingularization.SemistableReduction.RationalConeComplexes
