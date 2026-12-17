import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.WeightZeroCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion

universe u

variable {J : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {I : Ideal S} (𝒢 : GradedModPowers S I J) (θ : S →+* S')
  {h : S} {d : Fin J → ℤ} (hh : h ∈ 𝒢.𝒜 d) {v : S'} (hv : θ h * v = 1)

theorem pow_mem_homogeneous {h : S} {d : Fin J → ℤ} (hh : h ∈ 𝒢.𝒜 d) (k : ℕ) : h ^ k ∈ 𝒢.𝒜 (k • d) := by
  induction k with
  | zero => simpa using GradingModPowers.one_mem_homogeneous_zero 𝒢
  | succ k ih => rw [pow_succ, succ_nsmul]; exact GradingModPowers.mul_mem_homogeneous 𝒢 ih hh

def awayLimitPiece (l : Fin J → ℤ) : AddSubgroup S' where
  carrier := {z | ∀ M : ℕ, ∃ (s : S) (k : ℕ), s ∈ 𝒢.𝒜 (l + k • d) ∧ z - θ s * v ^ k ∈ (I.map θ) ^ M}
  zero_mem' := fun _ => ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := fun {a b} ha hb M => by
    obtain ⟨s, k, hs, e⟩ := ha M
    obtain ⟨s', k', hs', e'⟩ := hb M
    refine ⟨s * h ^ k' + s' * h ^ k, k + k', add_mem ?_ ?_, ?_⟩
    · have := GradingModPowers.mul_mem_homogeneous 𝒢 hs (pow_mem_homogeneous 𝒢 hh k')
      rwa [add_assoc, ← add_nsmul] at this
    · have := GradingModPowers.mul_mem_homogeneous 𝒢 hs' (pow_mem_homogeneous 𝒢 hh k)
      rwa [add_assoc, ← add_nsmul, add_comm k'] at this
    · have h1 : ∀ n : ℕ, θ h ^ n * v ^ n = 1 := fun n => by rw [← mul_pow, hv, one_pow]
      have e2 : a + b - θ (s * h ^ k' + s' * h ^ k) * v ^ (k + k') = (a - θ s * v ^ k) + (b - θ s' * v ^ k') := by
        simp only [map_add, map_mul, map_pow, pow_add]
        linear_combination (-(θ s * v ^ k)) * h1 k' - (θ s' * v ^ k') * h1 k
      rw [e2]; exact add_mem e e'
  neg_mem' := fun {a} ha M => by
    obtain ⟨s, k, hs, e⟩ := ha M
    refine ⟨-s, k, neg_mem hs, ?_⟩
    rw [map_neg, neg_mul, ← neg_sub']; exact neg_mem e

theorem mul_pow_mem_awayLimitPiece {l : Fin J → ℤ} {s : S} {k : ℕ} (hs : s ∈ 𝒢.𝒜 (l + k • d)) : θ s * v ^ k ∈ awayLimitPiece 𝒢 θ hh hv l :=
  fun _ => ⟨s, k, hs, by simp⟩

theorem nonempty_gradedRing_away {B T : Type u} [CommRing B] [CommRing T] (𝒜 : (Fin J → ℤ) → AddSubgroup B) [GradedRing 𝒜] (j : B →+* T)
    {h : B} {d : Fin J → ℤ} (hh : h ∈ 𝒜 d) {v : T} (hv : j h * v = 1) (hs : ∀ z : T, ∃ (b : B) (k : ℕ), z = j b * v ^ k)
    (hi : ∀ b, j b = 0 → ∃ k : ℕ, h ^ k * b = 0) (P : (Fin J → ℤ) → AddSubgroup T)
    (hP : ∀ l z, z ∈ P l ↔ ∃ (b : B) (k : ℕ), b ∈ 𝒜 (l + k • d) ∧ z = j b * v ^ k) : Nonempty (GradedRing P) := by
  classical
  letI : Algebra B T := j.toAlgebra
  have hu : IsUnit (j h) := IsUnit.of_mul_eq_one _ hv
  have h1 : ∀ n : ℕ, j h ^ n * v ^ n = 1 := fun n => by rw [← mul_pow, hv, one_pow]
  have : IsLocalization.Away h T := IsLocalization.Away.mk h hu
    (fun z => by
      obtain ⟨b, k, rfl⟩ := hs z
      exact ⟨k, b, by show j b * v ^ k * j h ^ k = j b; rw [mul_assoc, mul_comm (v ^ k), h1, mul_one]⟩)
    (fun a b hab => by
      obtain ⟨k, hk⟩ := hi (a - b) (by rw [map_sub]; exact sub_eq_zero.2 hab)
      exact ⟨k, by rw [← sub_eq_zero, ← mul_sub, hk]⟩)
  obtain ⟨a, ha⟩ : ∃ a : B →+* AddMonoidAlgebra T (Fin J → ℤ), ∀ l b, b ∈ 𝒜 l → a b = AddMonoidAlgebra.single l (j b) :=
    ⟨(AddMonoidAlgebra.mapRingHom (Fin J → ℤ) j).comp (HomogeneousChartData.coaction 𝒜), fun l b hb => by
      rw [RingHom.comp_apply, HomogeneousChartData.coaction_of_mem 𝒜 hb, AddMonoidAlgebra.mapRingHom_single]⟩
  have hav : a h * AddMonoidAlgebra.single (-d) v = 1 := by
    rw [ha d h hh, AddMonoidAlgebra.single_mul_single, add_neg_cancel, hv, AddMonoidAlgebra.one_def]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : T →+* AddMonoidAlgebra T (Fin J → ℤ), ∀ b, ρ (j b) = a b :=
    ⟨IsLocalization.Away.lift h (IsUnit.of_mul_eq_one _ hav), fun b => IsLocalization.Away.lift_eq h _ b⟩
  have hρv : ρ v = AddMonoidAlgebra.single (-d) v := by
    have e : a h * ρ v = 1 := by rw [← hρ, ← map_mul, hv, map_one]
    calc ρ v = (a h * AddMonoidAlgebra.single (-d) v) * ρ v := by rw [hav, one_mul]
      _ = AddMonoidAlgebra.single (-d) v * (a h * ρ v) := by ring
      _ = _ := by rw [e, mul_one]
  have hm : ∀ l b (k : ℕ), b ∈ 𝒜 (l + k • d) → j b * v ^ k ∈ HomogeneousChartData.weightPiece ρ l := fun l b k hb => by
    rw [HomogeneousChartData.mem_weightPiece_iff, map_mul, map_pow, hρ, ha _ b hb, hρv, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single]
    congr 1
    simp
  have ind : ∀ Q : T → Prop, Q 0 → (∀ x y, Q x → Q y → Q (x + y)) →
      (∀ l b (k : ℕ), b ∈ 𝒜 (l + k • d) → Q (j b * v ^ k)) → ∀ z, Q z := by
    intro Q h0 hadd hq z
    obtain ⟨b, k, rfl⟩ := hs z
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simpa using h0
    | @homogeneous i m => exact hq (i - k • d) m k (by rw [sub_add_cancel]; exact m.2)
    | add m m' h h' => rw [map_add, add_mul]; exact hadd _ _ h h'
  have hε : HomogeneousChartData.IsCounital ρ := ind (fun b => HomogeneousChartData.counit (ρ b) = b) (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    (fun l b k hb => by rw [HomogeneousChartData.mem_weightPiece_iff.1 (hm l b k hb)]; simp)
  have hco : HomogeneousChartData.IsCoassociative ρ := ind
    (fun b => ∀ l k, (ρ ((ρ b).coeff l)).coeff k = if k = l then (ρ b).coeff l else 0) (by simp)
    (fun x y hx hy l k => by
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx l k, hy l k]; split_ifs <;> simp)
    (fun m b n hb l k => by
      rw [HomogeneousChartData.coeff_of_mem_weightPiece (hm m b n hb) l]
      by_cases h : m = l
      · rw [if_pos h, HomogeneousChartData.coeff_of_mem_weightPiece (hm m b n hb) k, h]; simp only [eq_comm]
      · simp [h])
  have himg : ∀ z l, (ρ z).coeff l ∈ P l := ind (fun z => ∀ l, (ρ z).coeff l ∈ P l) (fun l => by simp)
    (fun x y hx hy l => by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx l) (hy l))
    (fun m b n hb l => by
      rw [HomogeneousChartData.coeff_of_mem_weightPiece (hm m b n hb) l]
      split_ifs with h
      · exact (hP l _).2 ⟨b, n, h ▸ hb, rfl⟩
      · exact zero_mem _)
  have heq : P = fun l => HomogeneousChartData.weightPiece ρ l := by
    funext l
    refine le_antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨b, k, hb, rfl⟩ := (hP l z).1 hz
      exact hm l b k hb
    · have := himg z l
      rwa [HomogeneousChartData.coeff_of_mem_weightPiece hz l, if_pos rfl] at this
  rw [heq]
  exact ⟨HomogeneousChartData.gradedRingOfCoaction hε hco⟩

include hh hv in
theorem exists_gradedModPowers_away (hs : ∀ (M : ℕ) (z : S'), ∃ (s : S) (k : ℕ), z * θ h ^ k - θ s ∈ (I.map θ) ^ M)
    (hi : ∀ (M : ℕ) (s : S), θ s ∈ (I.map θ) ^ M → ∃ k : ℕ, h ^ k * s ∈ I ^ M) :
    ∃ 𝒢' : GradedModPowers S' (I.map θ) J, (∀ l s (k : ℕ), s ∈ 𝒢.𝒜 (l + k • d) → θ s * v ^ k ∈ 𝒢'.𝒜 l) ∧
      ∀ l, ∀ z ∈ 𝒢'.𝒜 l, ∀ M : ℕ, ∃ (s : S) (k : ℕ), s ∈ 𝒢.𝒜 (l + k • d) ∧ z - θ s * v ^ k ∈ (I.map θ) ^ M := by
  have h1 : ∀ n : ℕ, θ h ^ n * v ^ n = 1 := fun n => by rw [← mul_pow, hv, one_pow]
  have hgr : ∀ M, Nonempty (GradedRing
      (fun l => (awayLimitPiece 𝒢 θ hh hv l).map (Ideal.Quotient.mk ((I.map θ) ^ M)).toAddMonoidHom)) := fun M => by
    let q := Ideal.Quotient.mk ((I.map θ) ^ M)
    let j : S ⧸ I ^ M →+* S' ⧸ (I.map θ) ^ M :=
      Ideal.quotientMap _ θ (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)
    have hj : ∀ s, j (Ideal.Quotient.mk _ s) = q (θ s) := fun s => rfl
    refine @nonempty_gradedRing_away J _ _ _ _ (GradingModPowers.pieceModPow 𝒢 M) (𝒢.graded M) j _ d (GradingModPowers.mk_mem_pieceModPow 𝒢 M hh) (q v)
      (by rw [hj, ← map_mul, hv, map_one]) (fun z => ?_) (fun b hb => ?_) _ (fun l z => ⟨?_, ?_⟩)
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨s, k, e⟩ := hs M z
      refine ⟨Ideal.Quotient.mk _ s, k, ?_⟩
      rw [hj, ← map_pow, ← map_mul, Ideal.Quotient.eq]
      have e2 : z - θ s * v ^ k = (z * θ h ^ k - θ s) * v ^ k := by linear_combination (-z) * h1 k
      rw [e2]; exact Ideal.mul_mem_right _ _ e
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨k, hk⟩ := hi M s (Ideal.Quotient.eq_zero_iff_mem.1 hb)
      exact ⟨k, by rw [← map_pow, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 hk⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, k, hs', e⟩ := hz M
      refine ⟨_, k, GradingModPowers.mk_mem_pieceModPow 𝒢 M hs', ?_⟩
      rw [hj, ← map_pow, ← map_mul]
      exact Ideal.Quotient.eq.2 e
    · rintro ⟨_, k, ⟨s, hs', rfl⟩, rfl⟩
      refine ⟨θ s * v ^ k, mul_pow_mem_awayLimitPiece 𝒢 θ hh hv hs', ?_⟩
      show q (θ s * v ^ k) = j (Ideal.Quotient.mk _ s) * q v ^ k
      rw [hj, map_mul, map_pow]
  refine ⟨⟨awayLimitPiece 𝒢 θ hh hv, fun M => (hgr M).some, fun l z hz M => ?_⟩, fun l s k hs' => mul_pow_mem_awayLimitPiece 𝒢 θ hh hv hs',
    fun l z hz => hz⟩
  obtain ⟨z', hz', e⟩ := hz M
  obtain ⟨s, k, hs', e'⟩ := hz' M
  exact ⟨s, k, hs', by simpa using add_mem e e'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAwayLocalization
