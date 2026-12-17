import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

section Abstract

variable {A : Type*} [AddCommGroup A]

theorem iterate_add_self_mem_of_perturbation (V W : A → A) (hW : ∀ x y, W (x - y) = W x - W y) (m : Set A)
    (U M2 : AddSubgroup A) (hUm : (U : Set A) ⊆ m) (hM2U : M2 ≤ U)
    (hVm : Set.MapsTo V m m) (hWm : Set.MapsTo W m m)
    (hWU : Set.MapsTo W U U) (hWM2 : Set.MapsTo W M2 M2)
    (hPm : ∀ z ∈ m, W z - V z ∈ U) (hPU : ∀ z ∈ U, W z - V z ∈ M2)
    (a : ℕ) (ha : ∀ z ∈ m, V^[a] z ∈ M2) : ∀ z ∈ m, W^[a + a] z ∈ M2 := by
  have hVU : Set.MapsTo V U U := by
    intro z hz
    have h1 : W z ∈ U := hWU hz
    have h2 : W z - V z ∈ U := hM2U (hPU z hz)
    have : V z = W z - (W z - V z) := by abel
    rw [this]; exact U.sub_mem h1 h2
  have c1 : ∀ n, ∀ z ∈ m, W^[n] z - V^[n] z ∈ U := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have e : W (W^[n] z) - V (V^[n] z) =
          W (W^[n] z - V^[n] z) + (W (V^[n] z) - V (V^[n] z)) := by rw [hW]; abel
      rw [e]
      exact U.add_mem (hWU (ih z hz)) (hPm _ (hVm.iterate n hz))
  have c2 : ∀ n, ∀ z ∈ U, W^[n] z - V^[n] z ∈ M2 := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have e : W (W^[n] z) - V (V^[n] z) =
          W (W^[n] z - V^[n] z) + (W (V^[n] z) - V (V^[n] z)) := by rw [hW]; abel
      rw [e]
      exact M2.add_mem (hWM2 (ih z hz)) (hPU _ (hVU.iterate n hz))
  intro z hz
  rw [Function.iterate_add_apply]
  have hy : W^[a] z ∈ U := by
    have := U.add_mem (c1 a z hz) (hM2U (ha z hz))
    simpa using this
  have h1 := c2 a _ hy
  have h2 := ha _ (hUm hy)
  have : W^[a] (W^[a] z) = (W^[a] (W^[a] z) - V^[a] (W^[a] z)) + V^[a] (W^[a] z) := by abel
  rw [this]; exact M2.add_mem h1 h2

theorem eventually_iterate_mem_iff_of_perturbation (V W : A → A) (hV : ∀ x y, V (x - y) = V x - V y)
    (hW : ∀ x y, W (x - y) = W x - W y) (m : Set A)
    (U M2 : AddSubgroup A) (hUm : (U : Set A) ⊆ m) (hM2U : M2 ≤ U)
    (hVm : Set.MapsTo V m m) (hWm : Set.MapsTo W m m)
    (hVU : Set.MapsTo V U U) (hVM2 : Set.MapsTo V M2 M2)
    (hWU : Set.MapsTo W U U) (hWM2 : Set.MapsTo W M2 M2)
    (hPm : ∀ z ∈ m, W z - V z ∈ U) (hPU : ∀ z ∈ U, W z - V z ∈ M2) :
    (∃ a, ∀ z ∈ m, V^[a] z ∈ M2) ↔ (∃ a, ∀ z ∈ m, W^[a] z ∈ M2) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a + a, iterate_add_self_mem_of_perturbation V W hW m U M2 hUm hM2U hVm hWm hWU hWM2 hPm hPU a ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a + a, iterate_add_self_mem_of_perturbation W V hV m U M2 hUm hM2U hWm hVm hVU hVM2 ?_ ?_ a ha⟩
    · intro z hz
      have := U.neg_mem (hPm z hz)
      rwa [neg_sub] at this
    · intro z hz
      have := M2.neg_mem (hPU z hz)
      rwa [neg_sub] at this

end Abstract

section Ring

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {R : Subalgebra k Ω}

theorem norm_lt_one_of_mem_idealSpanNormLtOne (hR : IsDominatedLocalSubring R) {a : R} (ha : a ∈ idealSpanNormLtOne R) :
    ‖(a : Ω)‖ < 1 := by
  unfold idealSpanNormLtOne at ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc ‖((x + y : R) : Ω)‖ = ‖(x : Ω) + y‖ := rfl
      _ ≤ max ‖(x : Ω)‖ ‖(y : Ω)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt hx hy
  | smul r x _ hx =>
    show ‖((r * x : R) : Ω)‖ < 1
    rw [Subalgebra.coe_mul, norm_mul]
    calc ‖(r : Ω)‖ * ‖(x : Ω)‖ ≤ 1 * ‖(x : Ω)‖ :=
          mul_le_mul_of_nonneg_right (hR.1 _ r.2) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_idealSpanNormLtOne_iff_norm_lt_one (hR : IsDominatedLocalSubring R) (a : R) : a ∈ idealSpanNormLtOne R ↔ ‖(a : Ω)‖ < 1 :=
  ⟨norm_lt_one_of_mem_idealSpanNormLtOne hR, fun h => Ideal.subset_span h⟩

theorem add_mem_normLtOneInSubalgebra {a b : Ω} (ha : a ∈ normLtOneInSubalgebra R) (hb : b ∈ normLtOneInSubalgebra R) : a + b ∈ normLtOneInSubalgebra R :=
  ⟨R.add_mem ha.1 hb.1, lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha.2 hb.2)⟩

theorem neg_mem_normLtOneInSubalgebra {a : Ω} (ha : a ∈ normLtOneInSubalgebra R) : -a ∈ normLtOneInSubalgebra R :=
  ⟨R.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem zero_mem_normLtOneInSubalgebra : (0 : Ω) ∈ normLtOneInSubalgebra R := ⟨R.zero_mem, by simp⟩

theorem mul_mem_normLtOneInSubalgebra_left (hR : IsDominatedLocalSubring R) {r a : Ω} (hr : r ∈ R) (ha : a ∈ normLtOneInSubalgebra R) :
    r * a ∈ normLtOneInSubalgebra R :=
  ⟨R.mul_mem hr ha.1, by
    rw [norm_mul]
    calc ‖r‖ * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (hR.1 _ hr) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact ha.2⟩

theorem sum_mem_normLtOneInSubalgebra {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (hf : ∀ i ∈ s, f i ∈ normLtOneInSubalgebra R) : ∑ i ∈ s, f i ∈ normLtOneInSubalgebra R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_normLtOneInSubalgebra (R := R))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_normLtOneInSubalgebra (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem msq_subset_normLtOneInSubalgebra (hR : IsDominatedLocalSubring R) : idealSpanNormLtOneSq R ⊆ normLtOneInSubalgebra R := by
  rintro _ ⟨a, rfl, ha⟩
  exact ⟨a.2, norm_lt_one_of_mem_idealSpanNormLtOne hR (Ideal.pow_le_self two_ne_zero ha)⟩

theorem msq_subset_subalgebra : idealSpanNormLtOneSq R ⊆ (R : Set Ω) := by
  rintro _ ⟨a, rfl, _⟩; exact a.2

theorem mul_mem_msq_of_mem_normLtOneInSubalgebra {a b : Ω} (ha : a ∈ normLtOneInSubalgebra R) (hb : b ∈ normLtOneInSubalgebra R) : a * b ∈ idealSpanNormLtOneSq R :=
  ⟨⟨a, ha.1⟩ * ⟨b, hb.1⟩, rfl, by
    rw [pow_two]; exact Ideal.mul_mem_mul (Ideal.subset_span ha.2) (Ideal.subset_span hb.2)⟩

theorem add_mem_msq {a b : Ω} (ha : a ∈ idealSpanNormLtOneSq R) (hb : b ∈ idealSpanNormLtOneSq R) : a + b ∈ idealSpanNormLtOneSq R := by
  obtain ⟨a', rfl, ha'⟩ := ha
  obtain ⟨b', rfl, hb'⟩ := hb
  exact ⟨a' + b', rfl, Ideal.add_mem _ ha' hb'⟩

theorem neg_mem_msq {a : Ω} (ha : a ∈ idealSpanNormLtOneSq R) : -a ∈ idealSpanNormLtOneSq R := by
  obtain ⟨a', rfl, ha'⟩ := ha
  exact ⟨-a', rfl, (idealSpanNormLtOne R ^ 2).neg_mem ha'⟩

theorem zero_mem_msq : (0 : Ω) ∈ idealSpanNormLtOneSq R := ⟨0, rfl, Ideal.zero_mem _⟩

theorem mul_mem_msq_left {r a : Ω} (hr : r ∈ R) (ha : a ∈ idealSpanNormLtOneSq R) : r * a ∈ idealSpanNormLtOneSq R := by
  obtain ⟨a', rfl, ha'⟩ := ha
  exact ⟨⟨r, hr⟩ * a', rfl, Ideal.mul_mem_left _ _ ha'⟩

theorem sub_mem_msq {a b : Ω} (ha : a ∈ idealSpanNormLtOneSq R) (hb : b ∈ idealSpanNormLtOneSq R) : a - b ∈ idealSpanNormLtOneSq R := by
  rw [sub_eq_add_neg]; exact add_mem_msq ha (neg_mem_msq hb)

theorem sum_mem_msq {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ idealSpanNormLtOneSq R) :
    ∑ i ∈ s, f i ∈ idealSpanNormLtOneSq R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_msq (R := R))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_msq (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem idealSpanNormLtOne_sq_induction (hR : IsDominatedLocalSubring R) (P : R → Prop)
    (hmul : ∀ a b : R, ‖(a : Ω)‖ < 1 → ‖(b : Ω)‖ < 1 → P (a * b))
    (hadd : ∀ a b : R, P a → P b → P (a + b)) (a : R) (ha : a ∈ idealSpanNormLtOne R ^ 2) : P a := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy
    exact hmul x y (norm_lt_one_of_mem_idealSpanNormLtOne hR hx) (norm_lt_one_of_mem_idealSpanNormLtOne hR hy)
  · intro x y hx hy; exact hadd x y hx hy

end Ring

section Chart

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def MonomialsOfMaxIdealInCoordIdeal (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ T : BlockTower Ω, T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ γ ∈ c.lattice,
    F.valuePow γ ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) → ∃ g : Fin F.valueRank → Ω, (∀ i, g i ∈ c.stageRing T.numBlocks) ∧
      F.valuePow γ = ∑ i, c.monomial i * g i

def coordIdealAddMaxSq (c : TowerChart F T) : Set Ω :=
  {z | ∃ (g : Fin F.valueRank → Ω) (w : Ω), (∀ i, g i ∈ c.stageRing T.numBlocks) ∧ w ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) ∧
    z = ∑ i, c.monomial i * g i + w}

variable (c : TowerChart F T)

theorem add_mem_coordIdealAddMaxSq {a b : Ω} (ha : a ∈ coordIdealAddMaxSq c) (hb : b ∈ coordIdealAddMaxSq c) : a + b ∈ coordIdealAddMaxSq c := by
  obtain ⟨g, w, hg, hw, rfl⟩ := ha
  obtain ⟨g', w', hg', hw', rfl⟩ := hb
  refine ⟨fun i => g i + g' i, w + w', fun i => (c.stageRing T.numBlocks).add_mem (hg i) (hg' i), add_mem_msq hw hw', ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]; ring

theorem neg_mem_coordIdealAddMaxSq {a : Ω} (ha : a ∈ coordIdealAddMaxSq c) : -a ∈ coordIdealAddMaxSq c := by
  obtain ⟨g, w, hg, hw, rfl⟩ := ha
  refine ⟨fun i => -g i, -w, fun i => (c.stageRing T.numBlocks).neg_mem (hg i), neg_mem_msq hw, ?_⟩
  simp only [mul_neg, Finset.sum_neg_distrib]; ring

theorem msq_subset_coordIdealAddMaxSq : idealSpanNormLtOneSq (c.stageRing T.numBlocks) ⊆ coordIdealAddMaxSq c := fun w hw =>
  ⟨fun _ => 0, w, fun _ => (c.stageRing T.numBlocks).zero_mem, hw, by simp⟩

theorem zero_mem_coordIdealAddMaxSq : (0 : Ω) ∈ coordIdealAddMaxSq c := msq_subset_coordIdealAddMaxSq c zero_mem_msq

theorem coordIdealAddMaxSq_subset_normLtOneInSubalgebra (hdom : IsDominatedLocalSubring (c.stageRing T.numBlocks)) (hxR : ∀ i, c.monomial i ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    coordIdealAddMaxSq c ⊆ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  rintro _ ⟨g, w, hg, hw, rfl⟩
  refine add_mem_normLtOneInSubalgebra (sum_mem_normLtOneInSubalgebra _ _ fun i _ => ?_) (msq_subset_normLtOneInSubalgebra hdom hw)
  rw [mul_comm]; exact mul_mem_normLtOneInSubalgebra_left hdom (hg i) (hxR i)

def maxSqAddSubgroup : AddSubgroup (T.stageField F T.numBlocks) where
  carrier := {s | (s : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)}
  add_mem' {a b} ha hb := by
    show ((a : Ω) + b) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks); exact add_mem_msq ha hb
  zero_mem' := zero_mem_msq
  neg_mem' {a} ha := by show -(a : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks); exact neg_mem_msq ha

def coordIdealAddMaxSqAddSubgroup : AddSubgroup (T.stageField F T.numBlocks) where
  carrier := {s | (s : Ω) ∈ coordIdealAddMaxSq c}
  add_mem' {a b} ha hb := by show ((a : Ω) + b) ∈ coordIdealAddMaxSq c; exact add_mem_coordIdealAddMaxSq c ha hb
  zero_mem' := zero_mem_coordIdealAddMaxSq c
  neg_mem' {a} ha := by show -(a : Ω) ∈ coordIdealAddMaxSq c; exact neg_mem_coordIdealAddMaxSq c ha

theorem derivation_finsetSum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (a : T.stageField F T.numBlocks) : (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

def MapsIntoMaxIdeal (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) : Prop :=
  ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)

variable {c}

theorem derivation_mapsTo_msq (hdom : IsDominatedLocalSubring (c.stageRing T.numBlocks)) (hRL : ∀ z ∈ c.stageRing T.numBlocks, z ∈ T.stageField F T.numBlocks)
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hθ : MapsIntoMaxIdeal c θ) :
    ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) := by
  rintro s ⟨a, hsa, ha⟩
  have key := idealSpanNormLtOne_sq_induction hdom
    (fun b : c.stageRing T.numBlocks => ((θ ⟨b, hRL _ b.2⟩ : T.stageField F T.numBlocks) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)) ?_ ?_ a ha
  · have : s = ⟨a, hRL _ a.2⟩ := Subtype.ext hsa.symm
    rw [this]; exact key
  · intro a b ha hb
    have e : (⟨((a * b : c.stageRing T.numBlocks) : Ω), hRL _ (a * b).2⟩ : T.stageField F T.numBlocks) =
        ⟨a, hRL _ a.2⟩ * ⟨b, hRL _ b.2⟩ := Subtype.ext rfl
    simp only [e, Derivation.leibniz, smul_eq_mul]
    push_cast
    exact add_mem_msq (mul_mem_msq_of_mem_normLtOneInSubalgebra ⟨a.2, ha⟩ (hθ _ b.2)) (mul_mem_msq_of_mem_normLtOneInSubalgebra ⟨b.2, hb⟩ (hθ _ a.2))
  · intro a b ha hb
    have e : (⟨((a + b : c.stageRing T.numBlocks) : Ω), hRL _ (a + b).2⟩ : T.stageField F T.numBlocks) =
        ⟨a, hRL _ a.2⟩ + ⟨b, hRL _ b.2⟩ := Subtype.ext rfl
    simp only [e, _root_.map_add]
    push_cast
    exact add_mem_msq ha hb

theorem derivation_mapsTo_coordIdealAddMaxSq (hdom : IsDominatedLocalSubring (c.stageRing T.numBlocks)) (hRL : ∀ z ∈ c.stageRing T.numBlocks, z ∈ T.stageField F T.numBlocks)
    (hxR : ∀ i, c.monomial i ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks))
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hθR : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)
    (hθx : ∀ (i : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i →
      ∃ g ∈ c.stageRing T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = c.monomial i * g)
    (hθ : MapsIntoMaxIdeal c θ) :
    ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ coordIdealAddMaxSq c → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ coordIdealAddMaxSq c := by
  rintro s ⟨g, w, hg, hw, hs⟩
  let sx : Fin F.valueRank → T.stageField F T.numBlocks := fun i => ⟨c.monomial i, hRL _ (hxR i).1⟩
  let sg : Fin F.valueRank → T.stageField F T.numBlocks := fun i => ⟨g i, hRL _ (hg i)⟩
  let sw : T.stageField F T.numBlocks := ⟨w, hRL _ (msq_subset_subalgebra hw)⟩
  have hs' : s = ∑ i, sx i * sg i + sw := Subtype.ext (by rw [hs]; push_cast; rfl)
  choose h hhR hh using fun i => hθx i (sx i) rfl
  refine ⟨fun i => (θ (sg i) : Ω) + g i * h i, (θ sw : Ω), fun i =>
    (c.stageRing T.numBlocks).add_mem (hθR _ (hg i)) ((c.stageRing T.numBlocks).mul_mem (hg i) (hhR i)),
    derivation_mapsTo_msq hdom hRL θ hθ sw hw, ?_⟩
  rw [hs', _root_.map_add, _root_.map_sum]
  simp only [Derivation.leibniz, smul_eq_mul]
  push_cast
  simp only [hh]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sx, sg]; ring

theorem derivation_coordIdealAddMaxSq_mapsTo_msq (hdom : IsDominatedLocalSubring (c.stageRing T.numBlocks)) (hRL : ∀ z ∈ c.stageRing T.numBlocks, z ∈ T.stageField F T.numBlocks)
    (hxR : ∀ i, c.monomial i ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks))
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hθU : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ coordIdealAddMaxSq c)
    (hθx : ∀ (i : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i →
      ((θ s : T.stageField F T.numBlocks) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)) :
    ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ coordIdealAddMaxSq c → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) := by
  have hθ : MapsIntoMaxIdeal c θ := fun s hs => coordIdealAddMaxSq_subset_normLtOneInSubalgebra c hdom hxR (hθU s hs)
  rintro s ⟨g, w, hg, hw, hs⟩
  let sx : Fin F.valueRank → T.stageField F T.numBlocks := fun i => ⟨c.monomial i, hRL _ (hxR i).1⟩
  let sg : Fin F.valueRank → T.stageField F T.numBlocks := fun i => ⟨g i, hRL _ (hg i)⟩
  let sw : T.stageField F T.numBlocks := ⟨w, hRL _ (msq_subset_subalgebra hw)⟩
  have hs' : s = ∑ i, sx i * sg i + sw := Subtype.ext (by rw [hs]; push_cast; rfl)
  rw [hs', _root_.map_add, _root_.map_sum]
  simp only [Derivation.leibniz, smul_eq_mul]
  push_cast
  refine add_mem_msq (sum_mem_msq _ _ fun i _ => add_mem_msq ?_ ?_) (derivation_mapsTo_msq hdom hRL θ hθ sw hw)
  · exact mul_mem_msq_of_mem_normLtOneInSubalgebra (hxR i) (hθ _ (hg i))
  · exact mul_mem_msq_left (hg i) (hθx i (sx i) rfl)

theorem good_iff_not_eventually_mem_maxSqAddSubgroup (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    c.IsGoodDerivation θ ↔ (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1) ∨
      ¬ ∃ n, ∀ s ∈ {s : T.stageField F T.numBlocks | (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)}, (⇑θ)^[n] s ∈ maxSqAddSubgroup c := by
  unfold TowerChart.IsGoodDerivation
  apply or_congr Iff.rfl
  constructor
  · rintro h ⟨n, hn⟩
    obtain ⟨s, hs, hs'⟩ := h n
    exact hs' (hn s hs)
  · intro h n
    by_contra hc
    push_neg at hc
    exact h ⟨n, fun s hs => hc s hs⟩

theorem chartGoodPerturbationInvariance_of_isMonomialFrame_of_monomialsOfMaxIdealInCoordIdeal (hF : F.IsMonomialFrame) (hL7 : ChartRingsRegularHenselisation K F) (hmono : MonomialsOfMaxIdealInCoordIdeal K F) :
    ChartGoodPerturbationInvariance K F := by
  intro T hT c hc V hV
  have L7 := (hL7 T hT c hc).2 T.numBlocks le_rfl
  have hRsub := L7.1
  have hHens := L7.2.1
  have hHsl := L7.2.2.1
  have hRL : ∀ z ∈ c.stageRing T.numBlocks, z ∈ T.stageField F T.numBlocks := fun z hz => (hRsub hz).1
  have hdom : IsDominatedLocalSubring (c.stageRing T.numBlocks) := hHens.1
  have hxR : ∀ i, c.monomial i ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
    intro i
    have hmem : c.monomial i ∈ c.stageRing T.numBlocks :=
      hHsl.1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    refine ⟨hmem, ?_⟩
    have hv := hF.addValReal_valuePow _ (hc.isBaseChart.exponent_mem i)
    have hne := hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)
    have hpos := hc.isBaseChart.exponent_pos i
    have hn0 : 0 < ‖c.monomial i‖ := norm_pos_iff.mpr hne
    unfold addValReal at hv
    have : Real.log ‖c.monomial i‖ < 0 := by
      show Real.log ‖F.valuePow (c.exponent i)‖ < 0
      linarith
    exact (Real.log_neg_iff hn0).1 this
  obtain ⟨hVR, hVx⟩ := hV
  have hDRV : (¬ ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) →
      MapsIntoMaxIdeal c V := fun hn s hs => ⟨hVR s hs, by by_contra hc; exact hn ⟨s, hs, hc⟩⟩
  constructor
  · intro n g W hW
    choose hWl γ hγ hgeq hgm using hW
    have hdec : ∀ i, ∃ hh : Fin F.valueRank → Ω, (∀ l, hh l ∈ c.stageRing T.numBlocks) ∧
        (g i : Ω) = ∑ l, c.monomial l * hh l := fun i => by
      obtain ⟨hh, h1, h2⟩ := hmono T hT c hc (γ i) (hγ i) (hgeq i ▸ hgm i)
      exact ⟨hh, h1, (hgeq i).trans h2⟩
    choose hh hhR hhe using hdec
    set P : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) := ∑ i, g i • W i with hPdef
    have hPapp : ∀ s, ((P s : T.stageField F T.numBlocks) : Ω) = ∑ i, (g i : Ω) * (W i s : Ω) := by
      intro s
      rw [hPdef, derivation_finsetSum_apply]
      push_cast
      rfl
    have hPU : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((P s : T.stageField F T.numBlocks) : Ω) ∈ coordIdealAddMaxSq c := by
      intro s hs
      refine ⟨fun l => ∑ i, hh i l * (W i s : Ω), 0, fun l => (c.stageRing T.numBlocks).sum_mem fun i _ =>
        (c.stageRing T.numBlocks).mul_mem (hhR i l) ((hWl i).1 s hs), zero_mem_msq, ?_⟩
      rw [hPapp]
      simp only [hhe, Finset.sum_mul, Finset.mul_sum, add_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    have hDRP : MapsIntoMaxIdeal c P := fun s hs => coordIdealAddMaxSq_subset_normLtOneInSubalgebra c hdom hxR (hPU s hs)
    have hPx : ∀ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial l →
        ((P s : T.stageField F T.numBlocks) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) := by
      intro l s hs
      rw [hPapp]
      refine sum_mem_msq _ _ fun i _ => ?_
      obtain ⟨a, ha, hae⟩ := (hWl i).2 l s hs
      rw [hae]
      refine mul_mem_msq_of_mem_normLtOneInSubalgebra (hgm i) ?_
      rw [mul_comm]; exact mul_mem_normLtOneInSubalgebra_left hdom ha (hxR l)
    have hPUm := derivation_coordIdealAddMaxSq_mapsTo_msq hdom hRL hxR P hPU hPx
    set W' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) := V + P with hW'def
    have hW'app : ∀ s, ((W' s : T.stageField F T.numBlocks) : Ω) = (V s : Ω) + (P s : Ω) := fun s => by
      rw [hW'def, Derivation.add_apply]; push_cast; rfl
    have hfst : (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) ↔
        (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((W' s : T.stageField F T.numBlocks) : Ω)‖ < 1) := by
      constructor
      · rintro ⟨s, hs, hn⟩
        refine ⟨s, hs, fun hlt => hn ?_⟩
        have : ((V s : T.stageField F T.numBlocks) : Ω) = (W' s : Ω) - (P s : Ω) := by rw [hW'app]; ring
        rw [this, sub_eq_add_neg]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt ?_)
        rw [norm_neg]; exact (hDRP s hs).2
      · rintro ⟨s, hs, hn⟩
        refine ⟨s, hs, fun hlt => hn ?_⟩
        rw [hW'app]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt (hDRP s hs).2)
    rw [good_iff_not_eventually_mem_maxSqAddSubgroup, good_iff_not_eventually_mem_maxSqAddSubgroup]
    by_cases hf : ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1
    · exact iff_of_true (Or.inl hf) (Or.inl (hfst.1 hf))
    · have hfW : ¬ _ := fun h => hf (hfst.2 h)
      have hDV := hDRV hf
      have hDW : MapsIntoMaxIdeal c W' := fun s hs => by rw [hW'app]; exact add_mem_normLtOneInSubalgebra (hDV s hs) (hDRP s hs)
      have hW'x : ∀ (i : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i →
          ∃ g ∈ c.stageRing T.numBlocks, ((W' s : T.stageField F T.numBlocks) : Ω) = c.monomial i * g := by
        intro i s hs
        obtain ⟨a, ha, hae⟩ := hVx i s hs
        choose b hb hbe using fun j => (hWl j).2 i s hs
        refine ⟨a + ∑ j, (g j : Ω) * b j, (c.stageRing T.numBlocks).add_mem ha ((c.stageRing T.numBlocks).sum_mem fun j _ =>
          (c.stageRing T.numBlocks).mul_mem (hgm j).1 (hb j)), ?_⟩
        rw [hW'app, hPapp, hae]
        simp only [hbe]
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [or_iff_right hf, or_iff_right hfW, not_iff_not]
      refine eventually_iterate_mem_iff_of_perturbation (⇑V) (⇑W') (fun x y => _root_.map_sub V x y) (fun x y => _root_.map_sub W' x y)
        {s | (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)} (coordIdealAddMaxSqAddSubgroup c) (maxSqAddSubgroup c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro s hs; exact coordIdealAddMaxSq_subset_normLtOneInSubalgebra c hdom hxR hs
      · intro s hs; exact msq_subset_coordIdealAddMaxSq c hs
      · intro s hs; exact hDV s hs.1
      · intro s hs; exact hDW s hs.1
      · intro s hs; exact derivation_mapsTo_coordIdealAddMaxSq hdom hRL hxR V hVR hVx hDV s hs
      · intro s hs; exact derivation_mapsTo_msq hdom hRL V hDV s hs
      · intro s hs; exact derivation_mapsTo_coordIdealAddMaxSq hdom hRL hxR W' (fun s hs => (hDW s hs).1) hW'x hDW s hs
      · intro s hs; exact derivation_mapsTo_msq hdom hRL W' hDW s hs
      · intro z hz
        show (((W' z - V z : T.stageField F T.numBlocks)) : Ω) ∈ coordIdealAddMaxSq c
        push_cast
        rw [hW'app]
        simpa using hPU z hz.1
      · intro z hz
        show (((W' z - V z : T.stageField F T.numBlocks)) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)
        push_cast
        rw [hW'app]
        simpa using hPUm z hz
  · intro e he he1
    have he0 : (e : Ω) ≠ 0 := by intro h0; rw [h0, norm_zero] at he1; exact zero_ne_one he1
    have heinv : (e : Ω)⁻¹ ∈ c.stageRing T.numBlocks := hdom.2 _ he he1
    have hEapp : ∀ s, (((e • V) s : T.stageField F T.numBlocks) : Ω) = (e : Ω) * (V s : Ω) := fun s => by
      rw [Derivation.smul_apply, smul_eq_mul]; push_cast; rfl
    have hfst : (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) ↔
        (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖(((e • V) s : T.stageField F T.numBlocks) : Ω)‖ < 1) := by
      simp only [hEapp, norm_mul, he1, one_mul]
    rw [good_iff_not_eventually_mem_maxSqAddSubgroup, good_iff_not_eventually_mem_maxSqAddSubgroup]
    by_cases hf : ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1
    · exact iff_of_true (Or.inl hf) (Or.inl (hfst.1 hf))
    · have hfW : ¬ _ := fun h => hf (hfst.2 h)
      have hDV := hDRV hf
      have hVm : Set.MapsTo (⇑V) {s : T.stageField F T.numBlocks | (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)}
          {s : T.stageField F T.numBlocks | (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)} := fun s hs => hDV s hs.1
      have claim : ∀ n, ∀ f : T.stageField F T.numBlocks, (f : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) →
          (((⇑(e • V))^[n] f : T.stageField F T.numBlocks) : Ω) - (e : Ω) ^ n * ((⇑V)^[n] f : Ω) ∈
            idealSpanNormLtOneSq (c.stageRing T.numBlocks) := by
        intro n
        induction n with
        | zero => intro f _; simpa using (zero_mem_msq (R := c.stageRing T.numBlocks))
        | succ n ih =>
          intro f hf'
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          set y := (⇑(e • V))^[n] f
          set v := (⇑V)^[n] f
          have hv : (v : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := hVm.iterate n hf'
          have hVy : V y = e ^ n * V v + v * V (e ^ n) + V (y - e ^ n * v) := by
            conv_lhs => rw [show y = e ^ n * v + (y - e ^ n * v) by ring]
            rw [_root_.map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          have key : (e • V) y - e ^ (n + 1) * V v = e * (v * V (e ^ n) + V (y - e ^ n * v)) := by
            rw [Derivation.smul_apply, smul_eq_mul, hVy]; ring
          have key' : (((e • V) y : T.stageField F T.numBlocks) : Ω) - (e : Ω) ^ (n + 1) * (V v : Ω) =
              (e : Ω) * ((v : Ω) * (V (e ^ n) : Ω) + (V (y - e ^ n * v) : Ω)) := by
            have := congrArg (fun z : T.stageField F T.numBlocks => (z : Ω)) key
            push_cast at this; exact this
          rw [key']
          refine mul_mem_msq_left he (add_mem_msq (mul_mem_msq_of_mem_normLtOneInSubalgebra hv (hDV _ ?_)) ?_)
          · push_cast; exact pow_mem he n
          · refine derivation_mapsTo_msq hdom hRL V hDV _ ?_
            push_cast; exact ih f hf'
      rw [or_iff_right hf, or_iff_right hfW, not_iff_not]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, fun f hf' => ?_⟩
        have h1 := mul_mem_msq_left (pow_mem he n) (hn f hf')
        have h2 := add_mem_msq (claim n f hf') h1
        show _ ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)
        convert h2 using 1; ring
      · rintro ⟨n, hn⟩
        refine ⟨n, fun f hf' => ?_⟩
        have h1 : (e : Ω) ^ n * ((⇑V)^[n] f : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) := by
          have := sub_mem_msq (hn f hf') (claim n f hf')
          convert this using 1; ring
        have h2 := mul_mem_msq_left (pow_mem heinv n) h1
        show _ ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)
        convert h2 using 1
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ he0, one_pow, one_mul]

end Chart

section Final

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem chartGoodPerturbationInvariance_of_monomialsOfMaxIdealInCoordIdeal (h : IsStandardFramedSetup K F) (hL7 : ChartRingsRegularHenselisation K F) (hmono : MonomialsOfMaxIdealInCoordIdeal K F) : ChartGoodPerturbationInvariance K F := by
  have := h.1.2.1
  exact chartGoodPerturbationInvariance_of_isMonomialFrame_of_monomialsOfMaxIdealInCoordIdeal h.2 hL7 hmono

end Final

end Foliation.Curves.Local.Derivations
