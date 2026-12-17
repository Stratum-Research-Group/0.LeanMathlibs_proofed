import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.CommutativeAlgebra.FarkasWeylDefs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.WeakFactorization

def coordOrthant {m : ℕ} (S : Finset (Fin m)) : Set (Fin m → ℚ) := {v | (∀ i, 0 ≤ v i) ∧ ∀ i, i ∉ S → v i = 0}

def ratPairing {m : ℕ} (b : Fin m → ℤ) (v : Fin m → ℚ) : ℚ := ∑ i, (b i : ℚ) * v i

def normalCone {m : ℕ} (B : Finset (Fin m → ℤ)) (S : Finset (Fin m)) (b : Fin m → ℤ) : Set (Fin m → ℚ) :=
  {v | v ∈ coordOrthant S ∧ ∀ b' ∈ B, ratPairing b v ≤ ratPairing b' v}

def coordGenerators {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m → ℤ) := S.image (fun i => (Pi.single i 1 : Fin m → ℤ))

variable {m : ℕ}

def castVector (g : Fin m → ℤ) : Fin m → ℚ := fun i => (g i : ℚ)

private theorem mem_coordOrthant_iff {S : Finset (Fin m)} {v : Fin m → ℚ} :
    v ∈ coordOrthant S ↔ (∀ i, 0 ≤ v i) ∧ ∀ i, i ∉ S → v i = 0 := Iff.rfl

private theorem mem_rationalCone_iff_castVector {s : Finset (Fin m → ℤ)} {x : Fin m → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin m → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • castVector v := Iff.rfl

theorem castVector_mem_cone {s : Finset (Fin m → ℤ)} {g : Fin m → ℤ} (hg : g ∈ s) : castVector g ∈ rationalCone s := by
  refine mem_rationalCone_iff_castVector.mpr ⟨fun v => if v = g then 1 else 0, fun v => ?_, ?_⟩
  · show 0 ≤ (if v = g then (1:ℚ) else 0)
    split_ifs <;> norm_num
  · rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hg h

theorem cone_mono {s t : Finset (Fin m → ℤ)} (hst : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_rationalCone_iff_castVector.mp hx
  refine mem_rationalCone_iff_castVector.mpr ⟨fun v => if v ∈ s then c v else 0, fun v => ?_, ?_⟩
  · show 0 ≤ (if v ∈ s then c v else 0)
    split_ifs
    · exact hc v
    · exact le_rfl
  · rw [← Finset.sum_subset hst]
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      simp only [if_pos hv]
    · intro v _ hv
      simp only [if_neg hv, zero_smul]

theorem sum_smul_castVector_apply (s : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℚ) (i : Fin m) :
    (∑ v ∈ s, c v • castVector v) i = ∑ v ∈ s, c v * (v i : ℚ) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castVector]

theorem generator_of_cone_subset_coordOrthant {s : Finset (Fin m → ℤ)} {S : Finset (Fin m)} (h : rationalCone s ⊆ coordOrthant S) {g : Fin m → ℤ}
    (hg : g ∈ s) : (∀ i, 0 ≤ g i) ∧ ∀ i, i ∉ S → g i = 0 := by
  have hmem := mem_coordOrthant_iff.mp (h (castVector_mem_cone hg))
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · have := hmem.1 i
    simpa [castVector] using this
  · have := hmem.2 i hi
    simpa [castVector] using this

theorem cone_subset_coordOrthant {s : Finset (Fin m → ℤ)} {S : Finset (Fin m)}
    (h : ∀ g ∈ s, (∀ i, 0 ≤ g i) ∧ ∀ i, i ∉ S → g i = 0) : rationalCone s ⊆ coordOrthant S := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_rationalCone_iff_castVector.mp hx
  rw [mem_coordOrthant_iff]
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [sum_smul_castVector_apply]
    exact Finset.sum_nonneg (fun v hv => mul_nonneg (hc v) (by exact_mod_cast (h v hv).1 i))
  · rw [sum_smul_castVector_apply]
    exact Finset.sum_eq_zero (fun v hv => by rw [(h v hv).2 i hi]; simp)

theorem cone_coordGenerators {m : ℕ} (S : Finset (Fin m)) : rationalCone (coordGenerators S) = coordOrthant S := by
  apply Set.Subset.antisymm
  · apply cone_subset_coordOrthant
    intro g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · have h : i ≠ j := fun h => hi (h ▸ hj)
      simp [Pi.single_eq_of_ne h]
  · intro v hv
    rw [mem_coordOrthant_iff] at hv
    have hs : ∀ i, (∑ k, ((Pi.single i (1:ℤ) : Fin m → ℤ) k : ℚ) * v k) = v i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine mem_rationalCone_iff_castVector.mpr
      ⟨fun w => max (∑ k, (w k : ℚ) * v k) 0, fun w => le_max_right _ _, ?_⟩
    unfold coordGenerators
    rw [Finset.sum_image]
    · symm
      calc ∑ i ∈ S, max (∑ k, ((Pi.single i (1:ℤ) : Fin m → ℤ) k : ℚ) * v k) 0 •
            castVector (Pi.single i (1:ℤ) : Fin m → ℤ)
          = ∑ i ∈ S, v i • castVector (Pi.single i (1:ℤ) : Fin m → ℤ) :=
            Finset.sum_congr rfl (fun i _ => by rw [hs i, max_eq_left (hv.1 i)])
        _ = v := by
            funext k
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul, castVector]
            by_cases hk : k ∈ S
            · rw [Finset.sum_eq_single k]
              · simp
              · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
              · intro h; exact absurd hk h
            · rw [hv.2 k hk]
              exact Finset.sum_eq_zero (fun b hb => by
                have : k ≠ b := fun h => hk (h ▸ hb)
                simp [Pi.single_eq_of_ne this])
    · intro i _ j _ hij
      by_contra hne
      have := congrFun hij i
      simp [Pi.single_eq_of_ne hne] at this

theorem ratPairing_sum (d : Fin m → ℤ) (s : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℚ) :
    ratPairing d (∑ v ∈ s, c v • castVector v) = ∑ v ∈ s, c v * ratPairing d (castVector v) := by
  unfold ratPairing
  simp only [sum_smul_castVector_apply, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by
    simp only [castVector]; ring)

theorem ratPairing_castVector (d g : Fin m → ℤ) : ratPairing d (castVector g) = ((∑ i, g i * d i : ℤ) : ℚ) := by
  unfold ratPairing castVector
  push_cast
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem ratPairing_add (d : Fin m → ℤ) (x y : Fin m → ℚ) : ratPairing d (x + y) = ratPairing d x + ratPairing d y := by
  unfold ratPairing
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ratPairing_smul (d : Fin m → ℤ) (a : ℚ) (x : Fin m → ℚ) : ratPairing d (a • x) = a * ratPairing d x := by
  unfold ratPairing
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem exists_dual_vector {m : ℕ} (Δ : RegularFan m) {τ : Finset (Fin m → ℤ)} (hτ : τ ∈ Δ.cones) (g : Fin m → ℤ) :
    ∃ c : Fin m → ℤ, ∀ h ∈ τ, ∑ i, h i * c i = if h = g then 1 else 0 := by
  obtain ⟨b, hb⟩ := Δ.unimodular τ hτ
  refine ⟨fun i => b.constr ℤ (fun j => if b j = g then (1:ℤ) else 0) (fun k => if i = k then 1 else 0),
    fun h hh => ?_⟩
  obtain ⟨j, rfl⟩ := hb (Finset.mem_coe.mpr hh)
  have h1 := LinearMap.pi_apply_eq_sum_univ (b.constr ℤ (fun j => if b j = g then (1:ℤ) else 0)) (b j)
  rw [b.constr_basis] at h1
  rw [h1]
  simp only [smul_eq_mul]

theorem exists_coefficient_functional {Δ : RegularFan m} {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ Δ.cones) {g : Fin m → ℤ} (hg : g ∈ σ) :
    ∃ d : Fin m → ℤ, ∀ c : (Fin m → ℤ) → ℚ, ratPairing d (∑ v ∈ σ, c v • castVector v) = c g := by
  obtain ⟨d, hd⟩ := exists_dual_vector Δ hσ g
  refine ⟨d, fun c => ?_⟩
  rw [ratPairing_sum, Finset.sum_eq_single g]
  · simp [ratPairing_castVector, hd g hg]
  · intro b hb hbg
    simp [ratPairing_castVector, hd b hb, hbg]
  · intro h; exact absurd hg h

theorem mem_cone_filter_of_vanishing {τ : Finset (Fin m → ℤ)} (hnn : ∀ g ∈ τ, ∀ i, 0 ≤ g i) {x : Fin m → ℚ} (hx : x ∈ rationalCone τ)
    {T : Finset (Fin m)} (hT : ∀ i, i ∉ T → x i = 0) :
    x ∈ rationalCone (τ.filter (fun g => ∀ i, i ∉ T → g i = 0)) := by
  obtain ⟨c, hc, rfl⟩ := mem_rationalCone_iff_castVector.mp hx
  refine mem_rationalCone_iff_castVector.mpr ⟨c, hc, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  split_ifs with hp
  · rfl
  · push Not at hp
    obtain ⟨i, hi, hvi⟩ := hp
    have h0 : ∑ w ∈ τ, c w * (w i : ℚ) = 0 := by
      rw [← sum_smul_castVector_apply]; exact hT i hi
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w hw => mul_nonneg (hc w) (by exact_mod_cast hnn w hw i))).mp h0 v hv
    have hvpos : (0:ℚ) < v i := by exact_mod_cast lt_of_le_of_ne (hnn v hv i) (Ne.symm hvi)
    have hcv : c v = 0 := (mul_eq_zero.mp hterm).resolve_right hvpos.ne'
    rw [hcv, zero_smul]

theorem filter_mem_cones (Δ : RegularFan m) {τ : Finset (Fin m → ℤ)} (hτ : τ ∈ Δ.cones) (p : (Fin m → ℤ) → Prop)
    [DecidablePred p] : τ.filter p ∈ Δ.cones := by
  exact Δ.face_mem τ hτ _ (Finset.filter_subset p τ)

noncomputable def extendedFamily (ρ : Finset (Fin m → ℤ)) (S : Finset (Fin m)) : (ρ ⊕ {i : Fin m // i ∉ S}) → (Fin m → ℚ) :=
  Sum.elim (fun g => castVector g.1) (fun i => Pi.single i.1 (1 : ℚ))

private theorem gen_zero_off {ρ : Finset (Fin m → ℤ)} {S : Finset (Fin m)} (hρS : rationalCone ρ ⊆ coordOrthant S)
    {g : Fin m → ℤ} (hg : g ∈ ρ) {i : Fin m} (hi : i ∉ S) : castVector g i = 0 := by
  simp [castVector, (generator_of_cone_subset_coordOrthant hρS hg).2 i hi]

private theorem extendedFamily_combination {ρ : Finset (Fin m → ℤ)} {S : Finset (Fin m)}
    (hρS : rationalCone ρ ⊆ coordOrthant S) (a : (ρ ⊕ {i : Fin m // i ∉ S}) → ℚ) {z : Fin m → ℚ}
    (hz : ∀ i, i ∉ S → z i = 0) (ha : ∑ k, a k • extendedFamily ρ S k = z) :
    (∀ j : {i : Fin m // i ∉ S}, a (Sum.inr j) = 0) ∧
      ∃ c : (Fin m → ℤ) → ℚ, (∀ g : ρ, c g.1 = a (Sum.inl g)) ∧ (∀ v, v ∉ ρ → c v = 0) ∧
        ∑ v ∈ ρ, c v • castVector v = z := by
  rw [Fintype.sum_sum_type] at ha
  simp only [extendedFamily, Sum.elim_inl, Sum.elim_inr] at ha
  have hB : ∀ j : {i : Fin m // i ∉ S}, a (Sum.inr j) = 0 := by
    intro j
    have h1 := congrFun ha j.1
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hA0 : ∑ x : ρ, a (Sum.inl x) * castVector x.1 j.1 = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [gen_zero_off hρS x.2 j.2, mul_zero])
    have hB0 : ∑ k : {i : Fin m // i ∉ S}, a (Sum.inr k) * (Pi.single k.1 (1:ℚ) : Fin m → ℚ) j.1
        = a (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        rw [Pi.single_eq_of_ne (fun h => hk (Subtype.ext h).symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hA0, hB0, zero_add, hz j.1 j.2] at h1
    exact h1
  refine ⟨hB, fun v => if h : v ∈ ρ then a (Sum.inl ⟨v, h⟩) else 0, fun g => dif_pos g.2,
    fun v hv => dif_neg hv, ?_⟩
  rw [← Finset.sum_coe_sort ρ]
  have hB' : ∑ i : {i : Fin m // i ∉ S}, a (Sum.inr i) • (Pi.single i.1 1 : Fin m → ℚ) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [hB i, zero_smul])
  rw [hB', add_zero] at ha
  rw [← ha]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  show (if h : g.1 ∈ ρ then a (Sum.inl ⟨g.1, h⟩) else 0) • castVector g.1 = _
  rw [dif_pos g.2]

theorem extendedFamily_linearIndependent {Δ : RegularFan m} {ρ : Finset (Fin m → ℤ)} (hρ : ρ ∈ Δ.cones) {S : Finset (Fin m)}
    (hρS : rationalCone ρ ⊆ coordOrthant S) : LinearIndependent ℚ (extendedFamily ρ S) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  obtain ⟨hB, c, hc, -, hA⟩ := extendedFamily_combination hρS a (fun _ _ => rfl) ha
  intro k
  cases k with
  | inl x =>
    obtain ⟨d, hd⟩ := exists_coefficient_functional hρ x.2
    have h1 := hd c
    rw [hA, hc x] at h1
    rw [← h1]
    simp [ratPairing]
  | inr j => exact hB j

theorem card_extendedFamily_index (ρ : Finset (Fin m → ℤ)) (S : Finset (Fin m)) :
    Fintype.card (ρ ⊕ {i : Fin m // i ∉ S}) = ρ.card + (m - S.card) := by
  simp [Fintype.card_subtype_compl]

theorem card_le_of_cone_subset_coordOrthant {Δ : RegularFan m} {ρ : Finset (Fin m → ℤ)} (hρ : ρ ∈ Δ.cones) {S : Finset (Fin m)}
    (hρS : rationalCone ρ ⊆ coordOrthant S) : ρ.card ≤ S.card := by
  have h1 := (extendedFamily_linearIndependent hρ hρS).fintype_card_le_finrank
  rw [card_extendedFamily_index, Module.finrank_fin_fun] at h1
  have h2 : S.card ≤ m := by simpa using S.card_le_univ
  omega

noncomputable def ratPairingLinear (w : Fin m → ℤ) : (Fin m → ℚ) →ₗ[ℚ] ℚ where
  toFun := ratPairing w
  map_add' := ratPairing_add w
  map_smul' := fun a x => by rw [ratPairing_smul]; rfl

theorem ratPairing_single (w : Fin m → ℤ) (j : Fin m) : ratPairing w (Pi.single j 1) = w j := by
  unfold ratPairing
  simp [Pi.single_apply]

private theorem extendedFamily_span_eq_top {Δ : RegularFan m} {ρ : Finset (Fin m → ℤ)} (hρ : ρ ∈ Δ.cones)
    {S : Finset (Fin m)} (hρS : rationalCone ρ ⊆ coordOrthant S) (hcard : ρ.card = S.card) :
    Submodule.span ℚ (Set.range (extendedFamily ρ S)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (extendedFamily_linearIndependent hρ hρS), card_extendedFamily_index,
    Module.finrank_fin_fun]
  have h2 : S.card ≤ m := by simpa using S.card_le_univ
  omega

theorem eq_zero_of_orthogonal_full {m : ℕ} (Δ : RegularFan m) {τ : Finset (Fin m → ℤ)} (hτ : τ ∈ Δ.cones) {S : Finset (Fin m)}
    (hτS : rationalCone τ ⊆ coordOrthant S) (hcard : τ.card = S.card) (w : Fin m → ℤ) (hw : ∀ i, i ∉ S → w i = 0)
    (hperp : ∀ h ∈ τ, ∑ i, h i * w i = 0) : w = 0 := by
  have hspan := extendedFamily_span_eq_top hτ hτS hcard
  have hL : ratPairingLinear w = 0 := by
    apply LinearMap.ext_on_range hspan
    intro k
    cases k with
    | inl g =>
      show ratPairing w (castVector g.1) = 0
      simp [ratPairing_castVector, hperp g.1 g.2]
    | inr i =>
      show ratPairing w (Pi.single i.1 1) = 0
      simp [ratPairing_single, hw i.1 i.2]
  funext j
  have h1 : ratPairing w (Pi.single j 1) = 0 := by
    show ratPairingLinear w (Pi.single j 1) = 0
    rw [hL]; rfl
  rw [ratPairing_single] at h1
  simpa using h1

theorem exists_hyperplane {Δ : RegularFan m} {ρ : Finset (Fin m → ℤ)} (hρ : ρ ∈ Δ.cones) {S : Finset (Fin m)}
    (hρS : rationalCone ρ ⊆ coordOrthant S) (hlt : ρ.card < S.card) :
    ∃ h : (Fin m → ℚ) →ₗ[ℚ] ℚ, (∀ g ∈ ρ, h (castVector g) = 0) ∧ (∀ i, i ∉ S → h (Pi.single i 1) = 0) ∧
      ∃ i ∈ S, h (Pi.single i 1) ≠ 0 := by
  have hlin := extendedFamily_linearIndependent hρ hρS
  have hWlt : Submodule.span ℚ (Set.range (extendedFamily ρ S)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 := finrank_span_eq_card hlin
    rw [htop, finrank_top, Module.finrank_fin_fun, card_extendedFamily_index] at h1
    have h2 : S.card ≤ m := by simpa using S.card_le_univ
    omega
  obtain ⟨f, hf0, hfW⟩ := Submodule.exists_le_ker_of_lt_top _ hWlt
  have hfam : ∀ k, f (extendedFamily ρ S k) = 0 :=
    fun k => LinearMap.mem_ker.mp (hfW (Submodule.subset_span ⟨k, rfl⟩))
  refine ⟨f, fun g hg => hfam (Sum.inl ⟨g, hg⟩), fun i hi => hfam (Sum.inr ⟨i, hi⟩), ?_⟩
  by_contra hcon
  push Not at hcon
  apply hf0
  apply (Pi.basisFun ℚ (Fin m)).ext
  intro i
  rw [Pi.basisFun_apply, LinearMap.zero_apply]
  by_cases hi : i ∈ S
  · exact hcon i hi
  · exact hfam (Sum.inr ⟨i, hi⟩)

theorem exists_cone_containing {Δ₀ Δ : RegularFan m} (hcoord : ∀ σ₀ ∈ Δ₀.cones, ∃ S : Finset (Fin m), σ₀ = coordGenerators S)
    (hR : Δ.IsRefinement Δ₀) {S : Finset (Fin m)} (hS : coordGenerators S ∈ Δ₀.cones) {p : Fin m → ℚ} (hp : p ∈ coordOrthant S) :
    ∃ ρ ∈ Δ.cones, rationalCone ρ ⊆ coordOrthant S ∧ p ∈ rationalCone ρ := by
  have hp0 : p ∈ Δ₀.support := by
    unfold RegularFan.support
    exact Set.mem_iUnion₂.mpr ⟨_, hS, by rw [cone_coordGenerators]; exact hp⟩
  obtain ⟨hsupp, hsub⟩ := hR
  rw [← hsupp] at hp0
  unfold RegularFan.support at hp0
  obtain ⟨σ, hσ, hpσ⟩ := Set.mem_iUnion₂.mp hp0
  obtain ⟨σ₀, hσ₀, hσσ₀⟩ := hsub σ hσ
  obtain ⟨S', rfl⟩ := hcoord σ₀ hσ₀
  rw [cone_coordGenerators] at hσσ₀
  have hnn : ∀ g ∈ σ, ∀ i, 0 ≤ g i := fun g hg => (generator_of_cone_subset_coordOrthant hσσ₀ hg).1
  refine ⟨σ.filter (fun g => ∀ i, i ∉ S → g i = 0), filter_mem_cones Δ hσ _, ?_, ?_⟩
  · apply cone_subset_coordOrthant
    intro g hg
    rw [Finset.mem_filter] at hg
    exact ⟨hnn g hg.1, hg.2⟩
  · exact mem_cone_filter_of_vanishing hnn hpσ (mem_coordOrthant_iff.mp hp).2

theorem linear_vanishing_on_cone (h : (Fin m → ℚ) →ₗ[ℚ] ℚ) {ρ : Finset (Fin m → ℤ)} (hh : ∀ g ∈ ρ, h (castVector g) = 0)
    {z : Fin m → ℚ} (hz : z ∈ rationalCone ρ) : h z = 0 := by
  obtain ⟨c, -, rfl⟩ := mem_rationalCone_iff_castVector.mp hz
  rw [map_sum]
  exact Finset.sum_eq_zero (fun v hv => by rw [map_smul, hh v hv, smul_zero])

theorem nonneg_of_limit {a b : ℚ} {N : Set ℕ} (hN : N.Infinite) (h : ∀ n ∈ N, 0 ≤ a + (1 / ((n : ℚ) + 1)) * b) :
    0 ≤ a := by
  by_contra hneg
  push Not at hneg
  obtain ⟨n, hnN, hn⟩ := hN.exists_gt ⌈|b| / (-a)⌉₊
  have hpos : (0:ℚ) < (n:ℚ) + 1 := by positivity
  have h1 := h n hnN
  have h2 : |b| / (-a) < (n:ℚ) + 1 := by
    have h3 := Nat.le_ceil (|b| / (-a))
    have h4 : (⌈|b| / (-a)⌉₊ : ℚ) < n := by exact_mod_cast hn
    linarith
  have h3 : |b| < ((n:ℚ) + 1) * (-a) := by
    rwa [div_lt_iff₀ (by linarith)] at h2
  have e : (a + 1 / ((n:ℚ) + 1) * b) * ((n:ℚ) + 1) = a * ((n:ℚ) + 1) + b := by
    field_simp
  have h5 := mul_nonneg h1 hpos.le
  rw [e] at h5
  nlinarith [le_abs_self b]

noncomputable def momentCurve (S : Finset (Fin m)) (t : ℕ) : Fin m → ℚ := fun i => if i ∈ S then (t : ℚ) ^ (i : ℕ) else 0

theorem momentCurve_mem_coordOrthant (S : Finset (Fin m)) (t : ℕ) : momentCurve S t ∈ coordOrthant S := by
  rw [mem_coordOrthant_iff]
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · simp only [momentCurve]
    split_ifs
    · positivity
    · exact le_rfl
  · simp [momentCurve, hi]

theorem linear_momentCurve_eq_eval (h : (Fin m → ℚ) →ₗ[ℚ] ℚ) (S : Finset (Fin m)) (t : ℕ) :
    h (momentCurve S t) = (∑ i ∈ S, Polynomial.C (h (Pi.single i 1)) * Polynomial.X ^ (i : ℕ)).eval (t : ℚ) := by
  have hm : momentCurve S t = ∑ i ∈ S, ((t:ℚ) ^ (i:ℕ)) • (Pi.single i 1 : Fin m → ℚ) := by
    funext j
    simp only [momentCurve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  rw [hm, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_comm]

theorem polynomial_ne_zero {S : Finset (Fin m)} (f : Fin m → ℚ) {i₀ : Fin m} (hi₀ : i₀ ∈ S) (hf : f i₀ ≠ 0) :
    (∑ i ∈ S, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) ≠ 0 := by
  intro h
  apply hf
  have := congrArg (fun P => Polynomial.coeff P (i₀ : ℕ)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i₀] at this
  · simpa using this
  · intro b _ hb
    exact if_neg (fun h' => hb (Fin.ext h').symm)
  · intro h'; exact absurd hi₀ h'

private theorem add_smul_mem_coordOrthant {S : Finset (Fin m)} {x y : Fin m → ℚ} (hx : x ∈ coordOrthant S)
    (hy : y ∈ coordOrthant S) {e : ℚ} (he : 0 ≤ e) : x + e • y ∈ coordOrthant S := by
  rw [mem_coordOrthant_iff] at hx hy ⊢
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (hx.1 i) (mul_nonneg he (hy.1 i))
  · simp [hx.2 i hi, hy.2 i hi]

private theorem exists_good_time (Δ : RegularFan m) (S : Finset (Fin m)) :
    ∃ t : ℕ, ∀ ρ ∈ Δ.cones, rationalCone ρ ⊆ coordOrthant S → ρ.card < S.card →
      ∃ h : (Fin m → ℚ) →ₗ[ℚ] ℚ, (∀ g ∈ ρ, h (castVector g) = 0) ∧ h (momentCurve S t) ≠ 0 := by
  have key : ∀ ρ : Finset (Fin m → ℤ), (ρ ∈ Δ.cones ∧ rationalCone ρ ⊆ coordOrthant S ∧ ρ.card < S.card) →
      ∃ h : (Fin m → ℚ) →ₗ[ℚ] ℚ, (∀ g ∈ ρ, h (castVector g) = 0) ∧
        {t : ℕ | h (momentCurve S t) = 0}.Finite := by
    rintro ρ ⟨hρ, hρS, hlt⟩
    obtain ⟨h, h0, -, i, hi, hne⟩ := exists_hyperplane hρ hρS hlt
    refine ⟨h, h0, ?_⟩
    have hP := polynomial_ne_zero (fun j => h (Pi.single j 1)) hi hne
    refine ((Polynomial.finite_setOfPred_isRoot hP).preimage Nat.cast_injective.injOn).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at ht ⊢
    rw [Polynomial.IsRoot, ← linear_momentCurve_eq_eval]
    exact ht
  choose! H hH0 hHfin using key
  have hfin : (⋃ ρ ∈ {ρ | ρ ∈ Δ.cones ∧ rationalCone ρ ⊆ coordOrthant S ∧ ρ.card < S.card},
      {t : ℕ | H ρ (momentCurve S t) = 0}).Finite :=
    Set.Finite.biUnion (Δ.cones.finite_toSet.subset (t := {ρ | ρ ∈ Δ.cones ∧ rationalCone ρ ⊆ coordOrthant S ∧ ρ.card < S.card}) (by intro ρ hρ; exact hρ.1)) (fun ρ hρ => hHfin ρ hρ)
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  refine ⟨t, fun ρ hρ hρS hlt => ⟨H ρ, hH0 ρ ⟨hρ, hρS, hlt⟩, fun h0 => ht ?_⟩⟩
  exact Set.mem_biUnion (show ρ ∈ {ρ | ρ ∈ Δ.cones ∧ rationalCone ρ ⊆ coordOrthant S ∧ ρ.card < S.card}
    from ⟨hρ, hρS, hlt⟩) h0

theorem exists_maximal_cone_covering {Δ₀ Δ : RegularFan m} (hcoord : ∀ σ₀ ∈ Δ₀.cones, ∃ S : Finset (Fin m), σ₀ = coordGenerators S)
    (hR : Δ.IsRefinement Δ₀) {S : Finset (Fin m)} (hS : coordGenerators S ∈ Δ₀.cones) {x : Fin m → ℚ} (hx : x ∈ coordOrthant S) :
    ∃ τ ∈ Δ.cones, rationalCone τ ⊆ coordOrthant S ∧ τ.card = S.card ∧ x ∈ rationalCone τ := by
  obtain ⟨t, ht⟩ := exists_good_time Δ S
  have hy := momentCurve_mem_coordOrthant S t
  have hp : ∀ n : ℕ, x + (1 / ((n : ℚ) + 1)) • momentCurve S t ∈ coordOrthant S :=
    fun n => add_smul_mem_coordOrthant hx hy (by positivity)
  choose R hRmem hRsub hRp using fun n : ℕ => exists_cone_containing hcoord hR hS (hp n)
  obtain ⟨ρ', hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (⟨R n, hRmem n⟩ : Δ.cones))
  have hN : {n : ℕ | R n = ρ'.1}.Infinite := by
    refine Set.Infinite.mono ?_ (Set.infinite_coe_iff.mp hinf)
    intro n hn
    exact congrArg Subtype.val (hn : (⟨R n, hRmem n⟩ : Δ.cones) = ρ')
  obtain ⟨ρ, hρ⟩ := ρ'
  have hpN : ∀ n : ℕ, R n = ρ → x + (1 / ((n : ℚ) + 1)) • momentCurve S t ∈ rationalCone ρ := by
    intro n hn
    rw [← hn]
    exact hRp n
  obtain ⟨n0, hn0⟩ := hN.nonempty
  have hρS : rationalCone ρ ⊆ coordOrthant S := by
    have hn0' : R n0 = ρ := hn0
    rw [← hn0']
    exact hRsub n0
  have hcard : ρ.card = S.card := by
    refine le_antisymm (card_le_of_cone_subset_coordOrthant hρ hρS) (not_lt.mp fun hlt => ?_)
    obtain ⟨h, h0, hne⟩ := ht ρ hρ hρS hlt
    have hzero : ∀ n : ℕ, R n = ρ → h x + 1 / ((n:ℚ) + 1) * h (momentCurve S t) = 0 := by
      intro n hn
      have := linear_vanishing_on_cone h h0 (hpN n hn)
      rwa [map_add, map_smul, smul_eq_mul] at this
    obtain ⟨n2, hn2, hlt12⟩ := hN.exists_gt n0
    have e1 := hzero n0 hn0
    have e2 := hzero n2 hn2
    have hdiff : (1 / ((n0:ℚ) + 1) - 1 / ((n2:ℚ) + 1)) * h (momentCurve S t) = 0 := by
      linear_combination e1 - e2
    have hne12 : 1 / ((n0:ℚ) + 1) - 1 / ((n2:ℚ) + 1) ≠ 0 := by
      have h3 : (n0:ℚ) < n2 := by exact_mod_cast hlt12
      have h4 := one_div_lt_one_div_of_lt (by positivity : (0:ℚ) < (n0:ℚ) + 1)
        (by linarith : (n0:ℚ) + 1 < (n2:ℚ) + 1)
      exact sub_ne_zero.mpr h4.ne'
    exact hne ((mul_eq_zero.mp hdiff).resolve_left hne12)
  have hspan := extendedFamily_span_eq_top hρ hρS hcard
  have hxmem : x ∈ Submodule.span ℚ (Set.range (extendedFamily ρ S)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxmem
  obtain ⟨-, c, -, hcout, hcx⟩ := extendedFamily_combination hρS a (mem_coordOrthant_iff.mp hx).2 ha
  refine ⟨ρ, hρ, hρS, hcard, mem_rationalCone_iff_castVector.mpr ⟨c, fun v => ?_, hcx.symm⟩⟩
  by_cases hv : v ∈ ρ
  · obtain ⟨d, hd⟩ := exists_coefficient_functional hρ hv
    have hxv : ratPairing d x = c v := by rw [← hcx]; exact hd c
    apply nonneg_of_limit (b := ratPairing d (momentCurve S t)) hN
    intro n hn
    obtain ⟨cn, hcn, hpeq⟩ := mem_rationalCone_iff_castVector.mp (hpN n hn)
    have h1 := hd cn
    rw [← hpeq, ratPairing_add, ratPairing_smul, hxv] at h1
    rw [h1]
    exact hcn v
  · exact le_of_eq (hcout v hv).symm

end Desingularization.WeakFactorization.ToricRealization
