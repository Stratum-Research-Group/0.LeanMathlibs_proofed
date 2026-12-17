import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def OrdIsAdditiveAlong (π : IdealSheaf k K) (ξ : Subalgebra k K) : Prop :=
  (∀ m ∈ boundaryMonoid π ξ, ∀ m' ∈ boundaryMonoid π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x

section
variable {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_isUnitIn_mul (hO : OrdIsAdditiveAlong π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) : ord π ξ (u * x) = ord π ξ x :=
  hO.2 u hu x

theorem ord_div (hO : OrdIsAdditiveAlong π ξ) {m m' : K} (hm : m ∈ boundaryMonoid π ξ) (hm' : m' ∈ boundaryMonoid π ξ) :
    ord π ξ (m / m') = ord π ξ m - ord π ξ m' := (hO.1 m hm m' hm').2.1

theorem ord_nonneg (hO : OrdIsAdditiveAlong π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) : 0 ≤ ord π ξ m :=
  (hO.1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hO : OrdIsAdditiveAlong π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) : ord π ξ m = 0 ↔ IsUnitIn ξ m :=
  (hO.1 m hm m hm).2.2.2

theorem ord_eq_of_isUnitIn_div (hO : OrdIsAdditiveAlong π ξ) {m m' : K} (hm : m ≠ 0) (hu : IsUnitIn ξ (m' / m)) :
    ord π ξ m' = ord π ξ m := by
  have : m' = m' / m * m := by field_simp
  rw [this, ord_isUnitIn_mul hO hu]
end

theorem two_le_ncard_components_of_not_isSimplicial {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} (hfin : (components V π η).Finite)
    (hprim : ∀ ξ : components V π η, ∃ l ∈ monomialLattice V π η, l ξ = 1) (hns : ¬ IsSimplicial V π η) :
    2 ≤ (components V π η).ncard := by
  by_contra h
  have : Finite (components V π η) := hfin.to_subtype
  have hs : (components V π η).Subsingleton := (Set.ncard_le_one_iff_subsingleton).1 (by omega)
  have : Subsingleton (components V π η) := hs.coe_sort
  exact hns (finiteIndex_of_subsingleton _ hprim)

theorem exists_weightedOrderSum_eq_intCast {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} (hfin : (components V π η).Finite) (m : K) :
    ∃ z : ℤ, weightedOrderSum V π η (fun _ => 1) m = z := by
  let := hfin.fintype
  refine ⟨∑ ξ : components V π η, ord π ξ.1 m, ?_⟩
  rw [weightedOrderSum, finsum_eq_sum_of_fintype]; push_cast; simp

theorem isSimplicial_of_monomialLattice_eq_top {V : PointSpace k K} {π : IdealSheaf k K} {R η : Subalgebra k K} (hle : R ≤ η)
    (hmono : boundaryMonoid π R ⊆ boundaryMonoid π η) (htop : monomialLattice V π R = ⊤) : IsSimplicial V π η := by
  classical
  have hsub : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hle.trans hx.2.1, hx.2.2⟩
  let res : (components V π R → ℤ) →+ (components V π η → ℤ) :=
    { toFun := fun l x => l ⟨x.1, hsub x.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hle' : (monomialLattice V π R).map res ≤ monomialLattice V π η := by
    show (AddSubgroup.closure (tropicalization V π R '' boundaryMonoid π R)).map res ≤ _
    rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact AddSubgroup.subset_closure ⟨m, hmono hm, rfl⟩
  have : monomialLattice V π η = ⊤ := by
    rw [eq_top_iff]; intro μ _
    apply hle'
    refine AddSubgroup.mem_map.2 ⟨fun x => if h : x.1 ∈ components V π η then μ ⟨x.1, h⟩ else 0,
      by rw [htop]; trivial, ?_⟩
    funext x; simp [res, x.2]
  unfold IsSimplicial; rw [this]; exact ⟨by simp⟩

theorem isSimplicial_of_components_eq_insert (hVr : VarietyProperties k) (hR : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionFiniteIndexIff)
    {V W : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} {c : ℕ}
    (hV : IsNormalVariety V) (hW : IsNormalVariety W) (hsubV : ∀ R ∈ V, π R ⊆ R)
    (hgV : ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' → boundaryMonoid π R ⊆ boundaryMonoid π R')
    (hgW : ∀ R ∈ W, ∀ R' ∈ W, R ≤ R' → boundaryMonoid π R ⊆ boundaryMonoid π R')
    (hOrd : ∀ ξ : Subalgebra k K, IsChartPoint ξ → IsBoundaryComponent π ξ → OrdIsAdditiveAlong π ξ)
    (hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ W)
    {R R' ρ ζ : Subalgebra k K} (hRV : R ∈ V) (hR'W : R' ∈ W)
    (hfC : (components V π R).Finite) (hfC' : (components W π R').Finite) (hmRR' : boundaryMonoid π R ⊆ boundaryMonoid π R')
    (hgen0 : (∃ m ∈ boundaryMonoid π R, IsUnitIn ρ m ∧ ∀ ξ ∈ components V π R, (ρ ≤ ξ ↔ ord π ξ m = 0)) ∧
      ∀ m' ∈ boundaryMonoid π ρ, ∃ m ∈ boundaryMonoid π R, IsUnitIn ρ (m' / m))
    (hρV : ρ ∈ V) (hRρ : R ≤ ρ) (hρη : ¬ ρ ≤ η)
    (hηρ : ¬ components V π η ⊆ components V π ρ) (hRη : R ≤ η)
    (hc : 0 < c) (hζ : ζ ∉ V) (hcomps : components W π R' = insert ζ (components V π ρ))
    (hord : ∀ m ∈ boundaryMonoid π R, (c : ℚ) * (ord π ζ m : ℚ) = weightedOrderSum V π η (fun _ => 1) m)
    (hmono : ∀ m' ∈ boundaryMonoid π R', ∃ m₁ ∈ boundaryMonoid π R, ∃ m₂ ∈ boundaryMonoid π R, IsUnitIn R' (m' * m₂ / m₁))
    (hsimp : IsSimplicial W π ρ) : IsSimplicial W π R' := by
  classical
  obtain ⟨⟨mρ, hmρ, -, hmρz⟩, hgen⟩ := hgen0
  let : Fintype (components V π R) := hfC.fintype
  let : Fintype (components W π R') := hfC'.fintype
  have hρW : ρ ∈ W := hoff ρ hρV hρη
  have hρeq : components W π ρ = components V π ρ := components_eq_of_not_le hVr hV hW hoff hρV hρW hρη
  have compsρR : components V π ρ ⊆ components V π R := fun x hx => ⟨hx.1, hRρ.trans hx.2.1, hx.2.2⟩
  have hηR : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hRη.trans hx.2.1, hx.2.2⟩
  obtain ⟨j, hjη, hjρ⟩ := Set.not_subset.1 hηρ
  have hjR : j ∈ components V π R := hηR hjη
  let o : components W π R' := ⟨ζ, by rw [hcomps]; exact Set.mem_insert _ _⟩
  have memρ : ∀ ξ : components W π R', ξ ≠ o → ξ.1 ∈ components V π ρ := by
    intro ξ hne
    have h : ξ.1 ∈ insert ζ (components V π ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hne
    · exact h
  let g : components W π R' → components V π R := fun ξ =>
    if h : ξ.1 ∈ components V π ρ then ⟨ξ.1, compsρR h⟩ else ⟨j, hjR⟩
  have hg : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := fun ξ hne => by simp [g, memρ ξ hne]
  let v : components V π R → ℚ := fun x => if x.1 ∈ components V π η then 1 / c else 0
  let Φ : components W π R' → components V π R → ℚ := fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hv0 : ∀ x, 0 ≤ v x := fun x => by simp only [v]; split_ifs <;> positivity
  have hmx' : ∀ x ∈ components W π R', boundaryMonoid π R ⊆ boundaryMonoid π x := fun x hx =>
    hmRR'.trans (hgW _ hR'W _ hx.1 hx.2.1)
  have hmx : ∀ x ∈ components V π R, boundaryMonoid π R ⊆ boundaryMonoid π x := fun x hx => hgV _ hRV _ hx.1 hx.2.1
  have h1 : IsImageLattice (monomialLattice V π R) Φ (monomialLattice W π R') := by
    show IsImageLattice (AddSubgroup.closure (tropicalization V π R '' boundaryMonoid π R)) Φ
      (AddSubgroup.closure (tropicalization W π R' '' boundaryMonoid π R'))
    apply isImageLattice_closure_of_generators
    · intro m hm
      refine ⟨hmRR' hm, funext fun ξ => ?_⟩
      show ∑ x, Φ ξ x * (ord π x.1 m : ℚ) = (ord π ξ.1 m : ℚ)
      by_cases hξ : ξ = o
      · have hΦ : Φ ξ = v := if_pos hξ
        rw [hΦ, hξ]
        show ∑ x, v x * (ord π x.1 m : ℚ) = (ord π ζ m : ℚ)
        have hfη : (components V π η).Finite := hfC.subset hηR
        let : Fintype (components V π η) := hfη.fintype
        have e1 : ∑ x, v x * (ord π x.1 m : ℚ) =
            ∑ x : components V π R, (if x.1 ∈ components V π η then (1 * (ord π x.1 m : ℚ)) / c else 0) :=
          Finset.sum_congr rfl (fun x _ => by simp only [v]; split_ifs <;> ring)
        rw [e1, sum_ite_mem_eq_finsum_of_subset hηR (fun a => (1 * (ord π a m : ℚ)) / c), finsum_eq_sum_of_fintype,
          ← Finset.sum_div]
        have e2 : weightedOrderSum V π η (fun _ => 1) m = ∑ i : components V π η, 1 * (ord π i.1 m : ℚ) := by
          rw [weightedOrderSum, finsum_eq_sum_of_fintype]
        rw [← e2, ← hord m hm]
        have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
        field_simp
      · have hΦ : Φ ξ = Pi.single (g ξ) 1 := if_neg hξ
        rw [hΦ]
        simp [Pi.single_apply, hg ξ hξ]
    · intro m' hm'
      obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
      refine ⟨m₁, h₁, m₂, h₂, funext fun ξ => ?_⟩
      show ord π ξ.1 m' = ord π ξ.1 m₁ - ord π ξ.1 m₂
      have hx : ξ.1 ∈ components W π R' := ξ.2
      have hp : IsChartPoint ξ.1 := isChartPoint_of_mem hW hx.1
      have h1x := hmx' _ hx h₁
      have h2x := hmx' _ hx h₂
      rw [← ord_div (hOrd _ hp hx.2.2) h1x h2x]
      apply ord_eq_of_isUnitIn_div (hOrd _ hp hx.2.2) (div_ne_zero h1x.2.1 h2x.2.1)
      have : m' / (m₁ / m₂) = m' * m₂ / m₁ := by
        have := h1x.2.1; have := h2x.2.1; field_simp
      rw [this]; exact isUnitIn_of_le hx.2.1 hu
  have h2 : IsStarShape Φ o g v := by
    refine ⟨if_pos rfl, fun ξ hξ => if_neg hξ, fun ξ ξ₂ hξ hξ₂ he => ?_, hv0⟩
    apply Subtype.ext; rw [← hg ξ hξ, ← hg ξ₂ hξ₂, he]
  let e : {ξ : components W π R' // ξ ≠ o} ≃ components W π ρ :=
    { toFun := fun ξ => ⟨ξ.1.1, by rw [hρeq]; exact memρ ξ.1 ξ.2⟩
      invFun := fun x => ⟨⟨x.1, by
          rw [hcomps]; exact Or.inr (by rw [← hρeq]; exact x.2)⟩, fun h => hζ (by
          have h2 : x.1 = ζ := congrArg Subtype.val h
          rw [← h2]; exact (show x.1 ∈ components V π ρ by rw [← hρeq]; exact x.2).1)⟩
      left_inv := fun ξ => rfl
      right_inv := fun x => rfl }
  have h3 : IsImageLattice (monomialLattice V π R) (fun ξ : {ξ : components W π R' // ξ ≠ o} => Φ ξ.1)
      ((monomialLattice W π ρ).map (precompEquivAddHom e)) := by
    have hmap : (monomialLattice W π ρ).map (precompEquivAddHom e) =
        AddSubgroup.closure ((fun m => precompEquivAddHom e (tropicalization W π ρ m)) '' boundaryMonoid π ρ) := by
      show (AddSubgroup.closure (tropicalization W π ρ '' boundaryMonoid π ρ)).map (precompEquivAddHom e) = _
      rw [AddMonoidHom.map_closure, Set.image_image]
    rw [hmap]
    show IsImageLattice (AddSubgroup.closure (tropicalization V π R '' boundaryMonoid π R)) _ _
    apply isImageLattice_closure_of_generators
    · intro m hm
      refine ⟨hgV _ hRV _ hρV hRρ hm, funext fun ξ => ?_⟩
      show ∑ x, Φ ξ.1 x * (ord π x.1 m : ℚ) = (ord π ξ.1.1 m : ℚ)
      have hΦ : Φ ξ.1 = Pi.single (g ξ.1) 1 := if_neg ξ.2
      rw [hΦ]
      simp [Pi.single_apply, hg ξ.1 ξ.2]
    · intro m' hm'
      obtain ⟨m, hm, hu⟩ := hgen m' hm'
      refine ⟨m, hm, 1, one_mem_boundaryMonoid_of_subset (hsubV _ hRV), funext fun ξ => ?_⟩
      show ord π ξ.1.1 m' = ord π ξ.1.1 m - ord π ξ.1.1 1
      have hx : ξ.1.1 ∈ components V π ρ := memρ ξ.1 ξ.2
      have hp := isChartPoint_of_mem hV hx.1
      have h1m : (1 : K) ∈ boundaryMonoid π ξ.1.1 := one_mem_boundaryMonoid_of_subset (hsubV _ hx.1)
      have h10 : ord π ξ.1.1 1 = 0 := (ord_eq_zero_iff_isUnitIn (hOrd _ hp hx.2.2) h1m).2
        ⟨ξ.1.1.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.1.1.one_mem⟩
      rw [h10, sub_zero]
      exact ord_eq_of_isUnitIn_div (hOrd _ hp hx.2.2) hm.2.1 (isUnitIn_of_le hx.2.1 hu)
  have h4 : ∃ l ∈ monomialLattice V π R, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ x, v x * (l x : ℚ) ≠ 0 := by
    refine ⟨tropicalization V π R mρ, AddSubgroup.subset_closure ⟨mρ, hmρ, rfl⟩, fun ξ hξ => ?_, ?_⟩
    · show ord π (g ξ).1 mρ = 0
      rw [hg ξ hξ]; exact (hmρz ξ.1 (compsρR (memρ ξ hξ))).1 (memρ ξ hξ).2.1
    · apply ne_of_gt
      apply Finset.sum_pos'
      · intro x _
        apply mul_nonneg (hv0 x)
        exact_mod_cast ord_nonneg (hOrd _ (isChartPoint_of_mem hV x.2.1) x.2.2.2) (hmx _ x.2 hmρ)
      · refine ⟨⟨j, hjR⟩, Finset.mem_univ _, ?_⟩
        show 0 < v ⟨j, hjR⟩ * (ord π j mρ : ℚ)
        have hv : v ⟨j, hjR⟩ = 1 / c := if_pos hjη
        have hne : ord π j mρ ≠ 0 := fun h0 => hjρ ⟨hjη.1, (hmρz j hjR).2 h0, hjη.2.2⟩
        have hnn := ord_nonneg (hOrd _ (isChartPoint_of_mem hV hjR.1) hjR.2.2) (hmx _ hjR hmρ)
        rw [hv]
        apply mul_pos (by positivity)
        exact_mod_cast lt_of_le_of_ne hnn (Ne.symm hne)
  have key := finiteIndex_iff_of_isStarShape hR _ _ (monomialLattice V π R) (monomialLattice W π R') Φ o ((monomialLattice W π ρ).map (precompEquivAddHom e)) g v
    h1 h2 h3 h4
  exact key.2 ((finiteIndex_map_precompEquivAddHom_iff e _).2 hsimp)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion
