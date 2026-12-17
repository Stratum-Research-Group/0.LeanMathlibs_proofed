import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarSubdivisionIndex
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace StarConeIndex

theorem finiteIndex_iff_forall_exists_nsmul_mem {ι : Type} [Fintype ι] (L : AddSubgroup (ι → ℤ)) :
    L.FiniteIndex ↔ ∀ x : ι → ℤ, ∃ n : ℕ, 0 < n ∧ n • x ∈ L := by
  classical
  constructor
  · intro h x
    exact ⟨L.index, Nat.pos_of_ne_zero (AddSubgroup.finiteIndex_iff.1 h), L.nsmul_index_mem x⟩
  · intro h
    choose n hn hmem using fun j : ι => h (Pi.single j 1)
    set N : ℕ := ∏ j, n j with hN
    have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hn j).ne'
    have : NeZero N := ⟨hN0⟩
    let f : (ι → ℤ) →+ (ι → ZMod N) := AddMonoidHom.compLeft (Int.castAddHom (ZMod N)) ι
    have : f.ker.FiniteIndex := inferInstance
    refine AddSubgroup.finiteIndex_of_le (H := f.ker) ?_
    intro x hx
    have hdiv : ∀ j, (n j : ℤ) ∣ x j := by
      intro j
      have h1 : ((x j : ℤ) : ZMod N) = 0 := congrFun hx j
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      exact Dvd.dvd.trans (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem n (Finset.mem_univ j))) h1
    choose c hc using hdiv
    have hx' : x = ∑ j, (c j) • ((n j) • (Pi.single j 1 : ι → ℤ)) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      rw [hc k, Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp; ring
    rw [hx']
    exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hmem j) _

theorem sum_mul_zsmul_add_zsmul {C : Type} [Fintype C] (w : C → ℚ) (a b : ℤ) (l m : C → ℤ) :
    ∑ j, w j * (((a • l + b • m) j : ℤ) : ℚ) = a * ∑ j, w j * (l j : ℚ) + b * ∑ j, w j * (m j : ℚ) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

theorem sum_single_one_mul_eq_apply {C : Type} [Fintype C] [DecidableEq C] (c : C) (l : C → ℤ) :
    ∑ j, (Pi.single c (1 : ℚ) : C → ℚ) j * (l j : ℚ) = l c := by
  simp [Pi.single_apply]

theorem sum_mul_eq_apply_of_ne_of_isStarSubdivisionCone {C C' : Type} [Fintype C] [DecidableEq C] {Φ : C' → C → ℚ} {o : C'} {g : C' → C}
    {v : C → ℚ} (hS : IsStarSubdivisionCone Φ o g v) (ξ : C') (h : ξ ≠ o) (l : C → ℤ) :
    ∑ j, Φ ξ j * (l j : ℚ) = l (g ξ) := by
  rw [hS.2.1 ξ h]; exact sum_single_one_mul_eq_apply _ _

section
variable {C : Type} [Fintype C] [DecidableEq C]

def restrictAway (i : C) : (C → ℤ) →+ ({j // j ≠ i} → ℤ) where
  toFun x := fun j => x j.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrictAway_surjective (i : C) : Function.Surjective (restrictAway i) := by
  intro y
  refine ⟨fun j => if h : j = i then 0 else y ⟨j, h⟩, ?_⟩
  ext j
  simp [restrictAway, dif_neg j.2]

theorem range_single_eq_ker_restrictAway (i : C) :
    (AddMonoidHom.single (fun _ : C => ℤ) i).range = (restrictAway i).ker := by
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    ext j
    simp [restrictAway, j.2]
  · intro h
    refine ⟨x i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · have := congrFun h ⟨j, hj⟩
      simp only [restrictAway, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at this
      simp [hj, this]

theorem index_eq_index_map_restrictAway_mul_index_comap (i : C) (L : AddSubgroup (C → ℤ)) :
    L.index = (L.map (restrictAway i)).index * (L.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index := by
  have h1 := AddSubgroup.relIndex_mul_index (le_sup_left : L ≤ L ⊔ (restrictAway i).ker)
  have h2 : L.relIndex (L ⊔ (restrictAway i).ker) = (L.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index := by
    rw [sup_comm, AddSubgroup.relIndex_sup_right, AddSubgroup.index_comap, range_single_eq_ker_restrictAway]
  have h3 : (L ⊔ (restrictAway i).ker).index = (L.map (restrictAway i)).index := by
    rw [← AddSubgroup.comap_map_eq, AddSubgroup.index_comap_of_surjective _ (restrictAway_surjective i)]
  rw [← h1, h2, h3, mul_comm]

def replaceCoordBySum (Λ : AddSubgroup (C → ℤ)) (v : C → ℚ) (i : C) : AddSubgroup (C → ℤ) where
  carrier := {y | ∃ l ∈ Λ, (∀ j, j ≠ i → y j = l j) ∧ (y i : ℚ) = ∑ j, v j * (l j : ℚ)}
  zero_mem' := ⟨0, Λ.zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl, h1, h2⟩ ⟨m, hm, h3, h4⟩
    refine ⟨l + m, Λ.add_mem hl hm, fun j hj => by simp [h1 j hj, h3 j hj], ?_⟩
    simp only [Pi.add_apply]
    push_cast
    rw [h2, h4, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  neg_mem' := by
    rintro a ⟨l, hl, h1, h2⟩
    refine ⟨-l, Λ.neg_mem hl, fun j hj => by simp [h1 j hj], ?_⟩
    simp only [Pi.neg_apply]
    push_cast
    rw [h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_update_mem_replaceCoordBySum (Λ : AddSubgroup (C → ℤ)) (v : C → ℚ) (i : C) (hv : v ∈ rationalDual Λ) (l : C → ℤ)
    (hl : l ∈ Λ) : ∃ z : ℤ, (z : ℚ) = ∑ j, v j * (l j : ℚ) ∧ Function.update l i z ∈ replaceCoordBySum Λ v i := by
  obtain ⟨z, hz⟩ := hv l hl
  exact ⟨z, hz.symm, l, hl, fun j hj => by simp [hj], by simp [hz]⟩

theorem map_restrictAway_replaceCoordBySum (Λ : AddSubgroup (C → ℤ)) (v : C → ℚ) (i : C) (hv : v ∈ rationalDual Λ) :
    (replaceCoordBySum Λ v i).map (restrictAway i) = Λ.map (restrictAway i) := by
  ext y
  simp only [AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨l, hl, h1, _⟩, rfl⟩
    exact ⟨l, hl, by ext j; simp [restrictAway, h1 j.1 j.2]⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨z, _, hm⟩ := exists_update_mem_replaceCoordBySum Λ v i hv l hl
    exact ⟨_, hm, by ext j; simp [restrictAway, j.2]⟩

end

section
variable {C : Type} [Fintype C] [DecidableEq C]

theorem index_comap_single_replaceCoordBySum_lt (Λ : AddSubgroup (C → ℤ)) (v : C → ℚ) (i : C) (hv : v ∈ rationalDual Λ) (hvi : 0 < v i)
    (hv1 : v i < 1) (hn : (Λ.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index ≠ 0) :
    ((replaceCoordBySum Λ v i).comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index ≠ 0 ∧
    ((replaceCoordBySum Λ v i).comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index <
      (Λ.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index := by
  obtain ⟨n, hn'⟩ : ∃ n, n = (Λ.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index := ⟨_, rfl⟩
  rw [← hn'] at hn ⊢
  have hmem : (Pi.single i (n : ℤ) : C → ℤ) ∈ Λ := by
    have := (Λ.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).nsmul_index_mem (1 : ℤ)
    rw [AddSubgroup.mem_comap, ← hn'] at this
    simpa using this
  obtain ⟨z, hz⟩ := hv _ hmem
  have hsum : ∑ j, v j * (((Pi.single i (n : ℤ) : C → ℤ) j : ℤ) : ℚ) = v i * n := by
    simp [Pi.single_apply]
  rw [hsum] at hz
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hz0 : 0 < z := by
    have : (0 : ℚ) < z := by rw [← hz]; positivity
    exact_mod_cast this
  have hzn : z < n := by
    have : (z : ℚ) < n := by rw [← hz]; exact mul_lt_of_lt_one_left hnpos hv1
    exact_mod_cast this
  have hzmem : z ∈ (replaceCoordBySum Λ v i).comap (AddMonoidHom.single (fun _ : C => ℤ) i) := by
    rw [AddSubgroup.mem_comap]
    refine ⟨_, hmem, fun j hj => by simp [hj], ?_⟩
    rw [hsum, hz]
    simp
  have hd := AddSubgroup.index_dvd_of_le ((AddSubgroup.zmultiples_le_of_mem hzmem))
  rw [Int.index_zmultiples] at hd
  have habs : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz0.le
  have hpos : 0 < z.natAbs := by omega
  exact ⟨fun h0 => by rw [h0, zero_dvd_iff] at hd; omega, (Nat.le_of_dvd hpos hd).trans_lt (by omega)⟩

def starConeCoords {C' : Type} [DecidableEq C'] (o : C') (g : C' → C) (i : C) : (C → ℤ) →+ (C' → ℤ) where
  toFun y := fun ξ => if ξ = o then y i else y (g ξ)
  map_zero' := by ext ξ; simp
  map_add' a b := by
    ext ξ
    simp only [Pi.add_apply]
    split_ifs <;> rfl

theorem starConeCoords_surjective {C' : Type} [DecidableEq C'] (o : C') (g : C' → C) (i : C)
    (hinj : ∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') (hgi : ∀ ξ, ξ ≠ o → g ξ ≠ i) :
    Function.Surjective (starConeCoords o g i) := by
  classical
  intro μ
  let y : C → ℤ := fun j => if j = i then μ o else if h : ∃ ξ, ξ ≠ o ∧ g ξ = j then μ h.choose else 0
  refine ⟨y, ?_⟩
  ext ξ
  show (if ξ = o then y i else y (g ξ)) = μ ξ
  by_cases hξ : ξ = o
  · subst hξ
    rw [if_pos rfl]
    show (if i = i then μ ξ else _) = μ ξ
    rw [if_pos rfl]
  · rw [if_neg hξ]
    have hex : ∃ ξ', ξ' ≠ o ∧ g ξ' = g ξ := ⟨ξ, hξ, rfl⟩
    have hc := hex.choose_spec
    have he : hex.choose = ξ := hinj _ _ hc.1 hξ hc.2
    show (if g ξ = i then μ o else if h : ∃ ξ', ξ' ≠ o ∧ g ξ' = g ξ then μ h.choose else 0) = μ ξ
    rw [if_neg (hgi ξ hξ), dif_pos hex, he]

end

end StarConeIndex

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarConeIndex in
theorem starSubdivisionFiniteIndexIff : StarSubdivisionFiniteIndexIff := by
  classical
  intro C C' _ _ _ Λ Λ' Φ o Λ₀ g v hI hS hI0 ⟨l₀, hl₀, hz, hd⟩
  rw [finiteIndex_iff_forall_exists_nsmul_mem, finiteIndex_iff_forall_exists_nsmul_mem]
  constructor
  · intro h x
    obtain ⟨n, hn, hm⟩ := h (fun ξ => if hξ : ξ = o then 0 else x ⟨ξ, hξ⟩)
    obtain ⟨l, hl, he⟩ := (hI _).1 hm
    refine ⟨n, hn, (hI0 _).2 ⟨l, hl, fun ξ => ?_⟩⟩
    have := he ξ.1
    simpa [dif_neg ξ.2] using this
  · intro h μ
    obtain ⟨n, hn, hm⟩ := h (fun ξ => μ ξ.1)
    obtain ⟨l, hl, he⟩ := (hI0 _).1 hm
    obtain ⟨q, hq⟩ : ∃ q : ℚ, q = ((n : ℚ) * μ o - ∑ j, v j * (l j : ℚ)) / ∑ j, v j * (l₀ j : ℚ) :=
      ⟨_, rfl⟩
    have key : q * ∑ j, v j * (l₀ j : ℚ) = (n : ℚ) * μ o - ∑ j, v j * (l j : ℚ) := by
      rw [hq]; field_simp
    have hqd : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, (hI _).2 ⟨(q.den : ℤ) • l + q.num • l₀, ?_, fun ξ => ?_⟩⟩
    · exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hl _) (AddSubgroup.zsmul_mem _ hl₀ _)
    · rw [sum_mul_zsmul_add_zsmul]
      by_cases hξ : ξ = o
      · subst hξ
        rw [hS.1, hqd]
        simp only [Pi.smul_apply, nsmul_eq_mul]
        push_cast
        linear_combination (-(q.den : ℚ)) * key
      · rw [sum_mul_eq_apply_of_ne_of_isStarSubdivisionCone hS ξ hξ, sum_mul_eq_apply_of_ne_of_isStarSubdivisionCone hS ξ hξ, hz ξ hξ]
        have := he ⟨ξ, hξ⟩
        rw [sum_mul_eq_apply_of_ne_of_isStarSubdivisionCone hS ξ hξ] at this
        simp only [Pi.smul_apply, nsmul_eq_mul] at this ⊢
        push_cast at this ⊢
        rw [← this]; ring

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarConeIndex in
theorem starSubdivisionIndexLT : StarSubdivisionIndexLT := by
  classical
  intro C C' _ _ _ Λ Λ' Φ o g v i hfin hI hS hv hv1 hvi hgi
  have hΛ' : Λ' = (replaceCoordBySum Λ v i).map (starConeCoords o g i) := by
    ext μ
    rw [hI μ, AddSubgroup.mem_map]
    constructor
    · rintro ⟨l, hl, he⟩
      obtain ⟨z, hz, hm⟩ := exists_update_mem_replaceCoordBySum Λ v i hv l hl
      refine ⟨_, hm, ?_⟩
      ext ξ
      show (if ξ = o then Function.update l i z i else Function.update l i z (g ξ)) = μ ξ
      by_cases hξ : ξ = o
      · subst hξ
        rw [if_pos rfl, Function.update_self]
        have := he ξ
        rw [hS.1, ← hz] at this
        exact_mod_cast this.symm
      · rw [if_neg hξ, Function.update_of_ne (hgi ξ hξ)]
        have := he ξ
        rw [sum_mul_eq_apply_of_ne_of_isStarSubdivisionCone hS ξ hξ] at this
        exact_mod_cast this.symm
    · rintro ⟨y, ⟨l, hl, h1, h2⟩, rfl⟩
      refine ⟨l, hl, fun ξ => ?_⟩
      show ((if ξ = o then y i else y (g ξ) : ℤ) : ℚ) = _
      by_cases hξ : ξ = o
      · subst hξ; rw [if_pos rfl, hS.1, h2]
      · rw [if_neg hξ, sum_mul_eq_apply_of_ne_of_isStarSubdivisionCone hS ξ hξ, h1 _ (hgi ξ hξ)]
  have hsurj := starConeCoords_surjective o g i hS.2.2.1 hgi
  have hdvd : Λ'.index ∣ (replaceCoordBySum Λ v i).index := by
    rw [hΛ']; exact AddSubgroup.index_map_dvd _ hsurj
  have hΛ0 : Λ.index ≠ 0 := AddSubgroup.finiteIndex_iff.1 hfin
  have e1 := index_eq_index_map_restrictAway_mul_index_comap i Λ
  have e2 := index_eq_index_map_restrictAway_mul_index_comap i (replaceCoordBySum Λ v i)
  rw [map_restrictAway_replaceCoordBySum Λ v i hv] at e2
  have hA : (Λ.map (restrictAway i)).index ≠ 0 := fun h => hΛ0 (by rw [e1, h, zero_mul])
  have hB : (Λ.comap (AddMonoidHom.single (fun _ : C => ℤ) i)).index ≠ 0 :=
    fun h => hΛ0 (by rw [e1, h, mul_zero])
  obtain ⟨hB0, hBlt⟩ := index_comap_single_replaceCoordBySum_lt Λ v i hv hvi (hv1 i) hB
  have hD0 : (replaceCoordBySum Λ v i).index ≠ 0 := by rw [e2]; exact mul_ne_zero hA hB0
  have hDlt : (replaceCoordBySum Λ v i).index < Λ.index := by
    rw [e2, e1]
    have := Nat.pos_of_ne_zero hA
    nlinarith
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hdvd
  refine ⟨AddSubgroup.finiteIndex_iff.2 ?_, hle.trans_lt hDlt⟩
  intro h
  rw [h, zero_dvd_iff] at hdvd
  exact hD0 hdvd

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
