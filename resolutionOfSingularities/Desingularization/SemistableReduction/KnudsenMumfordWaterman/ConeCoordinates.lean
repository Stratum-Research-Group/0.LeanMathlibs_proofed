import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem sum_ite_mem_smul_eq_sum {r : ℕ} {S T : Finset (RatVec r)} (h : S ⊆ T) (a : RatVec r → ℚ) :
    ∑ v ∈ T, (if v ∈ S then a v else 0) • v = ∑ v ∈ S, a v • v := by
  symm
  calc ∑ v ∈ S, a v • v = ∑ v ∈ S, (if v ∈ S then a v else 0) • v :=
        Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    _ = _ := Finset.sum_subset h fun v _ hv => by rw [if_neg hv, zero_smul]

theorem finiteCone_subset_finiteCone_of_subset {r : ℕ} {S T : Finset (RatVec r)} (h : S ⊆ T) : finiteCone S ⊆ finiteCone T := by
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun v => if v ∈ S then a v else 0, fun v => ?_, (sum_ite_mem_smul_eq_sum h a).symm⟩
  show 0 ≤ (if v ∈ S then a v else 0)
  split_ifs
  · exact ha v
  · exact le_refl 0

theorem eq_of_sum_smul_eq_of_isLinearIndep {r : ℕ} {T : Finset (RatVec r)} (hT : IsLinearIndep T) {f h : RatVec r → ℚ}
    (he : ∑ a ∈ T, f a • a = ∑ a ∈ T, h a • a) : ∀ a ∈ T, f a = h a := by
  intro a ha
  have hT' := linearIndepOn_finset_iff.mp hT (fun a => f a - h a) (by
    simp only [id, sub_smul, Finset.sum_sub_distrib, he, sub_self]) a ha
  exact sub_eq_zero.mp hT'

theorem isTight_of_subset {r : ℕ} {B S S' : Finset (RatVec r)} {g : RatVec r → ℚ} (hS : IsTight B g S)
    (h : S' ⊆ S) : IsTight B g S' := by
  obtain ⟨hSB, m, hm, hmS⟩ := hS
  exact ⟨h.trans hSB, m, hm, fun a ha => hmS a (h ha)⟩

theorem eq_of_sum_smul_eq_of_isTight {r : ℕ} {B S S' : Finset (RatVec r)} {g : RatVec r → ℚ} (hs : IsSimplicial B g)
    (hS : IsTight B g S) (hS' : IsTight B g S') {α β : RatVec r → ℚ} (hα : ∀ v, 0 ≤ α v)
    (hβ : ∀ v, 0 ≤ β v) (he : ∑ a ∈ S, α a • a = ∑ a ∈ S', β a • a) :
    (∀ a ∈ S, a ∉ S' → α a = 0) ∧ (∀ a ∈ S, a ∈ S' → α a = β a) := by
  classical
  obtain ⟨hSB, m, hm, hmS⟩ := hS
  obtain ⟨hSB', m', hm', hmS'⟩ := hS'
  have e1 : m (∑ a ∈ S, α a • a) = ∑ a ∈ S, α a * g a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul, hmS a ha]
  have e2 : m (∑ a ∈ S', β a • a) = ∑ a ∈ S', β a * m a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  have e3 : m' (∑ a ∈ S', β a • a) = ∑ a ∈ S', β a * g a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, smul_eq_mul, hmS' a ha]
  have e4 : m' (∑ a ∈ S, α a • a) = ∑ a ∈ S, α a * m' a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  have i1 : ∑ a ∈ S, α a * g a ≤ ∑ a ∈ S, α a * m' a :=
    Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hm' a (hSB ha)) (hα a)
  rw [he] at e1 e4
  have hnn : ∀ a ∈ S', 0 ≤ β a * (m a - g a) := fun a ha =>
    mul_nonneg (hβ a) (sub_nonneg.mpr (hm a (hSB' ha)))
  have hz : ∑ a ∈ S', β a * (m a - g a) = 0 := by
    have hle := Finset.sum_nonneg hnn
    have hd : ∑ a ∈ S', β a * (m a - g a) = ∑ a ∈ S', β a * m a - ∑ a ∈ S', β a * g a := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hβ0 : ∀ a ∈ S', m a ≠ g a → β a = 0 := fun a ha hne => by
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a ha
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
  set T := S ∪ S'.filter (fun a => m a = g a) with hT
  have hTt : IsTight B g T := by
    refine ⟨Finset.union_subset hSB ((Finset.filter_subset _ _).trans hSB'), m, hm, fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with h | h
    · exact hmS a h
    · exact (Finset.mem_filter.mp h).2
  have hTi := hs T hTt
  have hST : S ⊆ T := Finset.subset_union_left
  have hSubsetUnion : T ⊆ S ∪ S' := Finset.union_subset_union (le_refl S) (Finset.filter_subset _ _)
  have sf : ∑ a ∈ T, (if a ∈ S then α a else 0) • a = ∑ a ∈ S, α a • a := sum_ite_mem_smul_eq_sum hST α
  have sh : ∑ a ∈ T, (if a ∈ S' then β a else 0) • a = ∑ a ∈ S', β a • a := by
    rw [← sum_ite_mem_smul_eq_sum (Finset.subset_union_right : S' ⊆ S ∪ S') β]
    refine Finset.sum_subset hSubsetUnion fun x _ hx => ?_
    by_cases hx' : x ∈ S'
    · have hne : m x ≠ g x := fun h => hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx', h⟩))
      rw [if_pos hx', hβ0 x hx' hne, zero_smul]
    · rw [if_neg hx', zero_smul]
  have hfh := eq_of_sum_smul_eq_of_isLinearIndep hTi (sf.trans (he.trans sh.symm))
  refine ⟨fun a ha ha' => ?_, fun a ha ha' => ?_⟩
  · have := hfh a (hST ha); rwa [if_pos ha, if_neg ha'] at this
  · have := hfh a (hST ha); rwa [if_pos ha, if_pos ha'] at this

theorem coneInterEqConeInterOfTight : ConeInterEqConeInterOfTight := by
  intro r B S S' g hs hS hS'
  ext p
  constructor
  · intro hp
    obtain ⟨⟨α, hα, hpα⟩, ⟨β, hβ, hpβ⟩⟩ := hp
    obtain ⟨h1, -⟩ := eq_of_sum_smul_eq_of_isTight hs hS hS' hα hβ (hpα.symm.trans hpβ)
    refine ⟨α, hα, ?_⟩
    rw [hpα]
    exact (Finset.sum_subset Finset.inter_subset_left (fun a ha ha' => by
      rw [h1 a ha (fun h => ha' (Finset.mem_inter.mpr ⟨ha, h⟩)), zero_smul])).symm
  · intro hp
    exact ⟨finiteCone_subset_finiteCone_of_subset Finset.inter_subset_left hp, finiteCone_subset_finiteCone_of_subset Finset.inter_subset_right hp⟩

theorem eq_sum_filter_pos_smul_of_isCoordinates {r : ℕ} {B : Finset (RatVec r)} {g : RatVec r → ℚ} {p : RatVec r} {a : RatVec r → ℚ}
    (h : IsCoordinates B g p a) : p = ∑ v ∈ B.filter (fun v => 0 < a v), a v • v := by
  obtain ⟨h0, -, -, hp⟩ := h
  rw [hp]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv' => ?_).symm
  have : ¬ 0 < a v := fun h => hv' (Finset.mem_filter.mpr ⟨hv, h⟩)
  rw [le_antisymm (not_lt.mp this) (h0 v), zero_smul]

theorem isCoordinates_unique_of_isSimplicial {r : ℕ} {B : Finset (RatVec r)} {g : RatVec r → ℚ} {p : RatVec r}
    {a b : RatVec r → ℚ} (hs : IsSimplicial B g) (ha : IsCoordinates B g p a) (hb : IsCoordinates B g p b) :
    a = b := by
  have pa := eq_sum_filter_pos_smul_of_isCoordinates ha
  have pb := eq_sum_filter_pos_smul_of_isCoordinates hb
  obtain ⟨ha0, haB, hTa, -⟩ := ha
  obtain ⟨hb0, hbB, hTb, -⟩ := hb
  obtain ⟨k1, k2⟩ := eq_of_sum_smul_eq_of_isTight hs hTa hTb ha0 hb0 (pa.symm.trans pb)
  obtain ⟨k1', -⟩ := eq_of_sum_smul_eq_of_isTight hs hTb hTa hb0 ha0 (pb.symm.trans pa)
  funext v
  by_cases hvB : v ∈ B
  · rcases (ha0 v).lt_or_eq with h | h
    · have hvS : v ∈ B.filter (fun v => 0 < a v) := Finset.mem_filter.mpr ⟨hvB, h⟩
      by_cases hv' : v ∈ B.filter (fun v => 0 < b v)
      · exact k2 v hvS hv'
      · exact absurd (k1 v hvS hv') (ne_of_gt h)
    · rcases (hb0 v).lt_or_eq with h' | h'
      · have hvS' : v ∈ B.filter (fun v => 0 < b v) := Finset.mem_filter.mpr ⟨hvB, h'⟩
        have hv : v ∉ B.filter (fun v => 0 < a v) := fun hh => by
          have := (Finset.mem_filter.mp hh).2; linarith
        exact absurd (k1' v hvS' hv) (ne_of_gt h')
      · rw [← h, ← h']
  · rw [haB v hvB, hbB v hvB]

theorem memConeIffSupportSubset : MemConeIffSupportSubset := by
  intro r B ρ g p a hs ha hρ
  have hp' := eq_sum_filter_pos_smul_of_isCoordinates ha
  obtain ⟨ha0, haB, hT, -⟩ := ha
  constructor
  · rintro ⟨β, hβ, hpβ⟩ v hv
    have hvB : v ∈ B := by
      by_contra h
      have := haB v h
      linarith
    have hvS : v ∈ B.filter (fun v => 0 < a v) := Finset.mem_filter.mpr ⟨hvB, hv⟩
    by_contra hvρ
    have := (eq_of_sum_smul_eq_of_isTight hs hT hρ ha0 hβ (hp'.symm.trans hpβ)).1 v hvS hvρ
    linarith
  · intro hsub
    exact finiteCone_subset_finiteCone_of_subset (fun v hv => hsub v (Finset.mem_filter.mp hv).2) ⟨a, ha0, hp'⟩

theorem coordinateSumLeContactForm : CoordinateSumLeContactForm := by
  intro r B C g p a m hs ha hC
  have ha' := ha
  obtain ⟨ha0, haB, -, hp⟩ := ha
  obtain ⟨hm, hCm⟩ := hC
  have hmp : m p = ∑ v ∈ B, a v * m v := by
    rw [hp, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
  have hd : m p - ∑ v ∈ B, a v * g v = ∑ v ∈ B, a v * (m v - g v) := by
    rw [hmp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hnn : ∀ v ∈ B, 0 ≤ a v * (m v - g v) := fun v hv =>
    mul_nonneg (ha0 v) (sub_nonneg.mpr (hm v hv))
  have hsn := Finset.sum_nonneg hnn
  refine ⟨by linarith, ?_⟩
  have hCt : IsTight B g C :=
    ⟨fun v hv => ((hCm v).mp hv).1, m, hm, fun v hv => ((hCm v).mp hv).2⟩
  rw [memConeIffSupportSubset r B C g p a hs ha' hCt]
  constructor
  · intro heq v hv
    have hvB : v ∈ B := by
      by_contra h
      have := haB v h
      linarith
    have h0 : ∑ v ∈ B, a v * (m v - g v) = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 v hvB
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact (hCm v).mpr ⟨hvB, by linarith⟩
  · intro hsub
    have h0 : ∑ v ∈ B, a v * (m v - g v) = 0 := Finset.sum_eq_zero fun v _ => by
      rcases (ha0 v).lt_or_eq with h | h
      · rw [((hCm v).mp (hsub v h)).2, sub_self, mul_zero]
      · rw [← h, zero_mul]
    linarith

theorem existsUniqueCoordinates_of_existsFullContactSetMemCone (h22 : ExistsFullContactSetMemCone) : ExistsUniqueCoordinates := by
  intro r B g p hB hs hp
  obtain ⟨C, ⟨⟨m, hm, hCm⟩, -⟩, hpC⟩ := h22 r B g p hB hp
  obtain ⟨α, hα, hpα⟩ := hpC
  have hCB : C ⊆ B := fun v hv => ((hCm v).mp hv).1
  have hCt : IsTight B g C :=
    ⟨hCB, m, hm, fun v hv => ((hCm v).mp hv).2⟩
  have hex : IsCoordinates B g p (fun v => if v ∈ C then α v else 0) := by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
    · show 0 ≤ (if v ∈ C then α v else 0)
      split_ifs
      · exact hα v
      · exact le_refl 0
    · show (if v ∈ C then α v else 0) = 0
      rw [if_neg (fun h => hv (hCB h))]
    · refine isTight_of_subset hCt fun v hv => ?_
      have h : 0 < (if v ∈ C then α v else 0) := (Finset.mem_filter.mp hv).2
      by_contra hvC
      have h' : (if v ∈ C then α v else 0) = 0 := if_neg hvC
      rw [h'] at h
      exact lt_irrefl 0 h
    · rw [sum_ite_mem_smul_eq_sum hCB α]; exact hpα
  exact ⟨_, hex, fun b hb => isCoordinates_unique_of_isSimplicial hs hb hex⟩

end Desingularization.SemistableReduction.RationalConeComplexes
