import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RelativeIndex

namespace Desingularization.SemistableReduction.RationalConeComplexes

open AddSubgroup

theorem indexDecreaseOfBoxPoint : IndexDecreaseOfBoxPoint := by
  classical
  intro r ρ Nn θ b μ hρ hHN _hsp hfin hθ hb hθb hμ hμN
  set H := intSpan ρ with hH
  set E := intSpan (ρ.erase b) with hE
  set L := intSpan (insert μ (ρ.erase b)) with hL
  obtain ⟨f, hfb, hfa⟩ := exists_dualForm_of_isLinearIndep ρ hρ b hb
  have hθb0 : θ b ≠ 0 := ne_of_gt hθb
  have hfμ : f μ = θ b := by
    rw [hμ, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp [hfb]
    · intro a ha hab; simp [hfa a ha hab]
    · intro h; exact absurd hb h
  set g : RatVec r →ₗ[ℚ] ℚ := (θ b)⁻¹ • f with hg
  have hgμ : g μ = 1 := by simp [hg, hfμ, hθb0]
  have hfg : ∀ x, f x = θ b * g x := by intro x; simp [hg, hθb0]
  have hfa' : ∀ a ∈ (↑(ρ.erase b) : Set (RatVec r)), f a = 0 := by
    intro a ha; rw [Finset.mem_coe, Finset.mem_erase] at ha; exact hfa a ha.2 ha.1
  have hga : ∀ a ∈ (↑(ρ.erase b) : Set (RatVec r)), g a = 0 := by
    intro a ha; simp [hg, hfa' a ha]
  have hfE : ∀ e ∈ E, f e = 0 := eq_zero_of_mem_closure_of_forall_eq_zero _ f hfa'
  have hgE : ∀ e ∈ E, g e = 0 := eq_zero_of_mem_closure_of_forall_eq_zero _ g hga
  have hEH : E ≤ H := closure_mono (by simp [Finset.coe_erase])
  have hEL : E ≤ L := closure_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
  have hμL : μ ∈ L := subset_closure (by simp)
  have DH : ∀ x ∈ H, ∃ k : ℤ, f x = k ∧ x - k • b ∈ E := by
    refine exists_int_eq_and_sub_zsmul_mem_of_mem_closure _ E b f hfb hfE ?_
    intro a ha
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (subset_closure (by simp [hab, Finset.mem_coe.mp ha]))
  have DL : ∀ x ∈ L, ∃ t : ℤ, g x = t ∧ x - t • μ ∈ E := by
    refine exists_int_eq_and_sub_zsmul_mem_of_mem_closure _ E μ g hgμ hgE ?_
    intro a ha
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (subset_closure h)
  set o := addOrderOf (μ : RatVec r ⧸ H) with ho
  have hoH : o • μ ∈ H := by
    have h1 : ((o • μ : RatVec r) : RatVec r ⧸ H) = 0 := by
      rw [QuotientAddGroup.mk_nsmul]; exact addOrderOf_nsmul_eq_zero _
    exact (QuotientAddGroup.eq_zero_iff _).mp h1
  have hodvd : ∀ t : ℤ, t • μ ∈ H → (o : ℤ) ∣ t := by
    intro t ht
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    rw [← QuotientAddGroup.mk_zsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr ht
  have hopos : 0 < o := by
    have h1 := (H.addSubgroupOf Nn).nsmul_index_mem (⟨μ, hμN⟩ : Nn)
    rw [mem_addSubgroupOf] at h1
    have h2 : ((H.relIndex Nn • μ : RatVec r) : RatVec r ⧸ H) = 0 := by
      have h3 : ((H.addSubgroupOf Nn).index • (⟨μ, hμN⟩ : Nn) : RatVec r) = H.relIndex Nn • μ := by
        simp [AddSubgroup.relIndex]
      rw [← h3]; exact (QuotientAddGroup.eq_zero_iff _).mpr h1
    rw [QuotientAddGroup.mk_nsmul] at h2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero h2) (Nat.pos_of_ne_zero hfin)
  have hopos' : (0 : ℚ) < o := by exact_mod_cast hopos
  obtain ⟨k, hk, -⟩ := DH _ hoH
  have hkθ : (k : ℚ) = o * θ b := by rw [← hk, map_nsmul, hfμ, nsmul_eq_mul]
  have hk0 : 0 < k := by
    have h1 : (0 : ℚ) < k := by rw [hkθ]; exact mul_pos hopos' hθb
    exact_mod_cast h1
  have hko : k < o := by
    have h1 : (k : ℚ) < o := by rw [hkθ]; exact mul_lt_of_lt_one_right hopos' (hθ b).2
    exact_mod_cast h1
  have hb_mem : b ∈ H := subset_closure (Finset.mem_coe.mpr hb)
  have hKH : (H ⊓ L).relIndex H = k.natAbs := by
    rw [relIndex_eq_relIndex_map f.toAddMonoidHom (H ⊓ L) H inf_le_left ?_]
    · have m1 : H.map f.toAddMonoidHom = zmultiples 1 := by
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨j, hj, -⟩ := DH x hx
          exact mem_zmultiples_iff.mpr ⟨j, by simp [hj]⟩
        · exact zmultiples_le_of_mem ⟨b, hb_mem, by simp [hfb]⟩
      have m2 : (H ⊓ L).map f.toAddMonoidHom = zmultiples (k : ℚ) := by
        apply le_antisymm
        · rintro _ ⟨x, ⟨hxH, hxL⟩, rfl⟩
          obtain ⟨t, ht, htE⟩ := DL x hxL
          have htμ : t • μ ∈ H := by
            have h1 := H.sub_mem hxH (hEH htE)
            rwa [sub_sub_cancel] at h1
          obtain ⟨j, rfl⟩ := hodvd t htμ
          refine mem_zmultiples_iff.mpr ⟨j, ?_⟩
          simp only [LinearMap.toAddMonoidHom_coe]
          rw [zsmul_eq_mul, hfg x, ht, hkθ]; push_cast; ring
        · exact zmultiples_le_of_mem ⟨o • μ, ⟨hoH, L.nsmul_mem hμL o⟩, by simp only [LinearMap.toAddMonoidHom_coe]; exact hk⟩
      rw [m1, m2, relIndex_zmultiples_intCast]
    · intro y hy hy0
      obtain ⟨j, hj, hjE⟩ := DH y hy
      have hj0 : (j : ℚ) = 0 := by rw [← hj]; exact hy0
      have hj0' : j = 0 := by exact_mod_cast hj0
      rw [hj0', zero_smul, sub_zero] at hjE
      exact ⟨hy, hEL hjE⟩
  have hKL : (H ⊓ L).relIndex L = o := by
    rw [relIndex_eq_relIndex_map g.toAddMonoidHom (H ⊓ L) L inf_le_right ?_]
    · have m3 : L.map g.toAddMonoidHom = zmultiples 1 := by
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨j, hj, -⟩ := DL x hx
          exact mem_zmultiples_iff.mpr ⟨j, by simp [hj]⟩
        · exact zmultiples_le_of_mem ⟨μ, hμL, by simp [hgμ]⟩
      have m4 : (H ⊓ L).map g.toAddMonoidHom = zmultiples (((o : ℤ) : ℚ)) := by
        apply le_antisymm
        · rintro _ ⟨x, ⟨hxH, hxL⟩, rfl⟩
          obtain ⟨t, ht, htE⟩ := DL x hxL
          have htμ : t • μ ∈ H := by
            have h1 := H.sub_mem hxH (hEH htE)
            rwa [sub_sub_cancel] at h1
          obtain ⟨j, rfl⟩ := hodvd t htμ
          refine mem_zmultiples_iff.mpr ⟨j, ?_⟩
          simp only [LinearMap.toAddMonoidHom_coe]
          rw [zsmul_eq_mul, ht]; push_cast; ring
        · exact zmultiples_le_of_mem ⟨o • μ, ⟨hoH, L.nsmul_mem hμL o⟩, by
          rw [LinearMap.toAddMonoidHom_coe, map_nsmul, hgμ, nsmul_eq_mul, mul_one, Int.cast_natCast]⟩
      rw [m3, m4, relIndex_zmultiples_intCast]; simp
    · intro y hy hy0
      obtain ⟨j, hj, hjE⟩ := DL y hy
      have hj0 : (j : ℚ) = 0 := by rw [← hj]; exact hy0
      have hj0' : j = 0 := by exact_mod_cast hj0
      rw [hj0', zero_smul, sub_zero] at hjE
      exact ⟨hEH hjE, hy⟩
  have hLN : L ≤ Nn := by
    apply (closure_le _).mpr
    intro a ha
    rw [Finset.coe_insert, Set.mem_insert_iff] at ha
    rcases ha with h | h
    · rw [h]; exact hμN
    · exact hHN (subset_closure (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp h))))
  have e1 := relIndex_mul_relIndex (H ⊓ L) H Nn inf_le_left hHN
  have e2 := relIndex_mul_relIndex (H ⊓ L) L Nn inf_le_right hLN
  rw [hKH] at e1
  rw [hKL] at e2
  have hn : k.natAbs < o := by omega
  have hn0 : 0 < k.natAbs := by omega
  have key : k.natAbs * H.relIndex Nn = o * L.relIndex Nn := e1.trans e2.symm
  have hι := Nat.pos_of_ne_zero hfin
  have hlt : L.relIndex Nn < H.relIndex Nn := by
    by_contra hc
    push Not at hc
    nlinarith
  have hne : L.relIndex Nn ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    have := Nat.mul_pos hn0 hι
    omega
  have hμnot : μ ∉ ρ.erase b := by
    intro h
    have h1 := hga μ (Finset.mem_coe.mpr h)
    rw [hgμ] at h1; exact one_ne_zero h1
  have hind : IsLinearIndep (insert μ (ρ.erase b)) := by
    unfold IsLinearIndep
    rw [Finset.coe_insert]
    apply LinearIndepOn.insert ((show LinearIndepOn ℚ id (ρ : Set (RatVec r)) from hρ).mono
      (Finset.coe_subset.mpr (Finset.erase_subset b ρ)))
    simp only [id, Set.image_id']
    intro hm
    have hle : Submodule.span ℚ (↑(ρ.erase b) : Set (RatVec r)) ≤ LinearMap.ker g :=
      Submodule.span_le.mpr (fun a ha => hga a ha)
    have h1 := LinearMap.mem_ker.mp (hle hm)
    rw [hgμ] at h1; exact one_ne_zero h1
  have hspan : ratSpan (insert μ (ρ.erase b)) = ratSpan ρ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro a ha
      rw [Finset.coe_insert, Set.mem_insert_iff] at ha
      rcases ha with h | h
      · rw [h, hμ]
        exact Submodule.sum_mem _ (fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hc)))
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp h)))
    · apply Submodule.span_le.mpr
      intro a ha
      have ha' : a ∈ ρ := Finset.mem_coe.mp ha
      by_cases hab : a = b
      · rw [hab]
        have hsplit := Finset.add_sum_erase ρ (fun c => θ c • c) hb
        have hb' : b = (θ b)⁻¹ • (μ - ∑ c ∈ ρ.erase b, θ c • c) := by
          rw [hμ, ← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hθb0, one_smul]
        have hmem : (θ b)⁻¹ • (μ - ∑ c ∈ ρ.erase b, θ c • c) ∈ ratSpan (insert μ (ρ.erase b)) := by
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
            (Submodule.sum_mem _ (fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span ?_))))
          rw [Finset.coe_insert]; exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hc)
        rw [← hb'] at hmem
        exact hmem
      · exact Submodule.subset_span (by
          rw [Finset.coe_insert]
          exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab, ha'⟩)))
  exact ⟨hμnot, hind, hspan, hne, hlt⟩

end Desingularization.SemistableReduction.RationalConeComplexes
