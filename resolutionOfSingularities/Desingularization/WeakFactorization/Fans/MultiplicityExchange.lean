import Desingularization.WeakFactorization.Fans.ClosureBasis
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem multiplicity_exchange_of_relation {γ : Finset (Fin (m + 1) → ℤ)} {x y : Fin (m + 1) → ℤ} {q : ℚ} {c : (Fin (m + 1) → ℤ) → ℚ}
    (hγ : ProjectionIndependent γ) (hx : x ∈ γ) (hq : q ≠ 0)
    (hrel : q • toRatVec (primitivePart (projInt y)) = ∑ z ∈ γ, c z • toRatVec (primitivePart (projInt z))) (hcx : c x ≠ 0)
    (hγ' : ProjectionIndependent (insert y (γ.erase x))) (hK : saturation (projImage (insert y (γ.erase x))) = saturation (projImage γ)) :
    (projectionMultiplicity (insert y (γ.erase x)) : ℚ) * |q| = |c x| * projectionMultiplicity γ := by
  classical
  let e : γ → Fin m → ℤ := fun u => primitivePart (projInt (u : Fin (m + 1) → ℤ))
  let x₀ : γ := ⟨x, hx⟩
  have heQ : LinearIndependent ℚ (fun i => toRatVec (e i)) := hγ.linearIndependent_primitivePart
  have he : LinearIndependent ℤ e := linearIndependent_int_of_rat e heQ
  have hrelι : toRatVec (primitivePart (projInt y)) = ∑ i : γ, (c (i : Fin (m + 1) → ℤ) / q) • toRatVec (e i) := by
    have h1 : ∑ z ∈ γ, c z • toRatVec (primitivePart (projInt z)) = ∑ i : γ, c i • toRatVec (e i) :=
      (Finset.sum_coe_sort γ (fun z => c z • toRatVec (primitivePart (projInt z)))).symm
    have h2 : toRatVec (primitivePart (projInt y)) = q⁻¹ • (q • toRatVec (primitivePart (projInt y))) := by
      rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
    rw [h2, hrel, h1, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, div_eq_inv_mul]
  obtain ⟨N, hN, hNa⟩ := exists_clear_denominators_family (fun i : γ => c i / q)
  choose n hn using hNa
  have hkey : ∑ i, n i • e i = (N : ℤ) • primitivePart (projInt y) := by
    apply toRatVec_injective
    rw [toRatVec_sum, toRatVec_zsmul, hrelι, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [toRatVec_zsmul, ← hn i, smul_smul]
    push_cast
    rfl
  let F' : γ → Fin m → ℤ := Function.update e x₀ (∑ i, n i • e i)
  let e' : γ → Fin m → ℤ := Function.update e x₀ (primitivePart (projInt y))
  have hrange : Set.range e = (projImage γ : Set (Fin m → ℤ)) := by
    ext v
    simp [e, projImage]
  have hrange' : Set.range e' = (projImage (insert y (γ.erase x)) : Set (Fin m → ℤ)) := by
    ext v
    simp only [Set.mem_range, projImage, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = x₀
      · subst h
        exact ⟨y, Or.inl rfl, by simp [e']⟩
      · refine ⟨i, Or.inr ⟨fun h' => h (Subtype.ext h'), i.2⟩, ?_⟩
        simp [e', Function.update_of_ne h, e]
    · rintro ⟨w, hw, rfl⟩
      rcases hw with rfl | ⟨hwx, hwγ⟩
      · exact ⟨x₀, by simp [e']⟩
      · have hne : (⟨w, hwγ⟩ : γ) ≠ x₀ := fun h' => hwx (congrArg Subtype.val h')
        exact ⟨⟨w, hwγ⟩, by simp [e', Function.update_of_ne hne, e]⟩
  have hcq : c x / q ≠ 0 := div_ne_zero hcx hq
  have heQ' : LinearIndependent ℚ (fun i => toRatVec (e' i)) := by
    have hfun : (fun i => toRatVec (e' i)) =
        Function.update (fun i => toRatVec (e i)) x₀ (∑ j : γ, (c (j : Fin (m + 1) → ℤ) / q) • toRatVec (e j)) := by
      funext i
      by_cases h : i = x₀
      · subst h
        simp [e', hrelι]
      · simp [e', Function.update_of_ne h]
    rw [hfun]
    exact linearIndependent_update_sum _ heQ x₀ (fun j : γ => c (j : Fin (m + 1) → ℤ) / q) hcq
  have he' : LinearIndependent ℤ e' := linearIndependent_int_of_rat e' heQ'
  have hnx : ((n x₀ : ℤ) : ℚ) = (N : ℚ) * (c x / q) := (hn x₀).symm
  have hnx0 : ((n x₀ : ℤ) : ℚ) ≠ 0 := by
    rw [hnx]
    exact mul_ne_zero (by exact_mod_cast hN.ne') hcq
  have hF'Q : LinearIndependent ℚ (fun i => toRatVec (F' i)) := by
    have hfun : (fun i => toRatVec (F' i)) =
        Function.update (fun i => toRatVec (e i)) x₀ (∑ j, ((n j : ℤ) : ℚ) • toRatVec (e j)) := by
      funext i
      by_cases h : i = x₀
      · subst h
        simp only [F', Function.update_self, toRatVec_sum, toRatVec_zsmul]
      · simp [F', Function.update_of_ne h]
    rw [hfun]
    exact linearIndependent_update_sum _ heQ x₀ (fun j => ((n j : ℤ) : ℚ)) hnx0
  have hF' : LinearIndependent ℤ F' := linearIndependent_int_of_rat F' hF'Q
  set L := AddSubgroup.closure (Set.range e) with hLdef
  set L' := AddSubgroup.closure (Set.range e') with hL'def
  set M := AddSubgroup.closure (Set.range F') with hMdef
  set S := saturation (projImage γ) with hSdef
  have hLS : L ≤ S := by
    rw [hLdef, hrange]
    exact closure_le_saturation γ
  have hL'S : L' ≤ S := by
    rw [hL'def, hrange', ← hK]
    exact closure_le_saturation _
  have hML : M ≤ L := by
    rw [hMdef, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : i = x₀
    · subst h
      simp only [F', Function.update_self]
      exact AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) _)
    · simp only [F', Function.update_of_ne h]
      exact AddSubgroup.subset_closure (Set.mem_range_self i)
  have hML' : M ≤ L' := by
    rw [hMdef, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : i = x₀
    · subst h
      simp only [F', Function.update_self]
      rw [hkey]
      have hy' : primitivePart (projInt y) ∈ L' := by
        have hmem := Set.mem_range_self (f := e') x₀
        simp only [e', Function.update_self] at hmem
        exact AddSubgroup.subset_closure hmem
      exact AddSubgroup.zsmul_mem _ hy' _
    · have : F' i = e' i := by simp [F', e', Function.update_of_ne h]
      rw [this]
      exact AddSubgroup.subset_closure (Set.mem_range_self i)
  let bL := closureBasis e he
  let bL' := closureBasis e' he'
  let bM := closureBasis F' hF'
  have hidx1 : M.relIndex L = (n x₀).natAbs := by
    have hG : ∀ i, ((Function.update bL x₀ (∑ j, n j • bL j) i : L.toIntSubmodule) : Fin m → ℤ) = bM i := by
      intro i
      rw [closureBasis_apply]
      by_cases h : i = x₀
      · subst h
        simp only [Function.update_self, F']
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Submodule.coe_smul_of_tower, closureBasis_apply]
      · rw [Function.update_of_ne h, closureBasis_apply]
        simp [F', Function.update_of_ne h]
    rw [relIndex_eq_natAbs_det M L hML bM bL _ hG, basis_det_update_sum]
  have hidx2 : M.relIndex L' = N := by
    have hG : ∀ i, ((Function.update bL' x₀ ((N : ℤ) • bL' x₀) i : L'.toIntSubmodule) : Fin m → ℤ) = bM i := by
      intro i
      rw [closureBasis_apply]
      by_cases h : i = x₀
      · subst h
        simp only [Function.update_self, F']
        rw [Submodule.coe_smul_of_tower, closureBasis_apply, hkey]
        simp [e']
      · rw [Function.update_of_ne h, closureBasis_apply]
        simp [F', e', Function.update_of_ne h]
    rw [relIndex_eq_natAbs_det M L' hML' bM bL' _ hG, basis_det_update_smul]
    simp
  have hmγ : projectionMultiplicity γ = L.relIndex S := by
    unfold projectionMultiplicity
    rw [if_pos hγ, hLdef, hrange]
  have hmγ' : projectionMultiplicity (insert y (γ.erase x)) = L'.relIndex S := by
    unfold projectionMultiplicity
    rw [if_pos hγ', hL'def, hrange', hSdef, hK]
  have hnat : (n x₀).natAbs * projectionMultiplicity γ = N * projectionMultiplicity (insert y (γ.erase x)) := by
    rw [hmγ, hmγ', ← hidx1, ← hidx2, AddSubgroup.relIndex_mul_relIndex M L S hML hLS,
      AddSubgroup.relIndex_mul_relIndex M L' S hML' hL'S]
  have hQ : (((n x₀).natAbs : ℕ) : ℚ) * projectionMultiplicity γ = (N : ℚ) * projectionMultiplicity (insert y (γ.erase x)) := by
    exact_mod_cast hnat
  have habs : (((n x₀).natAbs : ℕ) : ℚ) = (N : ℚ) * (|c x| / |q|) := by
    rw [Nat.cast_natAbs, Int.cast_abs, hnx, abs_mul, abs_div, abs_of_pos (by exact_mod_cast hN : (0 : ℚ) < N)]
  rw [habs] at hQ
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hqa : |q| ≠ 0 := abs_ne_zero.2 hq
  have hfin : (N : ℚ) * ((projectionMultiplicity (insert y (γ.erase x)) : ℚ) * |q|) =
      (N : ℚ) * (|c x| * (projectionMultiplicity γ : ℚ)) := by
    calc (N : ℚ) * ((projectionMultiplicity (insert y (γ.erase x)) : ℚ) * |q|)
        = ((N : ℚ) * (projectionMultiplicity (insert y (γ.erase x)) : ℚ)) * |q| := by ring
      _ = ((N : ℚ) * (|c x| / |q|) * (projectionMultiplicity γ : ℚ)) * |q| := by rw [hQ]
      _ = (N : ℚ) * (|c x| * (projectionMultiplicity γ : ℚ)) * (|q| / |q|) := by ring
      _ = (N : ℚ) * (|c x| * (projectionMultiplicity γ : ℚ)) := by rw [div_self hqa, mul_one]
  exact mul_left_cancel₀ hNq hfin

private theorem mem_span_gen {σ : Finset (Fin (m + 1) → ℤ)} {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) :
    toRatVec (primitivePart (projInt u)) ∈ Submodule.span ℚ (toRatVec '' (projImage σ : Set (Fin m → ℤ))) :=
  Submodule.subset_span ⟨primitivePart (projInt u), by
    simp only [projImage, Finset.coe_image]
    exact Set.mem_image_of_mem _ hu, rfl⟩

theorem multiplicity_exchange_formula : MultiplicityExchangeFormula := by
  classical
  intro m γ x y q c hγ hx hy hq hrel
  have hyE : y ∉ γ.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  have hsplit : ∑ z ∈ γ, c z • toRatVec (primitivePart (projInt z)) =
      c x • toRatVec (primitivePart (projInt x)) + ∑ z ∈ γ.erase x, c z • toRatVec (primitivePart (projInt z)) :=
    (Finset.add_sum_erase γ _ hx).symm
  by_cases hcx : c x = 0
  · have hnot : ¬ ProjectionIndependent (insert y (γ.erase x)) := by
      intro hind
      have hsum : ∑ u ∈ insert y (γ.erase x), (if u = y then q else - c u) • toRatVec (primitivePart (projInt u)) = 0 := by
        rw [Finset.sum_insert hyE, if_pos rfl]
        have : ∑ u ∈ γ.erase x, (if u = y then q else - c u) • toRatVec (primitivePart (projInt u)) =
            - ∑ u ∈ γ.erase x, c u • toRatVec (primitivePart (projInt u)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun u hu => ?_)
          have : u ≠ y := fun h => hyE (h ▸ hu)
          rw [if_neg this, neg_smul]
        rw [this, hrel, hsplit, hcx, zero_smul, zero_add, add_neg_cancel]
      have := hind.coeff_eq_zero hsum y (Finset.mem_insert_self _ _)
      rw [if_pos rfl] at this
      exact hq this
    have h0 : projectionMultiplicity (insert y (γ.erase x)) = 0 := by
      unfold projectionMultiplicity
      rw [if_neg hnot]
    rw [h0, hcx]
    simp
  · have hpy : projInt y ≠ 0 := by
      intro h0
      have hz : toRatVec (primitivePart (projInt y)) = 0 := by
        rw [h0]
        funext i
        simp [primitivePart, toRatVec]
      rw [hz, smul_zero] at hrel
      have := hγ.coeff_eq_zero hrel.symm x hx
      exact hcx this
    have hγ' : ProjectionIndependent (insert y (γ.erase x)) := by
      refine projectionIndependent_of_primitivePart ?_ ?_
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hpy
        · exact hγ.projInt_ne_zero (Finset.mem_of_mem_erase hu)
      · intro d hd
        rw [Finset.sum_insert hyE] at hd
        set f : (Fin (m + 1) → ℤ) → ℚ := fun z => d y * (c z / q) + (if z = x then 0 else d z) with hf
        have hfs : ∑ z ∈ γ, f z • toRatVec (primitivePart (projInt z)) = 0 := by
          simp only [hf, add_smul, Finset.sum_add_distrib]
          have hA : ∑ z ∈ γ, (d y * (c z / q)) • toRatVec (primitivePart (projInt z)) =
              d y • toRatVec (primitivePart (projInt y)) := by
            have : ∀ z, (d y * (c z / q)) • toRatVec (primitivePart (projInt z)) =
                (d y / q) • (c z • toRatVec (primitivePart (projInt z))) := by
              intro z
              rw [smul_smul]
              congr 1
              ring
            simp only [this]
            rw [← Finset.smul_sum, ← hrel, smul_smul]
            congr 1
            field_simp
          have hB : ∑ z ∈ γ, (if z = x then (0 : ℚ) else d z) • toRatVec (primitivePart (projInt z)) =
              ∑ z ∈ γ.erase x, d z • toRatVec (primitivePart (projInt z)) := by
            rw [← Finset.add_sum_erase γ _ hx, if_pos rfl, zero_smul, zero_add]
            refine Finset.sum_congr rfl (fun z hz => ?_)
            rw [if_neg (Finset.ne_of_mem_erase hz)]
          rw [hA, hB, hd]
        have hfx := hγ.coeff_eq_zero hfs x hx
        simp only [hf, ↓reduceIte, add_zero] at hfx
        have hdy : d y = 0 := by
          rcases mul_eq_zero.1 hfx with h | h
          · exact h
          · exact absurd h (div_ne_zero hcx hq)
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hdy
        · have hfu := hγ.coeff_eq_zero hfs u (Finset.mem_of_mem_erase hu)
          simp only [hf, hdy, zero_mul, zero_add, if_neg (Finset.ne_of_mem_erase hu)] at hfu
          exact hfu
    have hK : saturation (projImage (insert y (γ.erase x))) = saturation (projImage γ) := by
      unfold saturation
      congr 2
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        simp only [projImage, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        rcases Finset.mem_insert.1 hu with rfl | hu
        · have : toRatVec (primitivePart (projInt u)) = q⁻¹ • ∑ z ∈ γ, c z • toRatVec (primitivePart (projInt z)) := by
            rw [← hrel, smul_smul, inv_mul_cancel₀ hq, one_smul]
          rw [this]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun z hz => Submodule.smul_mem _ _ ?_))
          exact mem_span_gen hz
        · exact mem_span_gen (Finset.mem_of_mem_erase hu)
      · rw [Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        simp only [projImage, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        by_cases hux : u = x
        · subst hux
          have : toRatVec (primitivePart (projInt u)) = (c u)⁻¹ • (q • toRatVec (primitivePart (projInt y)) -
              ∑ z ∈ γ.erase u, c z • toRatVec (primitivePart (projInt z))) := by
            rw [hrel, hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcx, one_smul]
          rw [this]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
            (Submodule.sum_mem _ (fun z hz => Submodule.smul_mem _ _ ?_)))
          · exact mem_span_gen (Finset.mem_insert_self _ _)
          · exact mem_span_gen (Finset.mem_insert_of_mem hz)
        · exact mem_span_gen (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hux, hu⟩))
    exact multiplicity_exchange_of_relation hγ hx hq hrel hcx hγ' hK

end Desingularization.WeakFactorization.Fans
