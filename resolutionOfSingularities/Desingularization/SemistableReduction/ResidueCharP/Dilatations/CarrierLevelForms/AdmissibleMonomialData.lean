import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitClassGroup
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PrimitiveBasisExtension
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointedMonoidPositiveHom
open scoped NNReal
universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_monomialsAtPoint_iff (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) (hpi : L.uniformizerForm ∈ ξ) (x : L.FormField) :
    x ∈ monomialsAtPoint L ξ ↔ x ∈ ξ ∧ x ≠ 0 ∧ ∃ N : ℕ, ∃ c ∈ ξ, L.uniformizerForm ^ N = c * x := by
  constructor
  · rintro ⟨hx, hx0, hrad⟩
    obtain ⟨-, N, hN⟩ := hrad (show L.uniformizerForm ∈ L.uniformizerIdeal ξ from Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hN
    exact ⟨hx, hx0, N, c, c.2, by rw [← hc]; rfl⟩
  · rintro ⟨hx, hx0, N, c, hc, hN⟩
    refine ⟨hx, hx0, fun f hf => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨ξ.mul_mem a.2 hpi, N, Submodule.mem_span_singleton.2 ⟨a ^ N * ⟨c, hc⟩, ?_⟩⟩
    show ((a : L.FormField) ^ N * c) * x = ((a : L.FormField) * L.uniformizerForm) ^ N
    rw [mul_pow, hN]; ring

theorem exists_monomialData_isAdmissible (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField)
    (hN : ∀ x : L.FormField, IsIntegral ξ x → x ∈ ξ) (hv : L.uniformizerForm ∈ nonunitsIn ξ) (hpi0 : L.uniformizerForm ≠ 0)
    (hprim : ∀ k : ℕ, 2 ≤ k → ∀ f u : L.FormField, IsUnitIn ξ u → f ^ k = u * L.uniformizerForm → False)
    (S0 : Finset L.FormFieldˣ) (hS0 : ∀ s ∈ S0, (s : L.FormField) ∈ monomialsAtPoint L ξ)
    (hgen : ∀ x : L.FormFieldˣ, (x : L.FormField) ∈ monomialsAtPoint L ξ → unitClass ξ x ∈ AddSubmonoid.closure
        (insert (unitClass ξ (Units.mk0 L.uniformizerForm hpi0)) (unitClass ξ '' (S0 : Set L.FormFieldˣ)))) :
    ∃ D : MonomialData L, D.IsAdmissible ξ := by
  classical
  set πu : L.FormFieldˣ := Units.mk0 L.uniformizerForm hpi0 with hπu
  set p : unitsQuotient ξ := unitClass ξ πu with hp
  set S0c : Finset (unitsQuotient ξ) := insert p (S0.image (unitClass ξ)) with hS0cdef
  have hmi := mem_monomialsAtPoint_iff L ξ hv.1
  have hSet : ((S0c : Finset (unitsQuotient ξ)) : Set (unitsQuotient ξ)) = insert p (unitClass ξ '' (S0 : Set L.FormFieldˣ)) := by
    simp [S0c]
  replace hgen : ∀ x : L.FormFieldˣ, (x : L.FormField) ∈ monomialsAtPoint L ξ → unitClass ξ x ∈ AddSubmonoid.closure (S0c : Set (unitsQuotient ξ)) := by
    rw [hSet]; exact hgen
  have hMcAdd : ∀ a b : L.FormField, a ∈ monomialsAtPoint L ξ → b ∈ monomialsAtPoint L ξ → a * b ∈ monomialsAtPoint L ξ := fun a b ha hb => by
    obtain ⟨ha1, ha0, Na, ca, hca, hNa⟩ := (hmi a).1 ha
    obtain ⟨hb1, hb0, Nb, cb, hcb, hNb⟩ := (hmi b).1 hb
    exact (hmi _).2 ⟨ξ.mul_mem ha1 hb1, mul_ne_zero ha0 hb0, Na + Nb, ca * cb, ξ.mul_mem hca hcb, by rw [pow_add, hNa, hNb]; ring⟩
  have h1mono : (1 : L.FormField) ∈ monomialsAtPoint L ξ := (hmi 1).2 ⟨ξ.one_mem, one_ne_zero, 0, 1, ξ.one_mem, by simp⟩
  let Mc : AddSubmonoid (unitsQuotient ξ) :=
    { carrier := {v | ∃ y : L.FormFieldˣ, (y : L.FormField) ∈ monomialsAtPoint L ξ ∧ unitClass ξ y = v}
      add_mem' := by
        rintro _ _ ⟨y1, hy1, rfl⟩ ⟨y2, hy2, rfl⟩
        exact ⟨y1 * y2, by rw [Units.val_mul]; exact hMcAdd _ _ hy1 hy2, unitClass_mul ξ y1 y2⟩
      zero_mem' := ⟨1, by rw [Units.val_one]; exact h1mono, unitClass_one ξ⟩ }
  have hS0c : ∀ v ∈ S0c, v ∈ Mc := by
    intro v hv'
    rcases Finset.mem_insert.1 hv' with rfl | hv'
    · exact ⟨πu, (hmi _).2 ⟨hv.1, hpi0, 1, 1, ξ.one_mem, by simp [πu]⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv'
      exact ⟨s, hS0 s hs, rfl⟩
  let M : AddSubgroup (unitsQuotient ξ) := AddSubgroup.closure (S0c : Set (unitsQuotient ξ))
  have hMfg : (AddSubgroup.toIntSubmodule M).FG := by
    rw [AddSubgroup.toIntSubmodule_closure]; exact ⟨S0c, rfl⟩
  have hpM : p ∈ M := AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hclM : ∀ v ∈ AddSubmonoid.closure (S0c : Set (unitsQuotient ξ)), v ∈ M := fun v hv' =>
    (AddSubmonoid.closure_le (S := M.toAddSubmonoid)).2 (fun w hw => AddSubgroup.subset_closure hw) hv'
  have hprimV : ∀ (k : ℤ) (y : unitsQuotient ξ), k • y = p → k = 1 ∨ k = -1 := by
    intro k y hk
    obtain ⟨x, rfl⟩ := unitClass_surjective ξ y
    rw [← unitClass_zpow, unitClass_eq_iff, Units.val_zpow_eq_zpow_val] at hk
    have hpic : ((πu : L.FormFieldˣ) : L.FormField) = L.uniformizerForm := rfl
    rw [hpic] at hk
    by_contra hne
    push Not at hne
    rcases lt_trichotomy k 0 with hlt | h0 | hgt
    · refine hprim (-k).toNat (by omega) ((x : L.FormField)⁻¹) _ hk ?_
      rw [div_mul_cancel₀ _ hpi0, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    · subst h0
      rw [zpow_zero, one_div] at hk
      exact hv.2 (by simpa using isUnitIn_inv ξ hk)
    · refine hprim k.toNat (by omega) (x : L.FormField) _ hk ?_
      rw [div_mul_cancel₀ _ hpi0, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  obtain ⟨r', xs, hxM, hinj, hsurj⟩ := exists_basis_extending_primitive (unitClass_eq_zero_of_zsmul_eq_zero ξ hN) M hMfg p hpM hprimV
  choose g0u hg0u using fun i => unitClass_surjective ξ (xs i)
  let Ψ : ℤ × (Fin r' → ℤ) →+ unitsQuotient ξ :=
    { toFun := fun q => q.1 • p + ∑ i, q.2 i • xs i
      map_zero' := by simp
      map_add' := fun q q' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel }
  have hΨ : ∀ q, Ψ q = q.1 • p + ∑ i, q.2 i • xs i := fun q => rfl
  have hΨinj : ∀ q q', Ψ q = Ψ q' → q = q' := fun q q' h =>
    sub_eq_zero.1 (hinj _ (by rw [← hΨ, map_sub, h, sub_self]))
  have hΨM : ∀ q, Ψ q ∈ M := fun q => by
    rw [hΨ]
    exact M.add_mem (M.zsmul_mem hpM _) (M.sum_mem fun i _ => M.zsmul_mem (hxM i) _)
  let g0 : Fin r' → L.FormField := fun i => (g0u i : L.FormField)
  let e0u : ℤ × (Fin r' → ℤ) → L.FormFieldˣ := fun q => πu ^ q.1 * ∏ i, g0u i ^ q.2 i
  have hcl0 : ∀ q, unitClass ξ (e0u q) = Ψ q := fun q => by
    simp only [e0u, unitClass_mul, unitClass_zpow, unitClass_prod, hg0u, hΨ, p]
  have hcoe : ∀ q, ((e0u q : L.FormFieldˣ) : L.FormField) = laurentMonomial L.uniformizerForm g0 q := fun q => by
    simp [e0u, laurentMonomial, Units.val_zpow_eq_zpow_val, Units.coe_prod, πu, g0]
  have hfromMc : ∀ q, Ψ q ∈ Mc → laurentMonomial L.uniformizerForm g0 q ∈ monomialsAtPoint L ξ := fun q ⟨y, hy, hyq⟩ => by
    rw [← hcl0, eq_comm, unitClass_eq_iff] at hyq
    obtain ⟨hy1, hy0, N, c, hc, hNc⟩ := (hmi _).1 hy
    rw [← hcoe]
    have hw := isUnitIn_inv ξ hyq
    rw [inv_div] at hw
    refine (hmi _).2 ⟨?_, Units.ne_zero _, N, c * ((y : L.FormField) / (e0u q : L.FormField)), ξ.mul_mem hc hw.1, ?_⟩
    · have : ((e0u q : L.FormField)) = ((e0u q : L.FormField) / y) * y := by field_simp
      rw [this]; exact ξ.mul_mem hyq.1 hy1
    · rw [hNc]; field_simp
  let ψinv : unitsQuotient ξ → ℤ × (Fin r' → ℤ) := fun v => if h : v ∈ M then Classical.choose (hsurj v h) else 0
  have hψ : ∀ v ∈ M, Ψ (ψinv v) = v := fun v hv' => by
    simp only [ψinv, dif_pos hv']; exact Classical.choose_spec (hsurj v hv')
  let T : Finset (ℤ × (Fin r' → ℤ)) := (S0c.image ψinv).filter (· ≠ 0)
  let qf : Fin T.card → ℤ × (Fin r' → ℤ) := fun k => (T.equivFin.symm k).1
  have hqT : ∀ k, qf k ∈ T := fun k => (T.equivFin.symm k).2
  have hTq : ∀ t ∈ T, ∃ k, qf k = t := fun t ht => ⟨T.equivFin ⟨t, ht⟩, by simp [qf]⟩
  have hqprop : ∀ k, qf k ≠ 0 ∧ Ψ (qf k) ∈ Mc := fun k => by
    have h := hqT k
    simp only [T, Finset.mem_filter, Finset.mem_image] at h
    obtain ⟨⟨v, hvS, hvq⟩, hne⟩ := h
    refine ⟨hne, ?_⟩
    rw [← hvq, hψ v (AddSubgroup.subset_closure hvS)]
    exact hS0c v hvS
  have hsub : ∀ v ∈ S0c, ψinv v = 0 ∨ ∃ k, qf k = ψinv v := fun v hvS => by
    by_cases h0 : ψinv v = 0
    · exact Or.inl h0
    · exact Or.inr (hTq _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨v, hvS, rfl⟩, h0⟩))
  have hS0pre : ∀ v ∈ S0c, ∀ q, Ψ q = v → q = 0 ∨ ∃ k, qf k = q := fun v hvS q hq => by
    have hq' : q = ψinv v := hΨinj _ _ (by rw [hq, hψ v (AddSubgroup.subset_closure hvS)])
    rw [hq']; exact hsub v hvS
  have htr : ∀ v (hv' : v ∈ AddSubmonoid.closure (S0c : Set (unitsQuotient ξ))), ∀ q, Ψ q = v →
      q ∈ AddSubmonoid.closure (Set.range qf) := by
    intro v hv'
    induction hv' using AddSubmonoid.closure_induction with
    | mem v hvS =>
      intro q hq
      rcases hS0pre v hvS q hq with h0 | ⟨k, hk⟩
      · rw [h0]; exact zero_mem _
      · rw [← hk]; exact AddSubmonoid.subset_closure ⟨k, rfl⟩
    | zero =>
      intro q hq
      rw [hΨinj q 0 (by rw [hq, map_zero])]; exact zero_mem _
    | add v1 v2 hv1 hv2 ih1 ih2 =>
      intro q hq
      obtain ⟨q1, hq1⟩ := hsurj v1 (hclM v1 hv1)
      obtain ⟨q2, hq2⟩ := hsurj v2 (hclM v2 hv2)
      have : q = q1 + q2 := hΨinj _ _ (by rw [map_add, hΨ q1, hΨ q2, hq1, hq2, hq])
      rw [this]; exact add_mem (ih1 q1 (by rw [hΨ]; exact hq1)) (ih2 q2 (by rw [hΨ]; exact hq2))
  have htrG : ∀ v (hv' : v ∈ M), ∀ q, Ψ q = v → q ∈ AddSubgroup.closure (Set.range qf) := by
    intro v hv'
    induction hv' using AddSubgroup.closure_induction with
    | mem v hvS =>
      intro q hq
      rcases hS0pre v hvS q hq with h0 | ⟨k, hk⟩
      · rw [h0]; exact zero_mem _
      · rw [← hk]; exact AddSubgroup.subset_closure ⟨k, rfl⟩
    | zero =>
      intro q hq
      rw [hΨinj q 0 (by rw [hq, map_zero])]; exact zero_mem _
    | add v1 v2 hv1 hv2 ih1 ih2 =>
      intro q hq
      obtain ⟨q1, hq1⟩ := hsurj v1 hv1
      obtain ⟨q2, hq2⟩ := hsurj v2 hv2
      have : q = q1 + q2 := hΨinj _ _ (by rw [map_add, hΨ q1, hΨ q2, hq1, hq2, hq])
      rw [this]; exact add_mem (ih1 q1 (by rw [hΨ]; exact hq1)) (ih2 q2 (by rw [hΨ]; exact hq2))
    | neg v hv1 ih =>
      intro q hq
      have := ih (-q) (by rw [map_neg, hq, neg_neg])
      simpa using neg_mem this
  have hdiff : ∀ v ∈ M, ∃ a ∈ Mc, ∃ b ∈ Mc, v = a - b := by
    intro v hv'
    induction hv' using AddSubgroup.closure_induction with
    | mem v hvS => exact ⟨v, hS0c v hvS, 0, zero_mem _, by rw [sub_zero]⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [sub_zero]⟩
    | add v1 v2 _ _ ih1 ih2 =>
      obtain ⟨a1, ha1, b1, hb1, rfl⟩ := ih1
      obtain ⟨a2, ha2, b2, hb2, rfl⟩ := ih2
      exact ⟨a1 + a2, add_mem ha1 ha2, b1 + b2, add_mem hb1 hb2, by abel⟩
    | neg v _ ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ih
      exact ⟨b, hb, a, ha, by abel⟩
  have hrel : ∀ i : Fin r', ∃ c : Fin T.card → ℤ, ((0 : ℤ), (Pi.single i 1 : Fin r' → ℤ)) = ∑ k, c k • qf k := fun i => by
    have hmem := htrG _ (hxM i) ((0 : ℤ), (Pi.single i 1 : Fin r' → ℤ)) (by simp [hΨ, Pi.single_apply])
    obtain ⟨a, ha⟩ := AddSubgroup.mem_closure_range_iff_of_fintype.1 hmem
    exact ⟨a, ha⟩
  choose cc hcc using hrel
  have hpt : ∀ μ : Fin T.card → ℕ, ∑ k, μ k • qf k = 0 → ∀ k, μ k = 0 := by
    intro μ hμ j
    by_contra hj
    choose y hy hyq using fun k => (hqprop k).2
    have hsum : unitClass ξ (∏ k, y k ^ μ k) = 0 := by
      rw [unitClass_prod]
      have : ∀ k, unitClass ξ (y k ^ μ k) = μ k • Ψ (qf k) := fun k => by
        rw [← zpow_natCast, unitClass_zpow, hyq k, natCast_zsmul]
      simp only [this, ← map_nsmul, ← map_sum, hμ, map_zero]
    rw [unitClass_eq_zero_iff, Units.coe_prod] at hsum
    have hyj : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (y j : L.FormField) := by
      have hR : ((y j : L.FormField) ^ (μ j - 1) * ∏ k ∈ Finset.univ.erase j, ((y k ^ μ k : L.FormFieldˣ) : L.FormField)) ∈ ξ := by
        refine ξ.mul_mem (ξ.pow_mem ((hy j).1) _) (Subalgebra.prod_mem _ fun k _ => ?_)
        rw [Units.val_pow_eq_pow_val]; exact ξ.pow_mem (hy k).1 _
      have hfac : ∏ k, ((y k ^ μ k : L.FormFieldˣ) : L.FormField) = (y j : L.FormField) * ((y j : L.FormField) ^ (μ j - 1) * ∏ k ∈ Finset.univ.erase j, ((y k ^ μ k : L.FormFieldˣ) : L.FormField)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Units.val_pow_eq_pow_val, ← mul_assoc, ← pow_succ',
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
      refine ⟨(hy j).1, Units.ne_zero _, ?_⟩
      have hinv : (y j : L.FormField)⁻¹ = ((y j : L.FormField) ^ (μ j - 1) * ∏ k ∈ Finset.univ.erase j, ((y k ^ μ k : L.FormFieldˣ) : L.FormField)) *
          (∏ k, ((y k ^ μ k : L.FormFieldˣ) : L.FormField))⁻¹ := by
        have hP0 : ∏ k ∈ Finset.univ.erase j, ((y k ^ μ k : L.FormFieldˣ) : L.FormField) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun k _ => Units.ne_zero _
        have hyj0 : (y j : L.FormField) ≠ 0 := Units.ne_zero _
        have hpow0 : (y j : L.FormField) ^ (μ j - 1) ≠ 0 := pow_ne_zero _ hyj0
        rw [hfac]; field_simp
      rw [hinv]; exact ξ.mul_mem hR hsum.2.2
    have h0 : Ψ (qf j) = Ψ 0 := by rw [← hyq j, map_zero, unitClass_eq_zero_iff]; exact hyj
    exact (hqprop j).1 (hΨinj _ _ h0)
  obtain ⟨ℓ0, hℓ0⟩ := exists_addMonoidHom_pos_of_pointed qf hpt
  refine ⟨{ r := r', l := T.card, g0 := g0, q := qf, n := fun _ => 0, c := cc, ℓ0 := ℓ0 }, ?_⟩
  have he0 : ∀ q, MonomialData.monomial { r := r', l := T.card, g0 := g0, q := qf, n := fun _ => 0, c := cc, ℓ0 := ℓ0 } q = laurentMonomial L.uniformizerForm g0 q :=
    fun q => rfl
  refine
    { g0_ne := fun i => Units.ne_zero _
      lift := ?_
      inj := ?_
      mono := ?_
      gen := ?_
      mem := ?_
      memS := ?_
      ne := fun k => (hqprop k).1
      rel := ?_
      pos := hℓ0 }
  · intro x hx
    have hx0 : x ≠ 0 := hx.2.1
    obtain ⟨q, hq⟩ := hsurj _ (hclM _ (hgen (Units.mk0 x hx0) hx))
    refine ⟨q, ?_⟩
    have : unitClass ξ (Units.mk0 x hx0) = unitClass ξ (e0u q) := by rw [hcl0, hΨ, hq]
    rw [unitClass_eq_iff, hcoe, Units.val_mk0] at this
    rw [he0]; exact this
  · intro q hq
    rw [he0, ← hcoe, ← unitClass_eq_zero_iff, hcl0] at hq
    exact hΨinj q 0 (by rw [hq, map_zero])
  · intro q hq
    rw [he0] at hq ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hdiff _ (hΨM q)
    obtain ⟨ya, hya, rfl⟩ := ha
    obtain ⟨yb, hyb, rfl⟩ := hb
    have hcl : unitClass ξ (e0u q * yb) = unitClass ξ ya := by rw [unitClass_mul, hcl0, hab]; abel
    rw [unitClass_eq_iff, Units.val_mul] at hcl
    obtain ⟨-, -, N, c, hc, hNc⟩ := (hmi _).1 hya
    obtain ⟨hyb1, -, -⟩ := (hmi _).1 hyb
    have hw := isUnitIn_inv ξ hcl
    rw [inv_div] at hw
    rw [← hcoe] at hq ⊢
    refine (hmi _).2 ⟨hq, Units.ne_zero _, N, c * ((ya : L.FormField) / ((e0u q : L.FormField) * yb)) * yb, ξ.mul_mem (ξ.mul_mem hc hw.1) hyb1, ?_⟩
    rw [hNc]
    have hyb0 : (yb : L.FormField) ≠ 0 := Units.ne_zero _
    have hE0 : ((e0u q : L.FormFieldˣ) : L.FormField) ≠ 0 := Units.ne_zero _
    generalize ((e0u q : L.FormFieldˣ) : L.FormField) = E at hE0 ⊢
    field_simp
  · intro q hq
    rw [he0] at hq
    have hm : laurentMonomial L.uniformizerForm g0 q ∈ monomialsAtPoint L ξ := by
      obtain ⟨a, ha, b, hb, hab⟩ := hdiff _ (hΨM q)
      obtain ⟨ya, hya, rfl⟩ := ha
      obtain ⟨yb, hyb, rfl⟩ := hb
      have hcl : unitClass ξ (e0u q * yb) = unitClass ξ ya := by rw [unitClass_mul, hcl0, hab]; abel
      rw [unitClass_eq_iff, Units.val_mul] at hcl
      obtain ⟨-, -, N, c, hc, hNc⟩ := (hmi _).1 hya
      obtain ⟨hyb1, -, -⟩ := (hmi _).1 hyb
      have hw := isUnitIn_inv ξ hcl
      rw [inv_div] at hw
      rw [← hcoe] at hq ⊢
      refine (hmi _).2 ⟨hq, Units.ne_zero _, N, c * ((ya : L.FormField) / ((e0u q : L.FormField) * yb)) * yb, ξ.mul_mem (ξ.mul_mem hc hw.1) hyb1, ?_⟩
      rw [hNc]
      have hyb0 : (yb : L.FormField) ≠ 0 := Units.ne_zero _
      have hE0 : ((e0u q : L.FormFieldˣ) : L.FormField) ≠ 0 := Units.ne_zero _
      generalize ((e0u q : L.FormFieldˣ) : L.FormField) = E at hE0 ⊢
      field_simp
    rw [← hcoe] at hm
    exact htr _ (hgen (e0u q) hm) q (hcl0 q).symm
  · intro k
    exact ((hmi _).1 (hfromMc _ (hqprop k).2)).1
  · intro k
    show laurentMonomial L.uniformizerForm g0 _ ∈ ξ
    refine ((hmi _).1 (hfromMc _ ?_)).1
    simp only [MonomialData.dominatingGenerator, MonomialData.constantCoeff, MonomialData.coefMatrix, map_add, map_sum, map_zsmul]
    refine add_mem ?_ (sum_mem fun k' _ => ?_)
    · rw [hΨ]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [← Int.toNat_of_nonneg (le_max_right _ 0), natCast_zsmul]
      exact nsmul_mem (hS0c p (Finset.mem_insert_self _ _)) _
    · rw [← Int.toNat_of_nonneg (le_max_right _ 0), natCast_zsmul]
      exact nsmul_mem (hqprop k').2 _
  · intro i
    show _ = ((0 : ℤ), (0 : Fin r' → ℤ)) + _
    rw [show ((0 : ℤ), (0 : Fin r' → ℤ)) = 0 from rfl, zero_add]
    exact hcc i

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
