import Foliation.AllRanks.Local.GoodLocus.LogRegularModelPoint
import Foliation.AllRanks.Local.Uniformization.RegularLocusSpreads

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing GoodLocus Statement.CompleteModels Statement.RationalCharts

theorem coe_localizationAt_subalgebra_eq_locSet {k E : Type u} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E) (p : Ideal A)
    [hp : p.IsPrime] : ((localizationAt A p : Subalgebra k E) : Set E) = localizationSet k A p := by
  apply le_antisymm
  · let T : Subalgebra k E :=
      { carrier := localizationSet k A p
        mul_mem' := by
          rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
          refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
          push_cast; rw [div_mul_div_comm]
        add_mem' := by
          rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
          have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact p.zero_mem)
          have hd0 : (d : E) ≠ 0 := fun h => hd (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact p.zero_mem)
          refine ⟨a * d + b * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
          push_cast
          field_simp
        algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩ }
    have hle : localizationAt A p ≤ T := by
      unfold localizationAt
      rw [Algebra.adjoin_le_iff]
      rintro z ⟨a, b, hb, rfl⟩
      exact ⟨a, b, hb, rfl⟩
    exact hle
  · rintro z ⟨a, b, hb, rfl⟩
    exact Algebra.subset_adjoin ⟨a, b, hb, rfl⟩

theorem exists_maximal_ge_not_mem_of_isJacobsonRing {R : Type*} [CommRing R] [IsJacobsonRing R] (P : Ideal R) [hP : P.IsPrime] {h : R}
    (hh : h ∉ P) : ∃ M : Ideal R, M.IsMaximal ∧ P ≤ M ∧ h ∉ M := by
  have hj : P.jacobson = P := IsJacobsonRing.out inferInstance hP.isRadical
  rw [← hj] at hh
  simp only [Ideal.jacobson, Submodule.mem_sInf, not_forall] at hh
  obtain ⟨M, ⟨hPM, hM⟩, hhM⟩ := hh
  exact ⟨M, hM, hPM, hhM⟩

theorem isNonunitIn_localizationAt_iff_mem {k E : Type u} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E) (D : Ideal A)
    [hD : D.IsPrime] (a : A) : IsNonunitIn ((localizationAt A D : Subalgebra k E) : Set E) (a : E) ↔ a ∈ D := by
  rw [coe_localizationAt_subalgebra_eq_locSet]
  constructor
  · rintro (h0 | hinv)
    · rw [show a = 0 from Subtype.ext h0]; exact D.zero_mem
    · by_contra haD
      exact hinv ⟨1, a, haD, by simp⟩
  · intro haD
    by_cases h0 : (a : E) = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      rintro ⟨c1, c2, hc2, he⟩
      have : (c2 : E) = (a : E) * c1 := by
        have hc20 : (c2 : E) ≠ 0 := fun h => hc2 (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact D.zero_mem)
        field_simp at he
        linear_combination he
      have : c2 = a * c1 := Subtype.ext (by rw [this]; rfl)
      exact hc2 (this ▸ D.mul_mem_right c1 haD)

theorem regularClosedPointOnModelExists : RegularClosedPointOnModelExists.{u} := by
  intro k L _ _ _ _ _ μ A hfg hfrac hAO hloc s hs F hF hnm
  classical

  let P2 : Ideal A :=
    { carrier := {a | 0 < μ (a : L)}
      add_mem' := fun {a b} ha hb => by
        show 0 < μ ((a : L) + b)
        exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add μ _ _)
      zero_mem' := by
        show 0 < μ ((0 : A) : L)
        simp
      smul_mem' := fun c a ha => by
        show 0 < μ ((c : L) * a)
        rw [AddValuation.map_mul]
        exact lt_of_lt_of_le ha (le_add_of_nonneg_left (hAO _ c.2)) }
  have memP2 : ∀ a : A, a ∈ P2 ↔ 0 < μ (a : L) := fun a => Iff.rfl
  have val0 : ∀ a : A, a ∉ P2 → μ (a : L) = 0 := fun a ha =>
    le_antisymm (not_lt.1 ((memP2 a).not.1 ha)) (hAO _ a.2)
  have hP2 : P2.IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : A) ∈ P2 := htop ▸ Submodule.mem_top
      rw [memP2] at h1
      simp at h1
    · rw [memP2] at hab
      by_contra hc
      push Not at hc
      have h : 0 < μ ((a : L) * b) := hab
      rw [AddValuation.map_mul, val0 a hc.1, val0 b hc.2, add_zero] at h
      exact lt_irrefl _ h

  let Oμ : Subalgebra k L := localizationAt A P2
  have memO : ∀ f : L, f ∈ Oμ ↔ 0 ≤ μ f := by
    intro f
    have hc : f ∈ Oμ ↔ f ∈ localizationSet k A P2 := by
      rw [← coe_localizationAt_subalgebra_eq_locSet A P2]; rfl
    rw [hc]
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, val0 b hb, neg_zero, add_zero]
      exact hAO _ a.2
    · intro hf
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hloc f hf
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => ?_, rfl⟩
      rw [memP2] at h
      exact (ne_of_gt h) hb0
  have unit_iff : ∀ x : Oμ, IsUnit x ↔ μ (x : L) = 0 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : ((u : Oμ) : L) * ((u⁻¹ : Oμˣ) : Oμ) = 1 := by
        rw [← Subalgebra.coe_mul, u.mul_inv]; rfl
      have h2 := congrArg μ h1
      rw [AddValuation.map_mul, AddValuation.map_one] at h2
      have a1 := (memO _).1 (u : Oμ).2
      have a2 := (memO _).1 ((u⁻¹ : Oμˣ) : Oμ).2
      have hne : μ ((u : Oμ) : L) ≠ ⊤ := fun ht => by rw [ht, top_add] at h2; exact WithTop.top_ne_zero h2
      have hne2 : μ (((u⁻¹ : Oμˣ) : Oμ) : L) ≠ ⊤ := fun ht => by rw [ht, add_top] at h2; exact WithTop.top_ne_zero h2
      obtain ⟨z1, hz1⟩ := WithTop.ne_top_iff_exists.1 hne
      obtain ⟨z2, hz2⟩ := WithTop.ne_top_iff_exists.1 hne2
      rw [← hz1, ← hz2, ← WithTop.coe_add] at h2
      rw [← hz1] at a1 ⊢
      rw [← hz2] at a2
      have e1 : z1 + z2 = 0 := by exact_mod_cast h2
      have b1 : (0 : ℤ) ≤ z1 := by exact_mod_cast a1
      have b2 : (0 : ℤ) ≤ z2 := by exact_mod_cast a2
      have : z1 = 0 := by omega
      rw [this]; rfl
    · intro hx
      have hx0 : (x : L) ≠ 0 := fun h0 => by rw [h0, AddValuation.map_zero] at hx; exact WithTop.top_ne_zero hx
      have hy : (x : L)⁻¹ ∈ Oμ := (memO _).2 (by rw [AddValuation.map_inv, hx]; simp)
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hy⟩, Subtype.ext (by simp [hx0])⟩
  have hOμnn : ∀ x : Oμ, 0 ≤ μ (x : L) := fun x => (memO _).1 x.2
  have : IsLocalRing Oμ := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => ?_)
    by_cases hx : μ (x : L) = 0
    · exact Or.inl ((unit_iff x).2 hx)
    · refine Or.inr ((unit_iff _).2 ?_)
      have hxpos : 0 < μ (x : L) := lt_of_le_of_ne (hOμnn x) (Ne.symm hx)
      refine le_antisymm ?_ (hOμnn _)
      by_contra hlt
      push Not at hlt
      have : μ ((1 : L)) ≥ min (μ (((1 - x : Oμ)) : L)) (μ (x : L)) := by
        have := AddValuation.map_add μ (((1 - x : Oμ)) : L) (x : L)
        simpa using this
      rw [AddValuation.map_one] at this
      exact absurd this (not_le.2 (lt_min hlt hxpos))

  have hvnat : ∀ x : Oμ, x ≠ 0 → ∃ n : ℕ, μ (x : L) = ((n : ℤ) : WithTop ℤ) := by
    intro x hx
    have hne : μ (x : L) ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff]; exact fun h => hx (Subtype.ext h)
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    have h0 := hOμnn x
    rw [← hz] at h0 ⊢
    have : (0 : ℤ) ≤ z := by exact_mod_cast h0
    exact ⟨z.toNat, by rw [Int.toNat_of_nonneg this]⟩
  have : IsPrincipalIdealRing Oμ := ⟨fun I => by
    by_cases hI : I = ⊥
    · rw [hI]; exact bot_isPrincipal
    · obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have hne : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ μ (x : L) = ((n : ℤ) : WithTop ℤ) := by
        obtain ⟨n, hn⟩ := hvnat a ha0
        exact ⟨n, a, haI, ha0, hn⟩
      obtain ⟨a0, ha0I, ha00, hval0⟩ := Nat.find_spec hne
      refine ⟨⟨a0, le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem I).2 ha0I)⟩⟩
      by_cases hx0 : x = 0
      · rw [hx0]; exact zero_mem _
      obtain ⟨n, hn⟩ := hvnat x hx0
      have hle : Nat.find hne ≤ n := Nat.find_min' hne ⟨x, hx, hx0, hn⟩
      have ha0L : (a0 : L) ≠ 0 := fun h => ha00 (Subtype.ext h)
      have hq : (x : L) / a0 ∈ Oμ := (memO _).2 (by
        rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hn, hval0,
          ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
        exact_mod_cast (show (0 : ℤ) ≤ n + -(Nat.find hne : ℤ) by omega))
      rw [Submodule.mem_span_singleton]
      exact ⟨⟨_, hq⟩, Subtype.ext (by
        show (x : L) / a0 * a0 = x
        field_simp)⟩⟩
  have : IsRegularLocalRing Oμ := inferInstance

  have hsO : (s : L) ∈ Oμ := (memO _).2 (by rw [hs]; exact_mod_cast (show (0 : ℤ) ≤ 1 by norm_num))
  let s' : Oμ := ⟨s, hsO⟩
  have hs0 : (s : L) ≠ 0 := fun h0 => by rw [h0, AddValuation.map_zero] at hs; exact WithTop.top_ne_coe hs
  have hmaxO : maximalIdeal Oμ = Ideal.span {s'} := by
    apply le_antisymm
    · intro x hx
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff] at hx
      have hxp : 0 < μ (x : L) := lt_of_le_of_ne (hOμnn x) (Ne.symm hx)
      have hq : (x : L) / s ∈ Oμ := (memO _).2 (by
        by_cases hx0 : (x : L) = 0
        · rw [hx0, zero_div, AddValuation.map_zero]; exact le_top
        have hne : μ (x : L) ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx0
        obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
        rw [← hz] at hxp
        have : (1 : ℤ) ≤ z := by
          have : (0 : ℤ) < z := by exact_mod_cast hxp
          omega
        rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hs, ← hz,
          ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
        exact_mod_cast (show (0 : ℤ) ≤ z + -1 by omega))
      rw [Ideal.mem_span_singleton']
      exact ⟨⟨_, hq⟩, Subtype.ext (by
        show (x : L) / s * s = x
        field_simp)⟩
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff]
      show ¬ μ (s : L) = 0
      intro h
      rw [hs] at h
      exact absurd (WithTop.coe_eq_zero.1 h) (by norm_num)
  have hnf : ¬ IsField Oμ := by
    intro hfield
    have hs'0 : s' ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    have hu : IsUnit s' := isUnit_iff_exists_inv.2 (hfield.mul_inv_cancel hs'0)
    rw [unit_iff] at hu
    rw [hu] at hs
    exact absurd (WithTop.coe_eq_zero.1 hs.symm) (by norm_num)
  have hdim1 : ringKrullDim Oμ = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one Oμ hnf

  let xA : Fin 1 → A := fun _ => s
  let x' : Fin 1 → Oμ := fun _ => s'
  have himg : Uniformization.IsImageFamily xA x' := fun _ => rfl
  have hbd : CodimOne.Local.Statement.IsPartOfRegularSystem x' := by
    refine ⟨0, Fin.elim0, ?_, ?_⟩
    · rw [hmaxO]
      congr 1
      ext y
      simp [x']
    · rw [hdim1]; rfl
  obtain ⟨f, hfP2, hspread⟩ := Uniformization.regularBoundarySpreads k L A hfg P2 hP2 1 xA x' himg hbd
  have hfF : f * F ∉ P2 := by
    rw [memP2]
    intro h
    change 0 < μ ((f : L) * F) at h
    rw [AddValuation.map_mul, val0 f hfP2, hF, add_zero] at h
    exact lt_irrefl _ h
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hfg
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨D, hD, hP2D, hfFD⟩ := exists_maximal_ge_not_mem_of_isJacobsonRing P2 hfF
  have hfD : f ∉ D := fun h => hfFD (D.mul_mem_right F h)
  have hFD : F ∉ D := fun h => hfFD (D.mul_mem_left f h)
  obtain ⟨hregD, x'', himg'', e, nl, hspanD, hdimD⟩ := hspread D hD.isPrime hP2D hfD
  let O : Subalgebra k L := localizationAt A D
  have hOcoe : ((O : Subalgebra k L) : Set L) = localizationSet k A D := @coe_localizationAt_subalgebra_eq_locSet _ _ _ _ _ A D hD.isPrime
  have hx''0 : ((x'' 0 : O) : L) = s := himg'' 0
  have hrange : Set.range x'' = {x'' 0} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]
    · rintro rfl; exact ⟨0, rfl⟩
  have he : e ≠ 0 := by
    intro he0
    subst he0
    obtain ⟨a, haD, ha0⟩ := hnm D hD (fun a ha => hP2D ((memP2 a).2 ha))
    have haO : (a : L) ∈ O := by
      have : (a : L) ∈ (O : Set L) := by
        rw [hOcoe]; exact ⟨a, 1, fun h => hD.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
      exact this
    have hmem : (⟨a, haO⟩ : O) ∈ maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
      have hb' : (a : L) * (b : L) = 1 := congrArg Subtype.val hb
      rcases (@isNonunitIn_localizationAt_iff_mem _ _ _ _ _ A D hD.isPrime a).2 haD with h0 | hinv
      · rw [h0, zero_mul] at hb'; exact zero_ne_one hb'
      · apply hinv
        rw [← eq_inv_of_mul_eq_one_right hb']
        exact b.2
    rw [← hspanD] at hmem
    have hnl : Set.range nl = ∅ := Set.range_eq_empty nl
    rw [hnl, Set.union_empty, hrange, Ideal.mem_span_singleton'] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc' : (c : L) * s = a := by
      have := congrArg Subtype.val hc
      rw [← hx''0]
      exact this
    have hcO : (c : L) ∈ (O : Set L) := c.2
    rw [hOcoe] at hcO
    obtain ⟨c1, c2, hc2, hcq⟩ := hcO
    have hc2v : μ (c2 : L) = 0 := val0 c2 (fun h => hc2 (hP2D h))
    have hval : μ (a : L) = μ (c1 : L) + 1 := by
      rw [← hc', hcq, AddValuation.map_mul, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hc2v, hs]
      simp
    rw [ha0] at hval
    have h1 := hAO _ c1.2
    have hne : μ (c1 : L) ≠ ⊤ := fun ht => by rw [ht, top_add] at hval; exact WithTop.zero_ne_top hval
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hz, ← WithTop.coe_one, ← WithTop.coe_add] at hval
    rw [← hz] at h1
    have e1 : (0 : ℤ) = z + 1 := by exact_mod_cast hval
    have e2 : (0 : ℤ) ≤ z := by exact_mod_cast h1
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  let x : Fin (m + 1 + 1) → O := Fin.cons (x'' 0) nl
  refine ⟨D, hD, O, hOcoe, hregD, m, x, ?_, ?_, ?_, fun a => @isNonunitIn_localizationAt_iff_mem _ _ _ _ _ A D hD.isPrime a, hFD,
    fun a ha => hP2D ((memP2 a).2 ha)⟩
  · rw [← hspanD, hrange]
    congr 1
    simp only [x, Fin.range_cons, Set.singleton_union]
  · rw [← hdimD]
    simp only [Fintype.card_fin]
    push_cast
    exact add_comm _ _
  · show ((Fin.cons (x'' 0) nl : Fin (m + 1 + 1) → O) 0 : L) = s
    rw [Fin.cons_zero]
    exact hx''0

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_of_closedPoints_of_isOpen (h3 : StronglyGoodImpliesValuationSpan.{u}) (h8a : StronglyGoodLocusOpen.{u}) : ValuationSpanOnStronglyGoodLocus.{u} :=
  preservingDerivationsInValuationSpan_of_isStronglyGood_of_regularClosedPointOnModelExists h3 h8a regularClosedPointOnModelExists

theorem preservingDerivationsInValuationSpan_iff_isStronglyGood_of_closedPoints_of_isOpen (h3 : StronglyGoodImpliesValuationSpan.{u}) (h4 : ValuationSpanImpliesStronglyGood.{u}) (h8a : StronglyGoodLocusOpen.{u}) : ValuationSpanIffStronglyGoodAtClosedPoints.{u} :=
  preservingDerivationsInValuationSpan_iff_isStronglyGood_of_regularClosedPointOnModelExists h3 h4 h8a regularClosedPointOnModelExists

end Foliation.AllRanks.Local.GoodLocus
